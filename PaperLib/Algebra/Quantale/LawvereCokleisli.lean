module

public import PaperLib.Algebra.Quantale.LawvereRel
public import PaperLib.Algebra.Tropical.PowerSeries
public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.CartesianClosed

import Mathlib.Algebra.BigOperators.Fin

/-!
# The Finite-Multiset CoKleisli Category of Lawvere-Quantale Weighted Relations

This module formalizes the finite-multiset coKleisli category `Quantale.LawvereRelCoKleisli`
($\mathbb{L}\mathsf{Rel}_!$) of the Lawvere-quantale weighted relational category
`Quantale.LawvereRel`, together with its Cartesian closed left-additive structure, tropical
directional derivative operator, and functorial tropical power series semantics.

## Main declarations

- **Multiset sum decomposition**: `Quantale.multisetSumEquiv` identifying
  `Multiset (X ⊕ Y) ≃ Multiset X × Multiset Y`, with additivity, reconstruction, and cardinality
  lemmas.
- **Category structure**: `Quantale.LawvereRelCoKleisli`, `Quantale.LawvereRelCoKleisli.of`,
  `Quantale.LawvereRelCoKleisli.Hom`, `Quantale.LawvereRelCoKleisli.id`,
  `Quantale.LawvereRelCoKleisli.comp`, `Quantale.LawvereRelCoKleisli.instCategory`,
  `Quantale.LawvereRelCoKleisli.comp_entry_eq_iInf_fin`.
- **Lattice and tropical monoid structure**: `Quantale.LawvereRelCoKleisli.instPartialOrder`,
  `Quantale.LawvereRelCoKleisli.instCompleteLattice`,
  `Quantale.LawvereRelCoKleisli.instAddCommMonoid`.
- **Cartesian closed left-additive structure**: `Quantale.LawvereRelCoKleisli.fstHom`,
  `Quantale.LawvereRelCoKleisli.sndHom`, `Quantale.LawvereRelCoKleisli.liftHom`,
  `Quantale.LawvereRelCoKleisli.isTerminalPEmpty`,
  `Quantale.LawvereRelCoKleisli.isLimitBinaryProduct`,
  `Quantale.LawvereRelCoKleisli.instCartesianMonoidalCategory`,
  `Quantale.LawvereRelCoKleisli.instCartesianLeftAdditiveCategory`,
  `Quantale.LawvereRelCoKleisli.ihomMap`, `Quantale.LawvereRelCoKleisli.curryEquiv`,
  `Quantale.LawvereRelCoKleisli.instMonoidalClosed`,
  `Quantale.LawvereRelCoKleisli.instCartesianClosedLeftAdditiveCategory`.
- **Tropical derivative**: `Quantale.LawvereRelCoKleisli.tropDeriv`,
  `Quantale.LawvereRelCoKleisli.tropDeriv_add`, `Quantale.LawvereRelCoKleisli.tropDeriv_zero`,
  `Quantale.LawvereRelCoKleisli.tropDeriv_id`, `Quantale.LawvereRelCoKleisli.tropDeriv_fst`,
  `Quantale.LawvereRelCoKleisli.tropDeriv_snd`, `Quantale.LawvereRelCoKleisli.tropDeriv_lift`.
- **Tropical power series evaluation functor**: `Quantale.LawvereRelCoKleisli.toTPS`,
  `Quantale.LawvereRelCoKleisli.toTPS_isPowerSeries`, `Quantale.LawvereRelCoKleisli.toTPS_id`,
  `Quantale.LawvereRelCoKleisli.toTPS_comp`.
-/

universe u

namespace Quantale

open scoped ENNReal

/-! ### 1. Auxiliary multiset and `ℝ≥0∞` lemmas -/

section MultisetHelpers

private theorem sum_map_singleton {α : Type*} (μ : Multiset α) :
    (μ.map fun a => ({a} : Multiset α)).sum = μ := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih => simp [ih]

private theorem sum_eq_top_of_mem_top {s : Multiset ℝ≥0∞} (h : (⊤ : ℝ≥0∞) ∈ s) :
    s.sum = ⊤ := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h; simp

private theorem sum_map_eq_zero_of_forall {α : Type*} (s : Multiset α) (f : α → ℝ≥0∞)
    (h : ∀ a ∈ s, f a = 0) : (s.map f).sum = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [h a (Multiset.mem_cons_self a s), ih fun b hb => h b (Multiset.mem_cons_of_mem hb)]

private theorem min_add_right_ennreal (a b c : ℝ≥0∞) :
    min a b + c = min (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add h le_rfl)]
  · rw [min_eq_right h, min_eq_right (add_le_add h le_rfl)]

private theorem exists_add_of_map_eq_add {α β : Type*} (φ : α → β) :
    ∀ {ν₁ ν₂ : Multiset β} {π : Multiset α}, π.map φ = ν₁ + ν₂ →
      ∃ π₁ π₂ : Multiset α, π = π₁ + π₂ ∧ π₁.map φ = ν₁ ∧ π₂.map φ = ν₂ := by
  intro ν₁
  induction ν₁ using Multiset.induction_on with
  | empty => intro ν₂ π h; exact ⟨0, π, by simp, by simp, by simpa using h⟩
  | cons b ν₁ ih =>
    intro ν₂ π h
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp (by rw [h]; simp : b ∈ π.map φ)
    obtain ⟨π', rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨π₁, π₂, hπ', h₁, h₂⟩ := ih (by simpa [Multiset.cons_add] using h)
    exact ⟨a ::ₘ π₁, π₂, by simp [hπ'], by simp [h₁], h₂⟩

private theorem exists_partition_of_sum_eq_map {α β γ : Type*} (φ : α → β) :
    ∀ {ρ : Multiset (Multiset β × γ)} {π : Multiset α},
      (ρ.map Prod.fst).sum = π.map φ →
      ∃ τ : Multiset (Multiset α × γ),
        (τ.map Prod.fst).sum = π ∧ τ.map (fun q => (q.1.map φ, q.2)) = ρ := by
  intro ρ
  induction ρ using Multiset.induction_on with
  | empty =>
    intro π h
    have hπ : π = 0 := by simpa using h.symm
    exact ⟨0, by simp [hπ], by simp⟩
  | cons r ρ ih =>
    intro π h
    obtain ⟨π₁, π₂, rfl, h₁, h₂⟩ := exists_add_of_map_eq_add φ (by simpa using h.symm)
    obtain ⟨τ', hτ₁, hτ₂⟩ := ih h₂.symm
    exact ⟨(π₁, r.2) ::ₘ τ', by simp [hτ₁], by simp [h₁, hτ₂]⟩

private theorem multiset_sum_map_iInf {α β : Type*} (ν : Multiset β) (F : β → α → ℝ≥0∞) :
    (ν.map fun b => ⨅ a : α, F b a).sum =
      ⨅ (π : Multiset (α × β)) (_ : π.map Prod.snd = ν), (π.map fun p => F p.2 p.1).sum := by
  induction ν using Multiset.induction_on with
  | empty =>
    exact le_antisymm (by simp) (iInf_le_of_le 0 (iInf_le_of_le (by simp) (by simp)))
  | cons b ν ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    refine le_antisymm (le_iInf fun π => le_iInf fun hπ => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (by rw [hπ]; simp : b ∈ π.map Prod.snd)
      obtain ⟨π', rfl⟩ := Multiset.exists_cons_of_mem hp
      have hπ' : π'.map Prod.snd = ν := by simpa using hπ
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact add_le_add (iInf_le (F p.2) p.1) (iInf_le_of_le π' (iInf_le_of_le hπ' le_rfl))
    · rw [ENNReal.iInf_add]; refine le_iInf fun a => ?_
      rw [ENNReal.add_iInf]; refine le_iInf fun π' => ?_
      rw [ENNReal.add_iInf]; refine le_iInf fun hπ' => ?_
      exact iInf_le_of_le ((a, b) ::ₘ π') (iInf_le_of_le (by simp [hπ']) (by simp))

end MultisetHelpers

end Quantale

@[expose] public section

namespace Quantale

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped ENNReal

section MultisetHelpers

/-- Canonical equivalence splitting a finite multiset on a disjoint union `X ⊕ Y` into its left
and right multiset components `Multiset X × Multiset Y`. -/
def multisetSumEquiv (X Y : Type u) : Multiset (X ⊕ Y) ≃ Multiset X × Multiset Y where
  toFun ν :=
    (ν.filterMap (Sum.elim some fun _ => none),
      ν.filterMap (Sum.elim (fun _ => none) some))
  invFun p := p.1.map Sum.inl + p.2.map Sum.inr
  left_inv ν := by
    induction ν using Multiset.induction_on with
    | empty => simp
    | cons s ν ih =>
      cases s with
      | inl x =>
        have h1 : Multiset.filterMap (Sum.elim some fun _ : Y => none) (Sum.inl x ::ₘ ν) =
            x ::ₘ Multiset.filterMap (Sum.elim some fun _ : Y => none) ν :=
          Multiset.filterMap_cons_some (Sum.elim some fun _ : Y => none) (Sum.inl x) ν rfl
        have h2 : Multiset.filterMap (Sum.elim (fun _ : X => none) some) (Sum.inl x ::ₘ ν) =
            Multiset.filterMap (Sum.elim (fun _ : X => none) some) ν :=
          Multiset.filterMap_cons_none (Sum.inl x) ν rfl
        dsimp only at ih ⊢
        rw [h1, h2]
        simpa [Multiset.cons_add] using congrArg (Sum.inl x ::ₘ ·) ih
      | inr y =>
        have h1 : Multiset.filterMap (Sum.elim some fun _ : Y => none) (Sum.inr y ::ₘ ν) =
            Multiset.filterMap (Sum.elim some fun _ : Y => none) ν :=
          Multiset.filterMap_cons_none (Sum.inr y) ν rfl
        have h2 : Multiset.filterMap (Sum.elim (fun _ : X => none) some) (Sum.inr y ::ₘ ν) =
            y ::ₘ Multiset.filterMap (Sum.elim (fun _ : X => none) some) ν :=
          Multiset.filterMap_cons_some (Sum.elim (fun _ : X => none) some) (Sum.inr y) ν rfl
        dsimp only at ih ⊢
        rw [h1, h2]
        simpa [Multiset.add_cons] using congrArg (Sum.inr y ::ₘ ·) ih
  right_inv p := by
    rcases p with ⟨μ₁, μ₂⟩
    have hnone : ∀ {α β : Type u} (s : Multiset α), s.filterMap (fun _ => (none : Option β)) = 0 :=
      fun s => by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih => rw [Multiset.filterMap_cons_none a s rfl, ih]
    ext <;> simp [Multiset.filterMap_add, Multiset.filterMap_map, hnone]

/-- Definitional characterization of `multisetSumEquiv`. -/
theorem multisetSumEquiv_def (X Y : Type u) (ν : Multiset (X ⊕ Y)) :
    multisetSumEquiv X Y ν =
      (ν.filterMap (Sum.elim some fun _ => none),
        ν.filterMap (Sum.elim (fun _ => none) some)) := rfl

/-- Inverse formula for `multisetSumEquiv`. -/
@[simp]
theorem multisetSumEquiv_symm_apply (X Y : Type u) (p : Multiset X × Multiset Y) :
    (multisetSumEquiv X Y).symm p = p.1.map Sum.inl + p.2.map Sum.inr := rfl

/-- `multisetSumEquiv` sends the empty multiset to `(0, 0)`. -/
@[simp]
theorem multisetSumEquiv_zero (X Y : Type u) : multisetSumEquiv X Y 0 = (0, 0) := by
  simp [multisetSumEquiv_def]

/-- `multisetSumEquiv` is additive in the first component. -/
@[simp]
theorem multisetSumEquiv_add_fst (X Y : Type u) (ν₁ ν₂ : Multiset (X ⊕ Y)) :
    (multisetSumEquiv X Y (ν₁ + ν₂)).1 =
      (multisetSumEquiv X Y ν₁).1 + (multisetSumEquiv X Y ν₂).1 := by
  simp [multisetSumEquiv_def, Multiset.filterMap_add]

/-- `multisetSumEquiv` is additive in the second component. -/
@[simp]
theorem multisetSumEquiv_add_snd (X Y : Type u) (ν₁ ν₂ : Multiset (X ⊕ Y)) :
    (multisetSumEquiv X Y (ν₁ + ν₂)).2 =
      (multisetSumEquiv X Y ν₁).2 + (multisetSumEquiv X Y ν₂).2 := by
  simp [multisetSumEquiv_def, Multiset.filterMap_add]

/-- `multisetSumEquiv` on a sum of left- and right-injected multisets. -/
@[simp]
theorem multisetSumEquiv_map_inl_add_map_inr (X Y : Type u)
    (μ : Multiset X) (ν : Multiset Y) :
    multisetSumEquiv X Y (μ.map Sum.inl + ν.map Sum.inr) = (μ, ν) :=
  (multisetSumEquiv X Y).apply_symm_apply (μ, ν)

/-- `multisetSumEquiv` on a left-injected multiset. -/
@[simp]
theorem multisetSumEquiv_map_inl (X Y : Type u) (μ : Multiset X) :
    multisetSumEquiv X Y (μ.map Sum.inl) = (μ, 0) := by
  simpa using multisetSumEquiv_map_inl_add_map_inr X Y μ 0

/-- `multisetSumEquiv` on a right-injected multiset. -/
@[simp]
theorem multisetSumEquiv_map_inr (X Y : Type u) (ν : Multiset Y) :
    multisetSumEquiv X Y (ν.map Sum.inr) = (0, ν) := by
  simpa using multisetSumEquiv_map_inl_add_map_inr X Y 0 ν

/-- `multisetSumEquiv` on a left singleton. -/
@[simp]
theorem multisetSumEquiv_singleton_inl (X Y : Type u) (x : X) :
    multisetSumEquiv X Y ({Sum.inl x} : Multiset (X ⊕ Y)) = ({x}, 0) := by
  simpa using multisetSumEquiv_map_inl X Y ({x} : Multiset X)

/-- `multisetSumEquiv` on a right singleton. -/
@[simp]
theorem multisetSumEquiv_singleton_inr (X Y : Type u) (y : Y) :
    multisetSumEquiv X Y ({Sum.inr y} : Multiset (X ⊕ Y)) = (0, {y}) := by
  simpa using multisetSumEquiv_map_inr X Y ({y} : Multiset Y)

/-- `multisetSumEquiv` on a left-injected cons. -/
@[simp]
theorem multisetSumEquiv_cons_inl (X Y : Type u) (x : X) (ν : Multiset (X ⊕ Y)) :
    multisetSumEquiv X Y (Sum.inl x ::ₘ ν) =
      (x ::ₘ (multisetSumEquiv X Y ν).1, (multisetSumEquiv X Y ν).2) := by
  refine Prod.ext ?_ ?_
  · rw [← Multiset.singleton_add, multisetSumEquiv_add_fst]; simp
  · rw [← Multiset.singleton_add, multisetSumEquiv_add_snd]; simp

/-- `multisetSumEquiv` on a right-injected cons. -/
@[simp]
theorem multisetSumEquiv_cons_inr (X Y : Type u) (y : Y) (ν : Multiset (X ⊕ Y)) :
    multisetSumEquiv X Y (Sum.inr y ::ₘ ν) =
      ((multisetSumEquiv X Y ν).1, y ::ₘ (multisetSumEquiv X Y ν).2) := by
  refine Prod.ext ?_ ?_
  · rw [← Multiset.singleton_add, multisetSumEquiv_add_fst]; simp
  · rw [← Multiset.singleton_add, multisetSumEquiv_add_snd]; simp

/-- Reconstruction of a multiset on `X ⊕ Y` from its `multisetSumEquiv` components. -/
theorem map_inl_add_map_inr_multisetSumEquiv (X Y : Type u) (ν : Multiset (X ⊕ Y)) :
    (multisetSumEquiv X Y ν).1.map Sum.inl + (multisetSumEquiv X Y ν).2.map Sum.inr = ν :=
  (multisetSumEquiv X Y).symm_apply_apply ν

/-- Cardinality splits additively under `multisetSumEquiv`. -/
theorem card_multisetSumEquiv (X Y : Type u) (ν : Multiset (X ⊕ Y)) :
    Multiset.card (multisetSumEquiv X Y ν).1 + Multiset.card (multisetSumEquiv X Y ν).2 =
      Multiset.card ν := by
  conv_rhs => rw [← map_inl_add_map_inr_multisetSumEquiv X Y ν]
  simp

end MultisetHelpers

/-! ### 2. The finite-multiset coKleisli category $\mathbb{L}\mathsf{Rel}_!$ -/

/-- Objects of the finite-multiset coKleisli category $\mathbb{L}\mathsf{Rel}_!$: `u`-small
types serving as generators of finite-multiset weighted relations. -/
structure LawvereRelCoKleisli : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u

namespace LawvereRelCoKleisli

/-- Wrap a type `X : Type u` as an object of `LawvereRelCoKleisli.{u}`. -/
def of (X : Type u) : LawvereRelCoKleisli.{u} := ⟨X⟩

/-- Carrier of `LawvereRelCoKleisli.of X`. -/
@[simp]
theorem of_carrier (X : Type u) : (of X).carrier = X := rfl

/-- Morphisms in $\mathbb{L}\mathsf{Rel}_!$: weighted relations
`Multiset X.carrier → Y.carrier → ℝ≥0∞`. -/
@[ext]
structure Hom (X Y : LawvereRelCoKleisli.{u}) : Type u where
  /-- Weighted relation entry `f(μ, b) ∈ [0, ∞]`. -/
  entry : Multiset X.carrier → Y.carrier → ℝ≥0∞

/-- Identity morphism in $\mathbb{L}\mathsf{Rel}_!$: `0` on singleton multisets `{a}` matching `a`,
and `⊤` otherwise. -/
noncomputable def id (X : LawvereRelCoKleisli.{u}) : Hom X X where
  entry μ a := @ite _ (μ = ({a} : Multiset X.carrier)) (Classical.propDecidable _) 0 ⊤

/-- Composition in $\mathbb{L}\mathsf{Rel}_!$: infimum over multiset partitions
`π : Multiset (Multiset X × Y)` whose first-component sum is `μ`. -/
noncomputable def comp {X Y Z : LawvereRelCoKleisli.{u}} (f : Hom X Y) (g : Hom Y Z) :
    Hom X Z where
  entry μ c :=
    ⨅ (π : Multiset (Multiset X.carrier × Y.carrier)) (_ : (π.map Prod.fst).sum = μ),
      g.entry (π.map Prod.snd) c + (π.map fun p => f.entry p.1 p.2).sum

end LawvereRelCoKleisli

end Quantale

end

namespace Quantale

open scoped ENNReal

namespace LawvereRelCoKleisli

private theorem comp_singleton_right_aux {X Y Z : LawvereRelCoKleisli.{u}}
    (f : Hom X Y) (g : Hom Y Z) (c : Z.carrier) (y₀ : Y.carrier)
    (hg : ∀ ν, g.entry ν c =
      @ite _ (ν = ({y₀} : Multiset Y.carrier)) (Classical.propDecidable _) 0 ⊤)
    (μ : Multiset X.carrier) :
    (comp f g).entry μ c = f.entry μ y₀ := by
  classical
  simp only [comp, hg]
  refine le_antisymm
    (iInf_le_of_le ({(μ, y₀)} : Multiset _) (iInf_le_of_le (by simp) (by simp)))
    (le_iInf fun π => le_iInf fun hπ => ?_)
  by_cases hsnd : π.map Prod.snd = ({y₀} : Multiset Y.carrier)
  · have hcard : Multiset.card π = 1 := by
      simpa [Multiset.card_map] using congrArg Multiset.card hsnd
    obtain ⟨p, rfl⟩ := Multiset.card_eq_one.mp hcard
    have hp1 : p.1 = μ := by simpa using hπ
    have hp2 : p.2 = y₀ := by simpa using hsnd
    simp [hp1, hp2]
  · simp [hsnd]

private theorem comp_singleton_left_aux {X Y Z : LawvereRelCoKleisli.{u}}
    (ι : Y.carrier → X.carrier)
    (f : Hom X Y) (g : Hom Y Z)
    (hf : ∀ ν b, f.entry ν b =
      @ite _ (ν = ({ι b} : Multiset X.carrier)) (Classical.propDecidable _) 0 ⊤)
    (ν : Multiset X.carrier) (c : Z.carrier) :
    (comp f g).entry ν c =
      ⨅ (μ : Multiset Y.carrier) (_ : μ.map ι = ν), g.entry μ c := by
  classical
  simp only [comp, hf]
  apply le_antisymm
  · refine le_iInf fun μ => le_iInf fun hμ => ?_
    let π := μ.map fun b => (({ι b} : Multiset X.carrier), b)
    have hπ : (π.map Prod.fst).sum = ν := by
      rw [← hμ]; simpa [π, Multiset.map_map] using sum_map_singleton (μ.map ι)
    have hsnd : π.map Prod.snd = μ := by simp [π, Multiset.map_map]
    have hsum :
        (π.map fun p =>
          @ite ℝ≥0∞ (p.1 = ({ι p.2} : Multiset X.carrier)) (Classical.propDecidable _) 0 ⊤).sum
        = 0 := sum_map_eq_zero_of_forall _ _ fun p hp => by
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hp; simp
    exact iInf_le_of_le π (iInf_le_of_le hπ (by simp [hsnd, hsum]))
  · refine le_iInf fun π => le_iInf fun hπ => ?_
    by_cases hall : ∀ p ∈ π, p.1 = ({ι p.2} : Multiset X.carrier)
    · have hmap : (π.map Prod.snd).map ι = ν := by
        rw [← hπ]
        have h1 : π.map Prod.fst =
            (π.map Prod.snd).map fun b => ({ι b} : Multiset X.carrier) := by
          rw [Multiset.map_map]; exact Multiset.map_congr rfl fun p hp => hall p hp
        rw [h1]; simpa [Multiset.map_map] using (sum_map_singleton ((π.map Prod.snd).map ι)).symm
      exact le_trans (iInf_le_of_le (π.map Prod.snd) (iInf_le_of_le hmap le_rfl)) le_self_add
    · push Not at hall
      obtain ⟨p, hp, hne⟩ := hall
      have htop : (⊤ : ℝ≥0∞) ∈
          π.map fun q =>
            @ite ℝ≥0∞ (q.1 = ({ι q.2} : Multiset X.carrier)) (Classical.propDecidable _) 0 ⊤ :=
        Multiset.mem_map.mpr ⟨p, hp, by simp [hne]⟩
      rw [sum_eq_top_of_mem_top htop, add_top]; exact le_top

private theorem assoc_aux {W X Y Z : LawvereRelCoKleisli.{u}}
    (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    comp (comp f g) h = comp f (comp g h) := by
  ext μ d
  let mid : ℝ≥0∞ :=
    ⨅ (τ : Multiset (Multiset (Multiset W.carrier × X.carrier) × Y.carrier))
      (_ : (τ.map fun q => (q.1.map Prod.fst).sum).sum = μ),
      h.entry (τ.map Prod.snd) d +
        (τ.map fun q => g.entry (q.1.map Prod.snd) q.2 +
          (q.1.map fun p => f.entry p.1 p.2).sum).sum
  have hflat : ∀ s : Multiset (Multiset (Multiset W.carrier × X.carrier) × Y.carrier),
      ((s.map Prod.fst).sum.map Prod.fst).sum =
        (s.map fun q => (q.1.map Prod.fst).sum).sum := by
    intro s; induction s using Multiset.induction_on with
    | empty => simp | cons _ _ ih => simp [Multiset.map_add, Multiset.sum_add, ih]
  have hsplit : ∀ τ : Multiset (Multiset (Multiset W.carrier × X.carrier) × Y.carrier),
      (τ.map fun q => g.entry (q.1.map Prod.snd) q.2 +
        (q.1.map fun p => f.entry p.1 p.2).sum).sum =
      (τ.map fun q => g.entry (q.1.map Prod.snd) q.2).sum +
        ((τ.map Prod.fst).sum.map fun p => f.entry p.1 p.2).sum := by
    intro τ; induction τ using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, ih]
      ac_rfl
  have hlhs : (comp (comp f g) h).entry μ d = mid := by
    apply le_antisymm
    · refine le_iInf fun τ => le_iInf fun hτ => ?_
      let σ := τ.map fun q => ((q.1.map Prod.fst).sum, q.2)
      refine iInf_le_of_le σ (iInf_le_of_le (by simpa [σ, Multiset.map_map] using hτ) ?_)
      have hsnd : σ.map Prod.snd = τ.map Prod.snd := by simp [σ, Multiset.map_map]
      have hsum : (σ.map fun r => (comp f g).entry r.1 r.2).sum =
          (τ.map fun q => (comp f g).entry (q.1.map Prod.fst).sum q.2).sum := by
        simp [σ, Multiset.map_map]
      rw [hsnd, hsum]; refine add_le_add le_rfl ?_
      clear hτ hsnd hsum σ
      induction τ using Multiset.induction_on with
      | empty => simp
      | cons q τ ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact add_le_add (iInf_le_of_le q.1 (iInf_le_of_le rfl le_rfl)) ih
    · refine le_iInf fun σ => le_iInf fun hσ => ?_
      have hrew : (σ.map fun r => (comp f g).entry r.1 r.2).sum =
          ⨅ (τ : Multiset (Multiset (Multiset W.carrier × X.carrier) × Y.carrier))
            (_ : τ.map (fun q => ((q.1.map Prod.fst).sum, q.2)) = σ),
            (τ.map fun q => g.entry (q.1.map Prod.snd) q.2 +
              (q.1.map fun p => f.entry p.1 p.2).sum).sum := by
        clear hσ
        induction σ using Multiset.induction_on with
        | empty =>
          exact le_antisymm (by simp) (iInf_le_of_le 0 (iInf_le_of_le (by simp) (by simp)))
        | cons r σ ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, ih]
          refine le_antisymm (le_iInf fun τ => le_iInf fun hτ => ?_) ?_
          · obtain ⟨q, hq, hqr⟩ := Multiset.mem_map.mp (by rw [hτ]; simp :
              r ∈ τ.map fun q => ((q.1.map Prod.fst).sum, q.2))
            obtain ⟨τ', rfl⟩ := Multiset.exists_cons_of_mem hq
            rcases Prod.ext_iff.mp hqr with ⟨hq1, hq2⟩
            have hτ' : τ'.map (fun q => ((q.1.map Prod.fst).sum, q.2)) = σ := by
              simpa [hqr] using hτ
            simp only [Multiset.map_cons, Multiset.sum_cons]
            refine add_le_add ?_ (iInf_le_of_le τ' (iInf_le_of_le hτ' le_rfl))
            rw [← hq2]; exact iInf_le_of_le q.1 (iInf_le_of_le hq1 le_rfl)
          · simp only [comp]
            rw [ENNReal.iInf_add]; refine le_iInf fun π => ?_
            rw [ENNReal.iInf_add]; refine le_iInf fun hπ => ?_
            rw [ENNReal.add_iInf]; refine le_iInf fun τ' => ?_
            rw [ENNReal.add_iInf]; refine le_iInf fun hτ' => ?_
            exact iInf_le_of_le ((π, r.2) ::ₘ τ')
              (iInf_le_of_le (by simp [hπ, hτ']) (by simp))
      rw [hrew, ENNReal.add_iInf]; refine le_iInf fun τ => ?_
      rw [ENNReal.add_iInf]; refine le_iInf fun hτ => ?_
      have hτμ : (τ.map fun q => (q.1.map Prod.fst).sum).sum = μ := by
        rw [← hσ, ← hτ]; simp [Multiset.map_map]
      have hsnd : τ.map Prod.snd = σ.map Prod.snd := by rw [← hτ]; simp [Multiset.map_map]
      exact iInf_le_of_le τ (iInf_le_of_le hτμ (by rw [hsnd]))
  have hrhs : (comp f (comp g h)).entry μ d = mid := by
    apply le_antisymm
    · refine le_iInf fun τ => le_iInf fun hτ => ?_
      let π := (τ.map Prod.fst).sum
      refine iInf_le_of_le π (iInf_le_of_le (by simpa [π, hflat τ] using hτ) ?_)
      let ρ := τ.map fun q => (q.1.map Prod.snd, q.2)
      have hρ : (ρ.map Prod.fst).sum = π.map Prod.snd := by
        have haux : ∀ s : Multiset (Multiset (Multiset W.carrier × X.carrier) × Y.carrier),
            (s.map fun q => q.1.map Prod.snd).sum = (s.map Prod.fst).sum.map Prod.snd := by
          intro s; induction s using Multiset.induction_on with
          | empty => simp | cons _ _ ih => simp [Multiset.map_add, ih]
        simpa [ρ, π, Multiset.map_map] using haux τ
      have hgh : (comp g h).entry (π.map Prod.snd) d ≤
          h.entry (τ.map Prod.snd) d + (τ.map fun q => g.entry (q.1.map Prod.snd) q.2).sum :=
        iInf_le_of_le ρ (iInf_le_of_le hρ (by simp [ρ, Multiset.map_map]))
      exact (add_le_add hgh le_rfl).trans (by rw [add_assoc, ← hsplit τ])
    · refine le_iInf fun π => le_iInf fun hπ => ?_
      simp only [comp]
      rw [ENNReal.iInf_add]; refine le_iInf fun ρ => ?_
      rw [ENNReal.iInf_add]; refine le_iInf fun hρ => ?_
      obtain ⟨τ, hτ₁, hτ₂⟩ := exists_partition_of_sum_eq_map Prod.snd hρ
      have hτμ : (τ.map fun q => (q.1.map Prod.fst).sum).sum = μ := by
        rw [← hflat τ, hτ₁, hπ]
      have hsnd : τ.map Prod.snd = ρ.map Prod.snd := by rw [← hτ₂]; simp [Multiset.map_map]
      have hgsum : (τ.map fun q => g.entry (q.1.map Prod.snd) q.2).sum =
          (ρ.map fun r => g.entry r.1 r.2).sum := by rw [← hτ₂]; simp [Multiset.map_map]
      exact iInf_le_of_le τ (iInf_le_of_le hτμ (by rw [hsplit τ, hτ₁, hsnd, hgsum, add_assoc]))
  exact hlhs.trans hrhs.symm

end LawvereRelCoKleisli

end Quantale

@[expose] public section

namespace Quantale

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped ENNReal

namespace LawvereRelCoKleisli

/-- Category instance on `LawvereRelCoKleisli.{u}`. -/
noncomputable instance instCategory : Category.{u, u + 1} LawvereRelCoKleisli.{u} where
  Hom := Hom
  id := LawvereRelCoKleisli.id
  comp := LawvereRelCoKleisli.comp
  id_comp f := by
    ext μ b
    rw [comp_singleton_left_aux _ _ f (fun _ _ => rfl)]
    simp
  comp_id f := by
    ext μ b
    exact comp_singleton_right_aux f (LawvereRelCoKleisli.id _) b b (fun _ => rfl) μ
  assoc f g h := by exact assoc_aux f g h

/-- Extensionality for morphisms in `LawvereRelCoKleisli`. -/
@[ext]
theorem hom_ext {X Y : LawvereRelCoKleisli.{u}} {f g : X ⟶ Y}
    (h : ∀ μ b, f.entry μ b = g.entry μ b) : f = g :=
  Hom.ext (funext fun μ => funext fun b => h μ b)

/-- Entry formula for the identity morphism in `LawvereRelCoKleisli`. -/
theorem id_entry (X : LawvereRelCoKleisli.{u}) (μ : Multiset X.carrier) (a : X.carrier)
    [Decidable (μ = ({a} : Multiset X.carrier))] :
    Hom.entry (𝟙 X) μ a = if μ = ({a} : Multiset X.carrier) then 0 else ⊤ := by
  classical
  by_cases h : μ = ({a} : Multiset X.carrier) <;>
    simp [CategoryStruct.id, LawvereRelCoKleisli.id, h]

/-- Singleton diagonal entry of the identity morphism in `LawvereRelCoKleisli`. -/
@[simp]
theorem id_entry_singleton (X : LawvereRelCoKleisli.{u}) (a : X.carrier) :
    Hom.entry (𝟙 X) ({a} : Multiset X.carrier) a = 0 := by
  classical simp [id_entry]

/-- Off-singleton entry of the identity morphism in `LawvereRelCoKleisli`. -/
theorem id_entry_of_ne {X : LawvereRelCoKleisli.{u}} {μ : Multiset X.carrier} {a : X.carrier}
    (h : μ ≠ ({a} : Multiset X.carrier)) : Hom.entry (𝟙 X) μ a = ⊤ := by
  classical simp [id_entry, h]

/-- Entry formula for morphism composition in `LawvereRelCoKleisli`. -/
@[simp]
theorem comp_entry {X Y Z : LawvereRelCoKleisli.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (μ : Multiset X.carrier) (c : Z.carrier) :
    (f ≫ g).entry μ c =
      ⨅ (π : Multiset (Multiset X.carrier × Y.carrier)) (_ : (π.map Prod.fst).sum = μ),
        g.entry (π.map Prod.snd) c + (π.map fun p => f.entry p.1 p.2).sum := rfl

/-- `Fin n`-indexed characterization of composition in `LawvereRelCoKleisli`. -/
theorem comp_entry_eq_iInf_fin {X Y Z : LawvereRelCoKleisli.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (μ : Multiset X.carrier) (c : Z.carrier) :
    (f ≫ g).entry μ c =
      ⨅ (n : ℕ) (b : Fin n → Y.carrier) (ρ : Fin n → Multiset X.carrier)
        (_ : ∑ i, ρ i = μ),
        g.entry (Finset.univ.val.map b) c + ∑ i, f.entry (ρ i) (b i) := by
  rw [comp_entry]
  apply le_antisymm
  · refine le_iInf fun n => le_iInf fun b => le_iInf fun ρ => le_iInf fun hρ => ?_
    let π := Finset.univ.val.map fun i : Fin n => (ρ i, b i)
    have hπ : (π.map Prod.fst).sum = μ := by
      simpa [π, Multiset.map_map, Function.comp_def, Finset.sum] using hρ
    refine iInf_le_of_le π (iInf_le_of_le hπ ?_)
    simp [π, Function.comp_def, Finset.sum]
  · refine le_iInf fun π => le_iInf fun hπ => ?_
    induction π using Quotient.inductionOn with
    | _ l =>
      let n := l.length
      let b : Fin n → Y.carrier := fun i => (l.get i).2
      let ρ : Fin n → Multiset X.carrier := fun i => (l.get i).1
      have hlist :
          Finset.univ.val.map (fun i : Fin n => l.get i) =
            (l : Multiset (Multiset X.carrier × Y.carrier)) := by
        have hfin : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
        rw [hfin, Multiset.map_coe, List.map_get_finRange]
      have hρ : ∑ i : Fin n, ρ i = μ := by
        have h1 : (Finset.univ.val.map ρ).sum =
            ((Finset.univ.val.map (fun i : Fin n => l.get i)).map Prod.fst).sum := by
          simp [ρ, Function.comp_def]
        rw [Finset.sum, h1, hlist]
        exact hπ
      have hb : Finset.univ.val.map b =
          (l : Multiset (Multiset X.carrier × Y.carrier)).map Prod.snd := by
        rw [← hlist]; simp [b, Function.comp_def]
      have hfsum : ∑ i : Fin n, f.entry (ρ i) (b i) =
          ((l : Multiset (Multiset X.carrier × Y.carrier)).map fun p => f.entry p.1 p.2).sum := by
        rw [← hlist]; simp [ρ, b, Finset.sum, Function.comp_def]
      exact iInf_le_of_le n (iInf_le_of_le b (iInf_le_of_le ρ
        (iInf_le_of_le hρ (by rw [hb, hfsum]; rfl))))

/-! #### Tropical additive monoid and complete lattice on $\mathbb{L}\mathsf{Rel}_!$ homs -/

/-- Pointwise partial order on `LawvereRelCoKleisli` morphisms. -/
instance instPartialOrder (X Y : LawvereRelCoKleisli.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift Hom.entry fun _ _ h => hom_ext fun μ b => congrFun (congrFun h μ) b

/-- Pointwise order characterization on `LawvereRelCoKleisli` morphisms. -/
theorem le_iff {X Y : LawvereRelCoKleisli.{u}} {f g : X ⟶ Y} :
    f ≤ g ↔ ∀ μ b, f.entry μ b ≤ g.entry μ b := Iff.rfl

/-- Pointwise complete lattice structure on `LawvereRelCoKleisli` morphisms. -/
noncomputable instance instCompleteLattice (X Y : LawvereRelCoKleisli.{u}) :
    CompleteLattice (X ⟶ Y) where
  sup f g := ⟨fun μ b => f.entry μ b ⊔ g.entry μ b⟩
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ hf hg μ b := sup_le (hf μ b) (hg μ b)
  inf f g := ⟨fun μ b => f.entry μ b ⊓ g.entry μ b⟩
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ hf hg μ b := le_inf (hf μ b) (hg μ b)
  sSup S := ⟨fun μ b => ⨆ f ∈ S, f.entry μ b⟩
  isLUB_sSup _ := ⟨fun f hf _ _ => le_iSup₂_of_le f hf le_rfl,
    fun _ hg μ b => iSup₂_le fun _ hf => hg hf μ b⟩
  sInf S := ⟨fun μ b => ⨅ f ∈ S, f.entry μ b⟩
  isGLB_sInf _ := ⟨fun f hf _ _ => iInf₂_le_of_le f hf le_rfl,
    fun _ hg μ b => le_iInf₂ fun _ hf => hg hf μ b⟩
  top := ⟨fun _ _ => ⊤⟩
  le_top _ _ _ := le_top
  bot := ⟨fun _ _ => 0⟩
  bot_le _ _ _ := zero_le

/-- Pointwise `iInf` formula on `LawvereRelCoKleisli` morphisms. -/
@[simp]
theorem iInf_entry {ι : Sort*} {X Y : LawvereRelCoKleisli.{u}} (f : ι → (X ⟶ Y))
    (μ : Multiset X.carrier) (b : Y.carrier) :
    (⨅ i, f i).entry μ b = ⨅ i, (f i).entry μ b := by
  change (⨅ g ∈ Set.range f, g.entry μ b) = ⨅ i, (f i).entry μ b
  rw [iInf_range]

/-- Tropical commutative additive monoid on `LawvereRelCoKleisli` morphisms: `0` is constantly `⊤`
and `f + g` is pointwise `min`. -/
noncomputable instance instAddCommMonoid (X Y : LawvereRelCoKleisli.{u}) :
    AddCommMonoid (X ⟶ Y) where
  zero := ⟨fun _ _ => ⊤⟩
  add f g := ⟨fun μ b => min (f.entry μ b) (g.entry μ b)⟩
  add_assoc _ _ _ := hom_ext fun _ _ => min_assoc _ _ _
  zero_add _ := hom_ext fun _ _ => min_eq_right le_top
  add_zero _ := hom_ext fun _ _ => min_eq_left le_top
  add_comm _ _ := hom_ext fun _ _ => min_comm _ _
  nsmul n f := match n with | 0 => ⟨fun _ _ => ⊤⟩ | _ + 1 => f
  nsmul_zero _ := rfl
  nsmul_succ n _ := by
    cases n with
    | zero => exact hom_ext fun _ _ => (min_eq_right le_top).symm
    | succ _ => exact hom_ext fun _ _ => (min_self _).symm

/-- Entry formula for the tropical zero morphism in `LawvereRelCoKleisli`. -/
@[simp]
theorem zero_entry (X Y : LawvereRelCoKleisli.{u}) (μ : Multiset X.carrier) (b : Y.carrier) :
    (0 : X ⟶ Y).entry μ b = ⊤ := rfl

/-- Entry formula for tropical addition of morphisms in `LawvereRelCoKleisli`. -/
@[simp]
theorem add_entry {X Y : LawvereRelCoKleisli.{u}} (f g : X ⟶ Y)
    (μ : Multiset X.carrier) (b : Y.carrier) :
    (f + g).entry μ b = min (f.entry μ b) (g.entry μ b) := rfl

/-! #### Cartesian monoidal and Cartesian left-additive structure -/

/-- First product projection `⟨X.carrier ⊕ Y.carrier⟩ ⟶ X` in `LawvereRelCoKleisli`. -/
noncomputable def fstHom (X Y : LawvereRelCoKleisli.{u}) :
    (⟨X.carrier ⊕ Y.carrier⟩ : LawvereRelCoKleisli.{u}) ⟶ X where
  entry ν a :=
    @ite _ (ν = ({Sum.inl a} : Multiset (X.carrier ⊕ Y.carrier))) (Classical.propDecidable _) 0 ⊤

/-- Second product projection `⟨X.carrier ⊕ Y.carrier⟩ ⟶ Y` in `LawvereRelCoKleisli`. -/
noncomputable def sndHom (X Y : LawvereRelCoKleisli.{u}) :
    (⟨X.carrier ⊕ Y.carrier⟩ : LawvereRelCoKleisli.{u}) ⟶ Y where
  entry ν b :=
    @ite _ (ν = ({Sum.inr b} : Multiset (X.carrier ⊕ Y.carrier))) (Classical.propDecidable _) 0 ⊤

/-- Pairing morphism `Z ⟶ ⟨X.carrier ⊕ Y.carrier⟩` in `LawvereRelCoKleisli`. -/
def liftHom {Z X Y : LawvereRelCoKleisli.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ (⟨X.carrier ⊕ Y.carrier⟩ : LawvereRelCoKleisli.{u}) where
  entry μ s := Sum.elim (f.entry μ) (g.entry μ) s

/-- Entry formula for `liftHom`. -/
@[simp]
theorem liftHom_entry {Z X Y : LawvereRelCoKleisli.{u}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (μ : Multiset Z.carrier) (s : X.carrier ⊕ Y.carrier) :
    (liftHom f g).entry μ s = Sum.elim (f.entry μ) (g.entry μ) s := rfl

/-- Terminal cone at `⟨PEmpty.{u + 1}⟩` in `LawvereRelCoKleisli`. -/
noncomputable abbrev terminalCone : Limits.Cone (Functor.empty.{0} LawvereRelCoKleisli.{u}) :=
  Limits.asEmptyCone ⟨PEmpty.{u + 1}⟩

/-- `⟨PEmpty.{u + 1}⟩` is terminal in `LawvereRelCoKleisli`. -/
noncomputable def isTerminalPEmpty : Limits.IsLimit terminalCone.{u} :=
  Limits.IsTerminal.ofUniqueHom (fun _ => ⟨fun _ e => e.elim⟩)
    (fun _ _ => hom_ext fun _ e => e.elim)

/-- Binary product cone `⟨X.carrier ⊕ Y.carrier⟩` in `LawvereRelCoKleisli`. -/
noncomputable abbrev binaryProductCone (X Y : LawvereRelCoKleisli.{u}) :
    Limits.BinaryFan X Y :=
  Limits.BinaryFan.mk (fstHom X Y) (sndHom X Y)

/-- `binaryProductCone X Y` is a limit binary product cone in `LawvereRelCoKleisli`. -/
noncomputable def isLimitBinaryProduct (X Y : LawvereRelCoKleisli.{u}) :
    Limits.IsLimit (binaryProductCone X Y) :=
  Limits.BinaryFan.IsLimit.mk _ (fun f g => liftHom f g)
    (fun f g => by
      exact hom_ext fun μ a =>
        comp_singleton_right_aux (liftHom f g) (fstHom X Y) a (Sum.inl a) (fun _ => rfl) μ)
    (fun f g => by
      exact hom_ext fun μ b =>
        comp_singleton_right_aux (liftHom f g) (sndHom X Y) b (Sum.inr b) (fun _ => rfl) μ)
    (fun f g m hm₁ hm₂ => by
      exact hom_ext fun μ s => by
        cases s with
        | inl a =>
          have h := comp_singleton_right_aux m (fstHom X Y) a (Sum.inl a) (fun _ => rfl) μ
          rw [← h]; exact congrArg (fun k : _ ⟶ X => k.entry μ a) hm₁
        | inr b =>
          have h := comp_singleton_right_aux m (sndHom X Y) b (Sum.inr b) (fun _ => rfl) μ
          rw [← h]; exact congrArg (fun k : _ ⟶ Y => k.entry μ b) hm₂)

/-- Cartesian monoidal category structure on `LawvereRelCoKleisli.{u}`, with disjoint union
`X.carrier ⊕ Y.carrier` as product and `PEmpty` as terminal unit. -/
noncomputable instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory LawvereRelCoKleisli.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨terminalCone, isTerminalPEmpty⟩
    (fun X Y => ⟨binaryProductCone X Y, isLimitBinaryProduct X Y⟩)

/-- Carrier of the Cartesian product in `LawvereRelCoKleisli`. -/
@[simp]
theorem tensorObj_carrier (X Y : LawvereRelCoKleisli.{u}) :
    (X ⊗ Y).carrier = (X.carrier ⊕ Y.carrier) := rfl

/-- Carrier of the terminal monoidal unit in `LawvereRelCoKleisli`. -/
@[simp]
theorem tensorUnit_carrier : (𝟙_ LawvereRelCoKleisli.{u}).carrier = PEmpty.{u + 1} := rfl

/-- Entry formula for the first Cartesian projection in `LawvereRelCoKleisli`. -/
theorem fst_entry (X Y : LawvereRelCoKleisli.{u})
    (ν : Multiset (X.carrier ⊕ Y.carrier)) (a : X.carrier)
    [Decidable (ν = ({Sum.inl a} : Multiset (X.carrier ⊕ Y.carrier)))] :
    (fst X Y).entry ν a =
      if ν = ({Sum.inl a} : Multiset (X.carrier ⊕ Y.carrier)) then 0 else ⊤ := by
  classical
  by_cases h : ν = ({Sum.inl a} : Multiset (X.carrier ⊕ Y.carrier)) <;>
    simp [fst, binaryProductCone, fstHom, h]

/-- Entry formula for the second Cartesian projection in `LawvereRelCoKleisli`. -/
theorem snd_entry (X Y : LawvereRelCoKleisli.{u})
    (ν : Multiset (X.carrier ⊕ Y.carrier)) (b : Y.carrier)
    [Decidable (ν = ({Sum.inr b} : Multiset (X.carrier ⊕ Y.carrier)))] :
    (snd X Y).entry ν b =
      if ν = ({Sum.inr b} : Multiset (X.carrier ⊕ Y.carrier)) then 0 else ⊤ := by
  classical
  by_cases h : ν = ({Sum.inr b} : Multiset (X.carrier ⊕ Y.carrier)) <;>
    simp [snd, binaryProductCone, sndHom, h]

/-- Entry formula for postcomposition with `fst X Y` in `LawvereRelCoKleisli`. -/
theorem comp_fst_entry {Z X Y : LawvereRelCoKleisli.{u}} (h : Z ⟶ X ⊗ Y)
    (μ : Multiset Z.carrier) (a : X.carrier) :
    (h ≫ fst X Y).entry μ a = h.entry μ (Sum.inl a) :=
  comp_singleton_right_aux h (fst X Y) a (Sum.inl a) (fun _ => rfl) μ

/-- Entry formula for postcomposition with `snd X Y` in `LawvereRelCoKleisli`. -/
theorem comp_snd_entry {Z X Y : LawvereRelCoKleisli.{u}} (h : Z ⟶ X ⊗ Y)
    (μ : Multiset Z.carrier) (b : Y.carrier) :
    (h ≫ snd X Y).entry μ b = h.entry μ (Sum.inr b) :=
  comp_singleton_right_aux h (snd X Y) b (Sum.inr b) (fun _ => rfl) μ

/-- Left entry formula for Cartesian pairing `lift f g` in `LawvereRelCoKleisli`. -/
@[simp]
theorem lift_entry_inl {Z X Y : LawvereRelCoKleisli.{u}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (μ : Multiset Z.carrier) (a : X.carrier) :
    (lift f g).entry μ (Sum.inl a) = f.entry μ a := by
  rw [← comp_fst_entry, lift_fst]

/-- Right entry formula for Cartesian pairing `lift f g` in `LawvereRelCoKleisli`. -/
@[simp]
theorem lift_entry_inr {Z X Y : LawvereRelCoKleisli.{u}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (μ : Multiset Z.carrier) (b : Y.carrier) :
    (lift f g).entry μ (Sum.inr b) = g.entry μ b := by
  rw [← comp_snd_entry, lift_snd]

/-- Entry formula for precomposition with `fst X Y` in `LawvereRelCoKleisli`. -/
theorem fst_comp_entry {X Y Z : LawvereRelCoKleisli.{u}} (f : X ⟶ Z)
    (ν : Multiset (X.carrier ⊕ Y.carrier)) (c : Z.carrier)
    [Decidable ((multisetSumEquiv X.carrier Y.carrier ν).2 = 0)] :
    (fst X Y ≫ f).entry ν c =
      if (multisetSumEquiv X.carrier Y.carrier ν).2 = 0 then
        f.entry (multisetSumEquiv X.carrier Y.carrier ν).1 c
      else ⊤ := by
  rw [show (fst X Y ≫ f).entry ν c = _ from
    comp_singleton_left_aux Sum.inl (fst X Y) f (fun _ _ => rfl) ν c]
  set p := multisetSumEquiv X.carrier Y.carrier ν with hp
  by_cases h2 : p.2 = 0
  · simp only [← hp, h2, ↓reduceIte]
    have hν : p.1.map Sum.inl = ν := by
      have hrec := map_inl_add_map_inr_multisetSumEquiv X.carrier Y.carrier ν
      rw [← hp, h2] at hrec; simpa using hrec
    refine le_antisymm (iInf_le_of_le p.1 (iInf_le_of_le hν le_rfl))
      (le_iInf fun μ => le_iInf fun hμ => ?_)
    have heq : μ = p.1 := by
      have := congrArg (fun m => (multisetSumEquiv X.carrier Y.carrier m).1) hμ
      simpa [← hp] using this
    rw [heq]
  · simp only [← hp, h2, ↓reduceIte]
    refine le_antisymm le_top (le_iInf fun μ => le_iInf fun hμ => ?_)
    exfalso; apply h2
    have := congrArg (fun m => (multisetSumEquiv X.carrier Y.carrier m).2) hμ
    simpa [← hp] using this.symm

/-- Entry formula for precomposition with `snd X Y` in `LawvereRelCoKleisli`. -/
theorem snd_comp_entry {X Y Z : LawvereRelCoKleisli.{u}} (g : Y ⟶ Z)
    (ν : Multiset (X.carrier ⊕ Y.carrier)) (c : Z.carrier)
    [Decidable ((multisetSumEquiv X.carrier Y.carrier ν).1 = 0)] :
    (snd X Y ≫ g).entry ν c =
      if (multisetSumEquiv X.carrier Y.carrier ν).1 = 0 then
        g.entry (multisetSumEquiv X.carrier Y.carrier ν).2 c
      else ⊤ := by
  rw [show (snd X Y ≫ g).entry ν c = _ from
    comp_singleton_left_aux Sum.inr (snd X Y) g (fun _ _ => rfl) ν c]
  set p := multisetSumEquiv X.carrier Y.carrier ν with hp
  by_cases h1 : p.1 = 0
  · simp only [← hp, h1, ↓reduceIte]
    have hν : p.2.map Sum.inr = ν := by
      have hrec := map_inl_add_map_inr_multisetSumEquiv X.carrier Y.carrier ν
      rw [← hp, h1] at hrec; simpa using hrec
    refine le_antisymm (iInf_le_of_le p.2 (iInf_le_of_le hν le_rfl))
      (le_iInf fun μ => le_iInf fun hμ => ?_)
    have heq : μ = p.2 := by
      have := congrArg (fun m => (multisetSumEquiv X.carrier Y.carrier m).2) hμ
      simpa [← hp] using this
    rw [heq]
  · simp only [← hp, h1, ↓reduceIte]
    refine le_antisymm le_top (le_iInf fun μ => le_iInf fun hμ => ?_)
    exfalso; apply h1
    have := congrArg (fun m => (multisetSumEquiv X.carrier Y.carrier m).1) hμ
    simpa [← hp] using this.symm

/-- Cartesian left-additive structure on `LawvereRelCoKleisli.{u}` with tropical addition `min`
and zero `⊤`. -/
noncomputable instance instCartesianLeftAdditiveCategory :
    CartesianLeftAdditiveCategory LawvereRelCoKleisli.{u} where
  homMonoid := instAddCommMonoid
  comp_add {X Y Z} f g g' := hom_ext fun μ c => by
    simp only [comp_entry, add_entry]
    calc
      (⨅ (π : Multiset (Multiset X.carrier × Y.carrier)) (_ : (π.map Prod.fst).sum = μ),
          min (g.entry (π.map Prod.snd) c) (g'.entry (π.map Prod.snd) c) +
            (π.map fun p => f.entry p.1 p.2).sum)
          = ⨅ (π : Multiset (Multiset X.carrier × Y.carrier)) (_ : (π.map Prod.fst).sum = μ),
              (g.entry (π.map Prod.snd) c + (π.map fun p => f.entry p.1 p.2).sum) ⊓
                (g'.entry (π.map Prod.snd) c + (π.map fun p => f.entry p.1 p.2).sum) :=
            iInf_congr fun _ => iInf_congr fun _ => min_add_right_ennreal _ _ _
      _ = (⨅ (π : Multiset (Multiset X.carrier × Y.carrier)) (_ : (π.map Prod.fst).sum = μ),
              g.entry (π.map Prod.snd) c + (π.map fun p => f.entry p.1 p.2).sum) ⊓
            (⨅ (π : Multiset (Multiset X.carrier × Y.carrier)) (_ : (π.map Prod.fst).sum = μ),
              g'.entry (π.map Prod.snd) c + (π.map fun p => f.entry p.1 p.2).sum) := by
            simp only [iInf_inf_eq]
  comp_zero f := hom_ext fun μ c => by simp
  add_fst f g := hom_ext fun μ a => by
    rw [comp_fst_entry, add_entry, add_entry, comp_fst_entry, comp_fst_entry]
  zero_fst := hom_ext fun μ a => by rw [comp_fst_entry, zero_entry, zero_entry]
  add_snd f g := hom_ext fun μ b => by
    rw [comp_snd_entry, add_entry, add_entry, comp_snd_entry, comp_snd_entry]
  zero_snd := hom_ext fun μ b => by rw [comp_snd_entry, zero_entry, zero_entry]

/-! #### Monoidal closed and Cartesian closed left-additive structure -/

/-- Morphism action of the internal hom functor `X ⟹ -` in `LawvereRelCoKleisli`:
`(ihomMap X k)(ρ, (μ₁, w)) = if (ρ.map fst).sum = μ₁ then k(ρ.map snd, w) else ⊤`. -/
noncomputable def ihomMap (X : LawvereRelCoKleisli.{u}) {Z W : LawvereRelCoKleisli.{u}}
    (k : Z ⟶ W) :
    (⟨Multiset X.carrier × Z.carrier⟩ : LawvereRelCoKleisli.{u}) ⟶
      ⟨Multiset X.carrier × W.carrier⟩ where
  entry ρ p :=
    @ite _ ((ρ.map Prod.fst).sum = p.1) (Classical.propDecidable _) (k.entry (ρ.map Prod.snd) p.2) ⊤

/-- Entry formula for `ihomMap`. -/
theorem ihomMap_entry (X : LawvereRelCoKleisli.{u}) {Z W : LawvereRelCoKleisli.{u}}
    (k : Z ⟶ W) (ρ : Multiset (Multiset X.carrier × Z.carrier))
    (p : Multiset X.carrier × W.carrier) [Decidable ((ρ.map Prod.fst).sum = p.1)] :
    (ihomMap X k).entry ρ p =
      if (ρ.map Prod.fst).sum = p.1 then k.entry (ρ.map Prod.snd) p.2 else ⊤ := by
  classical by_cases h : (ρ.map Prod.fst).sum = p.1 <;> simp [ihomMap, h]

/-- Currying equivalence `(X ⊗ Y ⟶ Z) ≃ (Y ⟶ ⟨Multiset X × Z⟩)` in `LawvereRelCoKleisli`. -/
def curryEquiv (X Y Z : LawvereRelCoKleisli.{u}) :
    (X ⊗ Y ⟶ Z) ≃ (Y ⟶ (⟨Multiset X.carrier × Z.carrier⟩ : LawvereRelCoKleisli.{u})) where
  toFun f := ⟨fun μ₂ p => f.entry ((multisetSumEquiv X.carrier Y.carrier).symm (p.1, μ₂)) p.2⟩
  invFun g :=
    ⟨fun ν c => g.entry (multisetSumEquiv X.carrier Y.carrier ν).2
      ((multisetSumEquiv X.carrier Y.carrier ν).1, c)⟩
  left_inv f := hom_ext fun ν c => by simp
  right_inv g := hom_ext fun μ₂ ⟨μ₁, c⟩ => by simp

/-- Entry formula for `curryEquiv`. -/
@[simp]
theorem curryEquiv_entry {X Y Z : LawvereRelCoKleisli.{u}} (f : X ⊗ Y ⟶ Z)
    (μ₂ : Multiset Y.carrier) (p : Multiset X.carrier × Z.carrier) :
    (curryEquiv X Y Z f).entry μ₂ p = f.entry (p.1.map Sum.inl + μ₂.map Sum.inr) p.2 := rfl

/-- Entry formula for `(curryEquiv X Y Z).symm`. -/
@[simp]
theorem curryEquiv_symm_entry {X Y Z : LawvereRelCoKleisli.{u}}
    (g : Y ⟶ (⟨Multiset X.carrier × Z.carrier⟩ : LawvereRelCoKleisli.{u}))
    (ν : Multiset (X.carrier ⊕ Y.carrier)) (c : Z.carrier) :
    ((curryEquiv X Y Z).symm g).entry ν c =
      g.entry (multisetSumEquiv X.carrier Y.carrier ν).2
        ((multisetSumEquiv X.carrier Y.carrier ν).1, c) := rfl

private theorem curryEquiv_naturality_right {X Y Z W : LawvereRelCoKleisli.{u}}
    (f : X ⊗ Y ⟶ Z) (k : Z ⟶ W) :
    curryEquiv X Y W (f ≫ k) = curryEquiv X Y Z f ≫ ihomMap X k := by
  classical
  refine hom_ext fun μ₂ ⟨μ₁, w⟩ => ?_
  simp only [curryEquiv_entry, comp_entry, ihomMap_entry]
  let e : Multiset Y.carrier × (Multiset X.carrier × Z.carrier) ≃
      Multiset (X.carrier ⊕ Y.carrier) × Z.carrier :=
    { toFun := fun q => (q.2.1.map Sum.inl + q.1.map Sum.inr, q.2.2)
      invFun := fun p =>
        ((multisetSumEquiv X.carrier Y.carrier p.1).2,
          ((multisetSumEquiv X.carrier Y.carrier p.1).1, p.2))
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp [map_inl_add_map_inr_multisetSumEquiv] }
  have hsum_e : ∀ σ : Multiset (Multiset Y.carrier × (Multiset X.carrier × Z.carrier)),
      ((σ.map e).map Prod.fst).sum =
        ((σ.map Prod.snd).map Prod.fst).sum.map Sum.inl + (σ.map Prod.fst).sum.map Sum.inr := by
    intro σ; induction σ using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, ih]
      simp only [e, Equiv.coe_fn_mk]
      ac_rfl
  apply le_antisymm
  · refine le_iInf fun σ => le_iInf fun hσ => ?_
    by_cases h1 : ((σ.map Prod.snd).map Prod.fst).sum = μ₁
    · simp only [h1, ↓reduceIte]
      have hsum_eq : ((σ.map e).map Prod.fst).sum = μ₁.map Sum.inl + μ₂.map Sum.inr := by
        rw [hsum_e σ, h1, hσ]
      refine iInf_le_of_le (σ.map e) (iInf_le_of_le hsum_eq ?_)
      simp [e, Multiset.map_map]
    · simp only [h1, ↓reduceIte, top_add, le_top]
  · refine le_iInf fun π => le_iInf fun hπ => ?_
    let σ := π.map e.symm
    have hσe : σ.map e = π := by simp [σ]
    have hsplit : μ₁.map Sum.inl + μ₂.map Sum.inr =
        ((σ.map Prod.snd).map Prod.fst).sum.map Sum.inl + (σ.map Prod.fst).sum.map Sum.inr := by
      have h0 := hsum_e σ
      rw [hσe] at h0
      exact hπ.symm.trans h0
    have h12 := congrArg (multisetSumEquiv X.carrier Y.carrier) hsplit
    simp only [multisetSumEquiv_map_inl_add_map_inr] at h12
    rcases Prod.ext_iff.mp h12 with ⟨h1, h2⟩
    refine iInf_le_of_le σ (iInf_le_of_le h2.symm ?_)
    split_ifs with hc
    · have hsnd : (σ.map Prod.snd).map Prod.snd = π.map Prod.snd := by
        simp [σ, e, Multiset.map_map]
      have hfsum : (σ.map fun q => f.entry (q.2.1.map Sum.inl + q.1.map Sum.inr) q.2.2).sum =
          (π.map fun p => f.entry p.1 p.2).sum := by
        simp [σ, e, Multiset.map_map, map_inl_add_map_inr_multisetSumEquiv]
      change k.entry ((σ.map Prod.snd).map Prod.snd) w + _ ≤ _
      rw [hsnd, hfsum]
    · exact absurd h1.symm hc

private theorem curryEquiv_naturality_left_symm {X Y' Y Z : LawvereRelCoKleisli.{u}}
    (h : Y' ⟶ Y) (g : Y ⟶ (⟨Multiset X.carrier × Z.carrier⟩ : LawvereRelCoKleisli.{u})) :
    (curryEquiv X Y' Z).symm (h ≫ g) = (X ◁ h) ≫ (curryEquiv X Y Z).symm g := by
  classical
  refine hom_ext fun ν c => ?_
  set p := multisetSumEquiv X.carrier Y'.carrier ν with hp
  have hν : ν = p.1.map Sum.inl + p.2.map Sum.inr :=
    (map_inl_add_map_inr_multisetSumEquiv X.carrier Y'.carrier ν).symm
  have hwl_inl : ∀ (α : Multiset (X.carrier ⊕ Y'.carrier)) (a : X.carrier),
      (X ◁ h).entry α (Sum.inl a) =
        if α = ({Sum.inl a} : Multiset (X.carrier ⊕ Y'.carrier)) then 0 else ⊤ := fun α a => by
    rw [← comp_fst_entry, whiskerLeft_fst, fst_entry]
  have hwl_inr : ∀ (α : Multiset (X.carrier ⊕ Y'.carrier)) (b : Y.carrier),
      (X ◁ h).entry α (Sum.inr b) =
        if (multisetSumEquiv X.carrier Y'.carrier α).1 = 0 then
          h.entry (multisetSumEquiv X.carrier Y'.carrier α).2 b
        else ⊤ := fun α b => by
    rw [← comp_snd_entry, whiskerLeft_snd, snd_comp_entry]
  change (h ≫ g).entry p.2 (p.1, c) =
    ((X ◁ h) ≫ (curryEquiv X Y Z).symm g).entry ν c
  simp only [comp_entry, curryEquiv_symm_entry]
  apply le_antisymm
  · refine le_iInf fun σ => le_iInf fun hσ => ?_
    by_cases hgood :
        ∀ q ∈ σ, match q.2 with
          | Sum.inl a => q.1 = ({Sum.inl a} : Multiset (X.carrier ⊕ Y'.carrier))
          | Sum.inr _ => (multisetSumEquiv X.carrier Y'.carrier q.1).1 = 0
    · let π := σ.filterMap fun q => match q.2 with
        | Sum.inl _ => none
        | Sum.inr b => some ((multisetSumEquiv X.carrier Y'.carrier q.1).2, b)
      have hprops :
          ∀ s : Multiset (Multiset (X.carrier ⊕ Y'.carrier) × (X.carrier ⊕ Y.carrier)),
          (∀ q ∈ s, match q.2 with
            | Sum.inl a => q.1 = ({Sum.inl a} : Multiset (X.carrier ⊕ Y'.carrier))
            | Sum.inr _ => (multisetSumEquiv X.carrier Y'.carrier q.1).1 = 0) →
          let πs := s.filterMap fun q => match q.2 with
            | Sum.inl _ => none
            | Sum.inr b => some ((multisetSumEquiv X.carrier Y'.carrier q.1).2, b)
          (multisetSumEquiv X.carrier Y'.carrier (s.map Prod.fst).sum).1 =
            (multisetSumEquiv X.carrier Y.carrier (s.map Prod.snd)).1 ∧
          (multisetSumEquiv X.carrier Y'.carrier (s.map Prod.fst).sum).2 =
            (πs.map Prod.fst).sum ∧
          (multisetSumEquiv X.carrier Y.carrier (s.map Prod.snd)).2 = πs.map Prod.snd ∧
          (s.map fun q => (X ◁ h).entry q.1 q.2).sum =
            (πs.map fun r => h.entry r.1 r.2).sum := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons q s ih =>
          intro hq
          have hq0 := hq q (Multiset.mem_cons_self q s)
          obtain ⟨ih1, ih2, ih3, ih4⟩ := ih fun r hr => hq r (Multiset.mem_cons_of_mem hr)
          rcases q with ⟨α, s2⟩
          cases s2 with
          | inl a =>
            simp only at hq0; subst hq0
            have hfm :
                Multiset.filterMap
                  (fun q : Multiset (X.carrier ⊕ Y'.carrier) × (X.carrier ⊕ Y.carrier) =>
                    match q.2 with
                    | Sum.inl _ => none
                    | Sum.inr b => some ((multisetSumEquiv X.carrier Y'.carrier q.1).2, b))
                  (({Sum.inl a}, Sum.inl a) ::ₘ s) =
                Multiset.filterMap
                  (fun q : Multiset (X.carrier ⊕ Y'.carrier) × (X.carrier ⊕ Y.carrier) =>
                    match q.2 with
                    | Sum.inl _ => none
                    | Sum.inr b => some ((multisetSumEquiv X.carrier Y'.carrier q.1).2, b))
                  s := Multiset.filterMap_cons_none _ s rfl
            refine ⟨by simp [ih1], by simp [hfm, ih2], by simp [hfm, ih3],
              by simp [hfm, hwl_inl, ih4]⟩
          | inr b =>
            simp only at hq0
            have hfm :
                Multiset.filterMap
                  (fun q : Multiset (X.carrier ⊕ Y'.carrier) × (X.carrier ⊕ Y.carrier) =>
                    match q.2 with
                    | Sum.inl _ => none
                    | Sum.inr b => some ((multisetSumEquiv X.carrier Y'.carrier q.1).2, b))
                  ((α, Sum.inr b) ::ₘ s) =
                ((multisetSumEquiv X.carrier Y'.carrier α).2, b) ::ₘ
                Multiset.filterMap
                  (fun q : Multiset (X.carrier ⊕ Y'.carrier) × (X.carrier ⊕ Y.carrier) =>
                    match q.2 with
                    | Sum.inl _ => none
                    | Sum.inr b => some ((multisetSumEquiv X.carrier Y'.carrier q.1).2, b))
                  s := Multiset.filterMap_cons_some _ (α, Sum.inr b) s rfl
            refine ⟨by simp [hq0, ih1], by simp [hfm, ih2], by simp [hfm, ih3],
              by simp [hfm, hwl_inr, hq0, ih4]⟩
      obtain ⟨h1, h2, h3, h4⟩ := hprops σ hgood
      change ((multisetSumEquiv X.carrier Y'.carrier) (Multiset.map Prod.fst σ).sum).1 = _ at h1
      change ((multisetSumEquiv X.carrier Y'.carrier) (Multiset.map Prod.fst σ).sum).2 = _ at h2
      rw [hσ] at h1 h2
      exact iInf_le_of_le π (iInf_le_of_le h2.symm (le_of_eq (congrArg₂ (· + ·)
        (congrArg₂ g.entry h3.symm (Prod.ext h1 rfl)) h4.symm)))
    · push Not at hgood
      obtain ⟨q, hq, hbad⟩ := hgood
      have htop : (⊤ : ℝ≥0∞) ∈ σ.map fun r => (X ◁ h).entry r.1 r.2 := by
        refine Multiset.mem_map.mpr ⟨q, hq, ?_⟩
        rcases q with ⟨α, s2⟩
        cases s2 with
        | inl a => simp only at hbad; simp only [hwl_inl, hbad, ↓reduceIte]
        | inr b => simp only at hbad; simp only [hwl_inr, hbad, ↓reduceIte]
      rw [sum_eq_top_of_mem_top htop, add_top]; exact le_top
  · refine le_iInf fun π => le_iInf fun hπ => ?_
    let σ₁ : Multiset (Multiset (X.carrier ⊕ Y'.carrier) × (X.carrier ⊕ Y.carrier)) :=
      p.1.map fun a => ({Sum.inl a}, Sum.inl a)
    let σ₂ : Multiset (Multiset (X.carrier ⊕ Y'.carrier) × (X.carrier ⊕ Y.carrier)) :=
      π.map fun r => (r.1.map Sum.inr, Sum.inr r.2)
    have hσ1_fst : (σ₁.map Prod.fst).sum = p.1.map Sum.inl := by
      simpa [σ₁, Multiset.map_map] using sum_map_singleton (p.1.map Sum.inl)
    have hσ2_fst : (σ₂.map Prod.fst).sum = (π.map Prod.fst).sum.map Sum.inr := by
      have haux : ∀ s : Multiset (Multiset Y'.carrier × Y.carrier),
          (s.map fun r => r.1.map (@Sum.inr X.carrier Y'.carrier)).sum =
            (s.map Prod.fst).sum.map (@Sum.inr X.carrier Y'.carrier) := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp | cons _ _ ih => simp [Multiset.map_add, ih]
      simpa [σ₂, Multiset.map_map] using haux π
    have hσ_fst : ((σ₁ + σ₂).map Prod.fst).sum = ν := by
      rw [hν, Multiset.map_add, Multiset.sum_add, hσ1_fst, hσ2_fst, hπ]
    have hσ_snd : (σ₁ + σ₂).map Prod.snd = p.1.map Sum.inl + (π.map Prod.snd).map Sum.inr := by
      simp [σ₁, σ₂, Multiset.map_add, Multiset.map_map]
    have hσ1_wt : (σ₁.map fun q => (X ◁ h).entry q.1 q.2).sum = 0 :=
      sum_map_eq_zero_of_forall _ _ fun q hq => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hq; simp [hwl_inl]
    have hσ2_wt : (σ₂.map fun q => (X ◁ h).entry q.1 q.2).sum =
        (π.map fun r => h.entry r.1 r.2).sum := by
      simp [σ₂, Multiset.map_map, hwl_inr]
    refine iInf_le_of_le (σ₁ + σ₂) (iInf_le_of_le hσ_fst ?_)
    change g.entry (multisetSumEquiv X.carrier Y.carrier ((σ₁ + σ₂).map Prod.snd)).2
        ((multisetSumEquiv X.carrier Y.carrier ((σ₁ + σ₂).map Prod.snd)).1, c) +
        ((σ₁ + σ₂).map fun q => (X ◁ h).entry q.1 q.2).sum ≤ _
    rw [hσ_snd, multisetSumEquiv_map_inl_add_map_inr, Multiset.map_add, Multiset.sum_add,
      hσ1_wt, hσ2_wt, zero_add]

/-- Internal hom functor `X ⟹ -` on `LawvereRelCoKleisli.{u}`. -/
noncomputable abbrev ihomFunctor (X : LawvereRelCoKleisli.{u}) :
    LawvereRelCoKleisli.{u} ⥤ LawvereRelCoKleisli.{u} where
  obj Z := ⟨Multiset X.carrier × Z.carrier⟩
  map k := ihomMap X k
  map_id Z := by
    classical
    refine hom_ext fun ρ ⟨μ₁, z⟩ => ?_
    simp only [ihomMap_entry, id_entry]
    by_cases h : ρ = ({(μ₁, z)} : Multiset (Multiset X.carrier × Z.carrier))
    · subst h; simp
    · simp only [h, ↓reduceIte]
      by_cases hfst : (ρ.map Prod.fst).sum = μ₁
      · simp only [hfst, ↓reduceIte]
        have hsnd : ρ.map Prod.snd ≠ ({z} : Multiset Z.carrier) := fun hsnd => by
          have hcard : Multiset.card ρ = 1 := by
            simpa [Multiset.card_map] using congrArg Multiset.card hsnd
          obtain ⟨q, rfl⟩ := Multiset.card_eq_one.mp hcard
          exact h (by cases q; simp_all)
        simp [hsnd]
      · simp [hfst]
  map_comp {Z W V} k₁ k₂ := by
    let evZ := (curryEquiv X ⟨Multiset X.carrier × Z.carrier⟩ Z).symm (𝟙 _)
    have h1 := curryEquiv_naturality_right evZ (k₁ ≫ k₂)
    have h2 := curryEquiv_naturality_right (evZ ≫ k₁) k₂
    have h3 := curryEquiv_naturality_right evZ k₁
    simp only [evZ, Equiv.apply_symm_apply, Category.id_comp] at h1 h3
    rw [← Category.assoc, h2, h3] at h1
    exact h1.symm

/-- Monoidal closed structure on `LawvereRelCoKleisli.{u}` with internal hom
`X ⟹ Z = ⟨Multiset X × Z⟩`. -/
noncomputable instance instMonoidalClosed : MonoidalClosed LawvereRelCoKleisli.{u} where
  closed X :=
    { rightAdj := ihomFunctor X
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := curryEquiv X
          homEquiv_naturality_left_symm := fun h g => by
            exact curryEquiv_naturality_left_symm h g
          homEquiv_naturality_right := fun f k => by
            exact curryEquiv_naturality_right f k } }

/-- Carrier of the internal hom in `LawvereRelCoKleisli`. -/
@[simp]
theorem ihom_obj_carrier (X Z : LawvereRelCoKleisli.{u}) :
    ((ihom X).obj Z).carrier = (Multiset X.carrier × Z.carrier) := rfl

/-- Entry formula for currying in `LawvereRelCoKleisli`. -/
@[simp]
theorem curry_entry {X Y Z : LawvereRelCoKleisli.{u}} (f : X ⊗ Y ⟶ Z)
    (μ₂ : Multiset Y.carrier) (p : Multiset X.carrier × Z.carrier) :
    (MonoidalClosed.curry f).entry μ₂ p =
      f.entry (p.1.map Sum.inl + μ₂.map Sum.inr) p.2 := by
  have h : MonoidalClosed.curry f = curryEquiv X Y Z f := by
    change (Adjunction.mkOfHomEquiv (F := tensorLeft X) (G := ihomFunctor X) _).homEquiv Y Z f =
      curryEquiv X Y Z f
    simp [Adjunction.mkOfHomEquiv_homEquiv]
  rw [h]; rfl

/-- Entry formula for uncurrying in `LawvereRelCoKleisli`. -/
@[simp]
theorem uncurry_entry {X Y Z : LawvereRelCoKleisli.{u}} (g : Y ⟶ (ihom X).obj Z)
    (ν : Multiset (X.carrier ⊕ Y.carrier)) (c : Z.carrier) :
    (MonoidalClosed.uncurry g).entry ν c =
      g.entry (multisetSumEquiv X.carrier Y.carrier ν).2
        ((multisetSumEquiv X.carrier Y.carrier ν).1, c) := by
  have h : MonoidalClosed.uncurry g = (curryEquiv X Y Z).symm g := by
    change ((Adjunction.mkOfHomEquiv (F := tensorLeft X) (G := ihomFunctor X) _).homEquiv
      Y Z).symm g = (curryEquiv X Y Z).symm g
    simp [Adjunction.mkOfHomEquiv_homEquiv]
  rw [h]; rfl

/-- Entry formula for the evaluation morphism in `LawvereRelCoKleisli`. -/
theorem ev_entry (X Z : LawvereRelCoKleisli.{u})
    (ν : Multiset (X.carrier ⊕ (Multiset X.carrier × Z.carrier))) (c : Z.carrier)
    [inst : Decidable ((multisetSumEquiv X.carrier (Multiset X.carrier × Z.carrier) ν).2 =
      {((multisetSumEquiv X.carrier (Multiset X.carrier × Z.carrier) ν).1, c)})] :
    ((ihom.ev X).app Z).entry ν c =
      if (multisetSumEquiv X.carrier (Multiset X.carrier × Z.carrier) ν).2 =
        {((multisetSumEquiv X.carrier (Multiset X.carrier × Z.carrier) ν).1, c)} then 0 else ⊤ := by
  rw [← MonoidalClosed.uncurry_id_eq_ev]
  exact (uncurry_entry (𝟙 ((ihom X).obj Z)) ν c).trans
    (@id_entry ((ihom X).obj Z) _ _ inst)

/-- `LawvereRelCoKleisli.{u}` is a Cartesian closed left-additive category. -/
noncomputable instance instCartesianClosedLeftAdditiveCategory :
    CartesianClosedLeftAdditiveCategory LawvereRelCoKleisli.{u} where
  curry_add f g := hom_ext fun μ₂ ⟨μ₁, c⟩ => by
    change (MonoidalClosed.curry (f + g)).entry μ₂ (μ₁, c) =
      min ((MonoidalClosed.curry f).entry μ₂ (μ₁, c)) ((MonoidalClosed.curry g).entry μ₂ (μ₁, c))
    simp
  curry_zero := @fun X Y Z => hom_ext fun μ₂ ⟨μ₁, c⟩ => by
    change (MonoidalClosed.curry (0 : X ⊗ Y ⟶ Z)).entry μ₂ (μ₁, c) = ⊤
    simp

/-! #### Tropical differential operator -/

/-- The tropical directional derivative operator on `LawvereRelCoKleisli`, mapping `t : X ⟶ Y`
to `tropDeriv t : X ⊗ X ⟶ Y` with basepoint in the first slot and tangent direction (degree `1`)
in the second slot, matching `CategoryTheory.CartesianDifferentialCategory`. -/
noncomputable def tropDeriv {X Y : LawvereRelCoKleisli.{u}} (t : X ⟶ Y) : X ⊗ X ⟶ Y where
  entry ν b :=
    if Multiset.card (multisetSumEquiv X.carrier X.carrier ν).2 = 1 then
      t.entry
        ((multisetSumEquiv X.carrier X.carrier ν).1 +
          (multisetSumEquiv X.carrier X.carrier ν).2) b
    else ⊤

/-- Entry formula for `tropDeriv`. -/
@[simp]
theorem tropDeriv_entry {X Y : LawvereRelCoKleisli.{u}} (t : X ⟶ Y)
    (ν : Multiset (X.carrier ⊕ X.carrier)) (b : Y.carrier) :
    (tropDeriv t).entry ν b =
      if Multiset.card (multisetSumEquiv X.carrier X.carrier ν).2 = 1 then
        t.entry
          ((multisetSumEquiv X.carrier X.carrier ν).1 +
            (multisetSumEquiv X.carrier X.carrier ν).2) b
      else ⊤ := rfl

/-- Evaluation of `tropDeriv t` on a basepoint multiset `μ` paired with a single tangent point `a`.
-/
theorem tropDeriv_entry_add_singleton {X Y : LawvereRelCoKleisli.{u}} (t : X ⟶ Y)
    (μ : Multiset X.carrier) (a : X.carrier) (b : Y.carrier) :
    (tropDeriv t).entry (μ.map Sum.inl + ({Sum.inr a} : Multiset (X.carrier ⊕ X.carrier))) b =
      t.entry (a ::ₘ μ) b := by
  have h1 :
      ({Sum.inr a} : Multiset (X.carrier ⊕ X.carrier)) =
        ({a} : Multiset X.carrier).map Sum.inr := by simp
  rw [tropDeriv_entry, h1, multisetSumEquiv_map_inl_add_map_inr]
  simp only [Multiset.card_singleton, ↓reduceIte, add_comm μ {a}, Multiset.singleton_add]

private theorem tropDeriv_singleton_entry {X Y : LawvereRelCoKleisli.{u}} (t : X ⟶ Y)
    (x₀ : X.carrier) (b : Y.carrier)
    (ht : ∀ μ, t.entry μ b =
      @ite _ (μ = ({x₀} : Multiset X.carrier)) (Classical.propDecidable _) 0 ⊤)
    (ν : Multiset (X.carrier ⊕ X.carrier)) :
    (tropDeriv t).entry ν b =
      @ite _ (ν = ({Sum.inr x₀} : Multiset (X.carrier ⊕ X.carrier)))
        (Classical.propDecidable _) 0 ⊤ := by
  classical
  rw [tropDeriv_entry]
  set p := multisetSumEquiv X.carrier X.carrier ν with hp
  by_cases hν : ν = ({Sum.inr x₀} : Multiset (X.carrier ⊕ X.carrier))
  · subst hν; simp [hp, ht]
  · simp only [hν, ↓reduceIte]
    by_cases hc : Multiset.card p.2 = 1
    · simp only [hc, ↓reduceIte, ht]
      have hne : p.1 + p.2 ≠ ({x₀} : Multiset X.carrier) := fun heq => by
        have hcard : Multiset.card p.1 + Multiset.card p.2 = 1 := by
          simpa using congrArg Multiset.card heq
        have h1 : p.1 = 0 := Multiset.card_eq_zero.mp (by omega)
        have h2 : p.2 = ({x₀} : Multiset X.carrier) := by simpa [h1] using heq
        have hrec := map_inl_add_map_inr_multisetSumEquiv X.carrier X.carrier ν
        rw [← hp, h1, h2] at hrec
        exact hν (by simpa using hrec.symm)
      simp [hne]
    · simp [hc]

/-- `tropDeriv` preserves tropical morphism addition (`min`). -/
@[simp]
theorem tropDeriv_add {X Y : LawvereRelCoKleisli.{u}} (t₁ t₂ : X ⟶ Y) :
    tropDeriv (t₁ + t₂) = tropDeriv t₁ + tropDeriv t₂ :=
  hom_ext fun ν b => by simp only [tropDeriv_entry, add_entry]; split_ifs <;> simp

/-- `tropDeriv` preserves the tropical zero morphism (`⊤`). -/
@[simp]
theorem tropDeriv_zero (X Y : LawvereRelCoKleisli.{u}) :
    tropDeriv (0 : X ⟶ Y) = 0 :=
  hom_ext fun ν b => by simp only [tropDeriv_entry, zero_entry]; split_ifs <;> rfl

/-- The tropical derivative of the identity morphism is the second projection `snd X X`. -/
@[simp]
theorem tropDeriv_id (X : LawvereRelCoKleisli.{u}) :
    tropDeriv (𝟙 X) = snd X X :=
  hom_ext fun ν a => by
    classical
    rw [tropDeriv_singleton_entry (𝟙 X) a a (fun _ => rfl) ν, snd_entry]
    split_ifs <;> rfl

/-- The tropical derivative of `fst X Y` is `snd (X ⊗ Y) (X ⊗ Y) ≫ fst X Y`. -/
@[simp]
theorem tropDeriv_fst (X Y : LawvereRelCoKleisli.{u}) :
    tropDeriv (fst X Y) = snd (X ⊗ Y) (X ⊗ Y) ≫ fst X Y :=
  hom_ext fun ν a => by
    classical
    rw [tropDeriv_singleton_entry (fst X Y) (Sum.inl a) a (fun _ => rfl) ν,
      comp_fst_entry, snd_entry]
    split_ifs <;> rfl

/-- The tropical derivative of `snd X Y` is `snd (X ⊗ Y) (X ⊗ Y) ≫ snd X Y`. -/
@[simp]
theorem tropDeriv_snd (X Y : LawvereRelCoKleisli.{u}) :
    tropDeriv (snd X Y) = snd (X ⊗ Y) (X ⊗ Y) ≫ snd X Y :=
  hom_ext fun ν b => by
    classical
    rw [tropDeriv_singleton_entry (snd X Y) (Sum.inr b) b (fun _ => rfl) ν,
      comp_snd_entry, snd_entry]
    split_ifs <;> rfl

/-- `tropDeriv` commutes with Cartesian pairing `lift`. -/
@[simp]
theorem tropDeriv_lift {X Y Z : LawvereRelCoKleisli.{u}} (f : X ⟶ Y) (g : X ⟶ Z) :
    tropDeriv (lift f g) = lift (tropDeriv f) (tropDeriv g) :=
  hom_ext fun ν s => by
    cases s with
    | inl y => simp [tropDeriv_entry]
    | inr z => simp [tropDeriv_entry]

/-! #### Non-linear tropical power series evaluation functor `toTPS` -/

/-- Evaluation of a morphism `t : X ⟶ Y` in `LawvereRelCoKleisli` as a generalized tropical power
series `(X.carrier → ℝ≥0∞) → (Y.carrier → ℝ≥0∞)` via `TropicalPowerSeries.evalMatrix`. -/
noncomputable def toTPS {X Y : LawvereRelCoKleisli.{u}} (t : X ⟶ Y) :
    (X.carrier → ℝ≥0∞) → (Y.carrier → ℝ≥0∞) :=
  TropicalPowerSeries.evalMatrix t.entry

/-- Definitional formula for `toTPS`. -/
theorem toTPS_def {X Y : LawvereRelCoKleisli.{u}} (t : X ⟶ Y) :
    toTPS t = TropicalPowerSeries.evalMatrix t.entry := rfl

/-- Pointwise evaluation formula for `toTPS`. -/
@[simp]
theorem toTPS_apply {X Y : LawvereRelCoKleisli.{u}} (t : X ⟶ Y)
    (x : X.carrier → ℝ≥0∞) (b : Y.carrier) :
    toTPS t x b =
      ⨅ μ : Multiset X.carrier, TropicalPowerSeries.multisetPairing μ x + t.entry μ b := by
  rw [toTPS_def, TropicalPowerSeries.evalMatrix_def]

/-- Every `toTPS t` is a generalized tropical power series. -/
theorem toTPS_isPowerSeries {X Y : LawvereRelCoKleisli.{u}} (t : X ⟶ Y) :
    TropicalPowerSeries.IsPowerSeries (toTPS t) :=
  ⟨t.entry, toTPS_def t⟩

/-- `toTPS` sends the tropical zero morphism to the constant `⊤` map. -/
theorem toTPS_zero (X Y : LawvereRelCoKleisli.{u}) (x : X.carrier → ℝ≥0∞) (b : Y.carrier) :
    toTPS (0 : X ⟶ Y) x b = ⊤ := by
  simp [toTPS_apply]

/-- `toTPS` sends tropical morphism addition to pointwise `min`. -/
theorem toTPS_add {X Y : LawvereRelCoKleisli.{u}} (f g : X ⟶ Y)
    (x : X.carrier → ℝ≥0∞) (b : Y.carrier) :
    toTPS (f + g) x b = min (toTPS f x b) (toTPS g x b) := by
  simp only [toTPS_apply, add_entry]
  calc
    (⨅ μ, TropicalPowerSeries.multisetPairing μ x + min (f.entry μ b) (g.entry μ b))
        = ⨅ μ, (TropicalPowerSeries.multisetPairing μ x + f.entry μ b) ⊓
            (TropicalPowerSeries.multisetPairing μ x + g.entry μ b) :=
          iInf_congr fun μ => by
            rw [add_comm, min_add_right_ennreal, add_comm (f.entry μ b), add_comm (g.entry μ b)]
    _ = min (⨅ μ, TropicalPowerSeries.multisetPairing μ x + f.entry μ b)
          (⨅ μ, TropicalPowerSeries.multisetPairing μ x + g.entry μ b) := by
          simp only [iInf_inf_eq]

/-- Functoriality on identities: `toTPS (𝟙 X) = id`. -/
@[simp]
theorem toTPS_id (X : LawvereRelCoKleisli.{u}) : toTPS (𝟙 X) = _root_.id := by
  classical
  funext x a
  simp only [toTPS_apply, id_entry, _root_.id_eq]
  refine le_antisymm
    (by simpa using iInf_le (fun μ : Multiset X.carrier =>
      TropicalPowerSeries.multisetPairing μ x + if μ = {a} then 0 else ⊤) {a})
    (le_iInf fun μ => ?_)
  by_cases h : μ = ({a} : Multiset X.carrier)
  · subst h; simp
  · simp [h]

private theorem multisetPairing_sum {X α : Type*} (π : Multiset α) (φ : α → Multiset X)
    (x : X → ℝ≥0∞) :
    TropicalPowerSeries.multisetPairing (π.map φ).sum x =
      (π.map fun p => TropicalPowerSeries.multisetPairing (φ p) x).sum := by
  induction π using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]

/-- Functoriality on composition: `toTPS (f ≫ g) = toTPS g ∘ toTPS f`. -/
@[simp]
theorem toTPS_comp {X Y Z : LawvereRelCoKleisli.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toTPS (f ≫ g) = toTPS g ∘ toTPS f := by
  funext x c
  simp only [Function.comp_apply, toTPS_apply, comp_entry]
  have hsplit : ∀ π : Multiset (Multiset X.carrier × Y.carrier),
      TropicalPowerSeries.multisetPairing (π.map Prod.fst).sum x +
          (g.entry (π.map Prod.snd) c + (π.map fun p => f.entry p.1 p.2).sum) =
        g.entry (π.map Prod.snd) c +
          (π.map fun p => TropicalPowerSeries.multisetPairing p.1 x + f.entry p.1 p.2).sum := by
    intro π
    rw [multisetPairing_sum]
    have hadd : (π.map fun p => TropicalPowerSeries.multisetPairing p.1 x).sum +
          (π.map fun p => f.entry p.1 p.2).sum =
        (π.map fun p => TropicalPowerSeries.multisetPairing p.1 x + f.entry p.1 p.2).sum := by
      induction π using Multiset.induction_on with
      | empty => simp
      | cons _ _ ih => simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]; ac_rfl
    rw [← hadd]; ac_rfl
  have h1 :
      (⨅ μ, TropicalPowerSeries.multisetPairing μ x +
          ⨅ (π : Multiset (Multiset X.carrier × Y.carrier)) (_ : (π.map Prod.fst).sum = μ),
            g.entry (π.map Prod.snd) c + (π.map fun p => f.entry p.1 p.2).sum) =
      ⨅ π : Multiset (Multiset X.carrier × Y.carrier), g.entry (π.map Prod.snd) c +
        (π.map fun p => TropicalPowerSeries.multisetPairing p.1 x + f.entry p.1 p.2).sum := by
    apply le_antisymm
    · refine le_iInf fun π => iInf_le_of_le (π.map Prod.fst).sum ?_
      rw [ENNReal.add_iInf]; refine iInf_le_of_le π ?_
      rw [ENNReal.add_iInf]; exact iInf_le_of_le rfl (hsplit π).le
    · refine le_iInf fun μ => ?_
      rw [ENNReal.add_iInf]; refine le_iInf fun π => ?_
      rw [ENNReal.add_iInf]; refine le_iInf fun hπ => ?_
      subst hπ; exact iInf_le_of_le π (hsplit π).symm.le
  have hmap : ∀ ν : Multiset Y.carrier,
      TropicalPowerSeries.multisetPairing ν (toTPS f x) =
        (ν.map fun b => ⨅ ρ, TropicalPowerSeries.multisetPairing ρ x + f.entry ρ b).sum := by
    intro ν
    rw [TropicalPowerSeries.multisetPairing_def]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => toTPS_apply f x b)
  have h2 :
      (⨅ ν : Multiset Y.carrier,
          TropicalPowerSeries.multisetPairing ν (toTPS f x) + g.entry ν c) =
      ⨅ π : Multiset (Multiset X.carrier × Y.carrier), g.entry (π.map Prod.snd) c +
        (π.map fun p => TropicalPowerSeries.multisetPairing p.1 x + f.entry p.1 p.2).sum := by
    apply le_antisymm
    · refine le_iInf fun π => iInf_le_of_le (π.map Prod.snd) ?_
      rw [hmap, multiset_sum_map_iInf (π.map Prod.snd)
        (fun b ρ => TropicalPowerSeries.multisetPairing ρ x + f.entry ρ b), ENNReal.iInf_add]
      refine iInf_le_of_le π ?_
      rw [ENNReal.iInf_add]; exact iInf_le_of_le rfl (by rw [add_comm])
    · refine le_iInf fun ν => ?_
      rw [hmap, multiset_sum_map_iInf ν
        (fun b ρ => TropicalPowerSeries.multisetPairing ρ x + f.entry ρ b), ENNReal.iInf_add]
      refine le_iInf fun π => ?_
      rw [ENNReal.iInf_add]; refine le_iInf fun hπ => ?_
      subst hπ; exact iInf_le_of_le π (by rw [add_comm])
  exact h1.trans h2.symm

end LawvereRelCoKleisli

end Quantale
