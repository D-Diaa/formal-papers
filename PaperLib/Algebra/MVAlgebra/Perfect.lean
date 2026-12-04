module

public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.MVAlgebra.Ideal
public import PaperLib.Order.BooleanAlgebra.StoneDuality

import Mathlib.Tactic.Ring

/-!
# Perfect MV-Algebras, Chang's Variety $V(C)$, and Boolean–Radical Gluing

Develops the coradical and perfect part of an MV-algebra (`MVAlgebra.coradical`,
`MVAlgebra.perfectPart`), perfect MV-algebras (`MVAlgebra.IsPerfect`), Chang's variety $V(C)$
(`MVAlgebra.IsInVC`) defined by `(x ⊕ x) ⊙ (x ⊕ x) = (x ⊙ x) ⊕ (x ⊙ x)`, Boolean square-doubling
`MVAlgebra.IsInVC.isBoolean_two_mvMul_self`, and Stone-split Boolean–radical gluing inside $V(C)$
(`MVAlgebra.booleanRadicalGlue`, `MVAlgebra.boolean_radical_gluing`).

## Main declarations

- `MVAlgebra.coradical`, `MVAlgebra.perfectPart`, `MVAlgebra.perfectPart_eq_span_radical`:
  coradical `{x | ¬x ∈ radical A}` and the perfect subalgebra `radical A ∪ coradical A`.
- `MVAlgebra.IsPerfect`, `MVAlgebra.isPerfect_perfectPart`, `MVAlgebra.IsPerfect.toBoolHom`,
  `MVAlgebra.IsPerfect.isMaximal_radical`, `MVAlgebra.IsPerfect.isBoolean_iff`: perfect MV-algebras,
  their canonical two-valued quotient homomorphism, maximal radical, and trivial Boolean skeleton.
- `MVAlgebra.IsInVC`, `MVAlgebra.IsPerfect.isInVC`,
  `MVAlgebra.IsInVC.mem_radical_iff_mvMul_self_eq_zero`,
  `MVAlgebra.IsPerfect.of_isInVC_of_isMVChain`, `MVAlgebra.IsInVC.isBoolean_two_mvMul_self`:
  Chang's variety $V(C)$, chain perfection, and Boolean idempotence of `2(x ⊙ x)`.
- `MVAlgebra.stoneSplitEmbedding`, `MVAlgebra.booleanRadicalGlue`,
  `MVAlgebra.booleanRadicalGlueSkeletonEquiv`, `MVAlgebra.booleanRadicalGluePerfectPartEquiv`,
  `MVAlgebra.booleanRadicalGlueRadicalEquiv`, `MVAlgebra.boolean_radical_gluing`: explicit
  realization of any nontrivial Boolean algebra and perfect MV-algebra inside $V(C)$.
-/

@[expose] public section

universe u v

namespace MVAlgebra

/-! ### Coradical, Perfect Part, and Perfect MV-Algebras -/

section PerfectMVAlgebras

/-- The *coradical* `{x : A | mvNeg x ∈ radical A}` of an MV-algebra `A`. -/
def coradical (A : Type*) [MVAlgebra A] : Set A := {x : A | mvNeg x ∈ radical A}

/-- Definitional unfolding of `MVAlgebra.coradical`. -/
lemma coradical_def (A : Type*) [MVAlgebra A] :
    coradical A = {x : A | mvNeg x ∈ radical A} := rfl

/-- Membership characterization of `MVAlgebra.coradical A`. -/
@[simp, grind =] theorem mem_coradical_iff {A : Type*} [MVAlgebra A] {x : A} :
    x ∈ coradical A ↔ mvNeg x ∈ radical A := Iff.rfl

/-- Negation sends `radical A` into `coradical A`. -/
@[grind =] theorem mvNeg_mem_coradical_iff {A : Type*} [MVAlgebra A] {x : A} :
    mvNeg x ∈ coradical A ↔ x ∈ radical A := by rw [mem_coradical_iff, mvNeg_neg]

/-- `mvOne` belongs to `coradical A`. -/
theorem mvOne_mem_coradical {A : Type*} [MVAlgebra A] :
    (mvOne : A) ∈ coradical A := by
  rw [mem_coradical_iff, mvNeg_one]; exact (radical A).mvZero_mem

/-- Adding any element on the right to a coradical element remains in `coradical A`. -/
theorem mvAdd_mem_coradical_left {A : Type*} [MVAlgebra A] {x y : A}
    (hx : x ∈ coradical A) : mvAdd x y ∈ coradical A := by
  rw [mem_coradical_iff, mvNeg_mvAdd]
  exact (radical A).mem_of_mvLe (mvMul_le_left (mvNeg x) (mvNeg y)) hx

/-- Adding any element on the left to a coradical element remains in `coradical A`. -/
theorem mvAdd_mem_coradical_right {A : Type*} [MVAlgebra A] {x y : A}
    (hy : y ∈ coradical A) : mvAdd x y ∈ coradical A :=
  mvAdd_comm x y ▸ mvAdd_mem_coradical_left hy

/-- The *perfect part* `radical A ∪ coradical A` of an MV-algebra `A` as an `MVSubalgebra A`. -/
def perfectPart (A : Type*) [MVAlgebra A] : MVSubalgebra A where
  carrier := (radical A : Set A) ∪ coradical A
  mvZero_mem' := Or.inl (radical A).mvZero_mem
  mvNeg_mem' {x} hx := hx.elim (fun h ↦ Or.inr (mvNeg_mem_coradical_iff.mpr h)) Or.inl
  mvAdd_mem' {x y} hx hy := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl ((radical A).mvAdd_mem hx hy)
    · exact Or.inr (mvAdd_mem_coradical_right hy)
    · exact Or.inr (mvAdd_mem_coradical_left hx)
    · exact Or.inr (mvAdd_mem_coradical_left hx)

/-- Definitional unfolding of `MVAlgebra.perfectPart A`. -/
lemma perfectPart_def (A : Type*) [MVAlgebra A] :
    (perfectPart A : Set A) = (radical A : Set A) ∪ coradical A := rfl

/-- Membership characterization of `MVAlgebra.perfectPart A`. -/
@[simp, grind =] theorem mem_perfectPart_iff {A : Type*} [MVAlgebra A] {x : A} :
    x ∈ perfectPart A ↔ x ∈ radical A ∨ x ∈ coradical A := Iff.rfl

/-- The perfect part `perfectPart A` coincides with `MVSubalgebra.span (radical A : Set A)`. -/
theorem perfectPart_eq_span_radical (A : Type*) [MVAlgebra A] :
    perfectPart A = MVSubalgebra.span (radical A : Set A) := by
  refine le_antisymm ?_ (MVSubalgebra.span_le.mpr Set.subset_union_left)
  rintro x (hx | hx)
  · exact MVSubalgebra.subset_span (radical A : Set A) hx
  · simpa only [mvNeg_neg] using (MVSubalgebra.span (radical A : Set A)).mvNeg_mem
      (MVSubalgebra.subset_span (radical A : Set A) hx)

/-- An MV-algebra `A` is *perfect* if it is nontrivial and `x ∈ radical A ∨ mvNeg x ∈ radical A`. -/
def IsPerfect (A : Type*) [MVAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ x : A, x ∈ radical A ∨ mvNeg x ∈ radical A

/-- Definitional equality unfolding `MVAlgebra.IsPerfect A`. -/
lemma isPerfect_def (A : Type*) [MVAlgebra A] :
    IsPerfect A = (Nontrivial A ∧ ∀ x : A, x ∈ radical A ∨ mvNeg x ∈ radical A) := rfl

/-- Characterization of `MVAlgebra.IsPerfect A`. -/
@[simp, grind =] theorem isPerfect_iff (A : Type*) [MVAlgebra A] :
    IsPerfect A ↔ Nontrivial A ∧ ∀ x : A, x ∈ radical A ∨ mvNeg x ∈ radical A := Iff.rfl

/-- Every perfect MV-algebra is nontrivial. -/
theorem IsPerfect.nontrivial {A : Type*} [MVAlgebra A] (hA : IsPerfect A) : Nontrivial A := hA.1

/-- In a perfect MV-algebra, every element or its negation belongs to `radical A`. -/
theorem IsPerfect.mem_radical_or_mvNeg {A : Type*} [MVAlgebra A] (hA : IsPerfect A) (x : A) :
    x ∈ radical A ∨ mvNeg x ∈ radical A := hA.2 x

/-- In a perfect MV-algebra, every element belongs to `radical A` or `coradical A`. -/
theorem IsPerfect.mem_radical_or_coradical {A : Type*} [MVAlgebra A] (hA : IsPerfect A) (x : A) :
    x ∈ radical A ∨ x ∈ coradical A := hA.2 x

/-- An MV-algebra `A` that is perfect satisfies `perfectPart A = ⊤`. -/
theorem IsPerfect.perfectPart_eq_top {A : Type*} [MVAlgebra A] (hA : IsPerfect A) :
    perfectPart A = ⊤ :=
  MVSubalgebra.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hA.2 x⟩

/-- In any nontrivial MV-algebra, `radical A` and `coradical A` are disjoint. -/
theorem disjoint_radical_coradical (A : Type*) [MVAlgebra A] [Nontrivial A] :
    Disjoint (radical A : Set A) (coradical A) := by
  rw [Set.disjoint_left]; intro x hx hcx
  exact not_isInfinitesimal_one (mem_radical_iff_isInfinitesimal.mp
    ((mvAdd_mvNeg_self x) ▸ (radical A).mvAdd_mem hx hcx))

/-- In a nontrivial MV-algebra, `x ∈ radical A` and `mvNeg x ∈ radical A` cannot both hold. -/
theorem not_mem_radical_and_mvNeg {A : Type*} [MVAlgebra A] [Nontrivial A] (x : A) :
    ¬ (x ∈ radical A ∧ mvNeg x ∈ radical A) := fun ⟨hx, hnx⟩ ↦
  Set.disjoint_left.mp (disjoint_radical_coradical A) hx hnx

private lemma mvLe_subtype_iff {A : Type*} [MVAlgebra A] (S : MVSubalgebra A) (x y : S) :
    mvLe x y ↔ mvLe (x : A) (y : A) := by
  rw [mvLe_def, mvLe_def, Subtype.ext_iff, S.coe_mvAdd, S.coe_mvNeg, S.coe_mvOne]

private lemma mvNSMul_subtype {A : Type*} [MVAlgebra A] (S : MVSubalgebra A) (n : ℕ) (x : S) :
    ((mvNSMul n x : S) : A) = mvNSMul n (x : A) := by
  induction n with | zero => rfl | succ n ih => rw [mvNSMul_succ, S.coe_mvAdd, ih, mvNSMul_succ]

/-- Membership in `radical S` for an `MVSubalgebra S` of `A` agrees with `radical A`. -/
@[grind =] theorem mem_radical_subtype_iff {A : Type*} [MVAlgebra A]
    (S : MVSubalgebra A) (x : S) : x ∈ radical S ↔ (x : A) ∈ radical A := by
  rw [mem_radical_iff_isInfinitesimal, mem_radical_iff_isInfinitesimal,
    isInfinitesimal_iff_forall_mvNSMul_le_mvNeg, isInfinitesimal_iff_forall_mvNSMul_le_mvNeg]
  exact forall_congr' fun n ↦ by rw [mvLe_subtype_iff, mvNSMul_subtype, S.coe_mvNeg]

/-- For every nontrivial MV-algebra `A`, its subalgebra `perfectPart A` is perfect. -/
theorem isPerfect_perfectPart (A : Type*) [MVAlgebra A] [Nontrivial A] :
    IsPerfect (perfectPart A) := by
  refine ⟨⟨⟨mvZero, mvOne, fun h ↦ nontrivial_iff_mvOne_ne_mvZero.mp ‹Nontrivial A›
    (congrArg Subtype.val h).symm⟩⟩, fun x ↦ ?_⟩
  rcases x.2 with hx | hx
  · exact Or.inl ((mem_radical_subtype_iff (perfectPart A) x).mpr hx)
  · right; rw [mem_radical_subtype_iff, (perfectPart A).coe_mvNeg]; exact hx

/-- Canonical surjective MV-homomorphism `A → Bool` of a perfect MV-algebra `A`. -/
noncomputable def IsPerfect.toBoolHom {A : Type*} [MVAlgebra A] (hA : IsPerfect A) :
    @MVHom A Bool _ (ofBooleanAlgebra Bool) :=
  @MVHom.mk A Bool _ (ofBooleanAlgebra Bool)
    (fun x ↦ @decide (x ∉ radical A) (Classical.propDecidable (x ∉ radical A)))
    (by change @decide (mvZero ∉ radical A) (Classical.propDecidable _) = false
        rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), not_not]
        exact (radical A).mvZero_mem)
    (fun x ↦ by
      let _ : Nontrivial A := hA.1
      change @decide (mvNeg x ∉ radical A) (Classical.propDecidable _) =
        !(@decide (x ∉ radical A) (Classical.propDecidable _))
      rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (Classical.propDecidable _), Bool.not_eq_true',
        @decide_eq_false_iff_not _ (Classical.propDecidable _), not_not]
      exact ⟨fun hnot ↦ (hA.2 x).resolve_right hnot,
        fun hx hnx ↦ not_mem_radical_and_mvNeg x ⟨hx, hnx⟩⟩)
    (fun x y ↦ by
      change @decide (mvAdd x y ∉ radical A) (Classical.propDecidable _) =
        (@decide (x ∉ radical A) (Classical.propDecidable _) ||
          @decide (y ∉ radical A) (Classical.propDecidable _))
      rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (Classical.propDecidable _), Bool.or_eq_true,
        @decide_eq_true_iff _ (Classical.propDecidable _),
        @decide_eq_true_iff _ (Classical.propDecidable _), (radical A).mvAdd_mem_iff, not_and_or])

/-- Definitional evaluation of `hA.toBoolHom x`. -/
lemma IsPerfect.toBoolHom_def {A : Type*} [MVAlgebra A] (hA : IsPerfect A) (x : A) :
    hA.toBoolHom x = @decide (x ∉ radical A) (Classical.propDecidable (x ∉ radical A)) := rfl

/-- `hA.toBoolHom x = false` if and only if `x ∈ radical A`. -/
@[simp, grind =] theorem IsPerfect.toBoolHom_eq_false_iff {A : Type*} [MVAlgebra A]
    (hA : IsPerfect A) {x : A} : hA.toBoolHom x = false ↔ x ∈ radical A :=
  (@decide_eq_false_iff_not _ (Classical.propDecidable _)).trans not_not

/-- `hA.toBoolHom x = true` if and only if `x ∈ coradical A`. -/
@[simp, grind =] theorem IsPerfect.toBoolHom_eq_true_iff {A : Type*} [MVAlgebra A]
    (hA : IsPerfect A) {x : A} : hA.toBoolHom x = true ↔ x ∈ coradical A := by
  let _ : Nontrivial A := hA.1
  refine (@decide_eq_true_iff _ (Classical.propDecidable _)).trans ?_; rw [mem_coradical_iff]
  exact ⟨fun hx ↦ (hA.2 x).resolve_left hx, fun hnx hx ↦ not_mem_radical_and_mvNeg x ⟨hx, hnx⟩⟩

/-- The kernel of `hA.toBoolHom` equals `radical A`. -/
@[simp] theorem IsPerfect.ker_toBoolHom {A : Type*} [MVAlgebra A] (hA : IsPerfect A) :
    @Ideal.ker A Bool _ (ofBooleanAlgebra Bool) hA.toBoolHom = radical A := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  ext x; rw [Ideal.mem_ker]; exact hA.toBoolHom_eq_false_iff

/-- `hA.toBoolHom` is surjective onto `Bool`. -/
theorem IsPerfect.toBoolHom_surjective {A : Type*} [MVAlgebra A] (hA : IsPerfect A) :
    Function.Surjective hA.toBoolHom := by
  rintro (_ | _)
  · exact ⟨mvZero, hA.toBoolHom_eq_false_iff.mpr (radical A).mvZero_mem⟩
  · exact ⟨mvOne, hA.toBoolHom_eq_true_iff.mpr mvOne_mem_coradical⟩

/-- In any perfect MV-algebra `A`, `radical A` is a maximal ideal. -/
theorem IsPerfect.isMaximal_radical {A : Type*} [MVAlgebra A] (hA : IsPerfect A) :
    (radical A).IsMaximal := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  rw [← hA.ker_toBoolHom]; refine ⟨fun htop ↦ ?_, fun J hJ ↦ ?_⟩
  · have h1 : mvOne ∈ Ideal.ker hA.toBoolHom := htop ▸ Ideal.mem_top mvOne
    rw [Ideal.mem_ker, hA.toBoolHom.map_mvOne] at h1; exact Bool.false_ne_true.symm h1
  · rw [Ideal.eq_top_iff_mvOne_mem]
    obtain ⟨a, haJ, haK⟩ : ∃ a ∈ J, a ∉ Ideal.ker hA.toBoolHom := by
      by_contra hall; push Not at hall; exact hJ.not_ge hall
    rw [Ideal.mem_ker] at haK
    have haNotRad : a ∉ radical A := fun h ↦ haK (hA.toBoolHom_eq_false_iff.mpr h)
    have hneg : mvNeg a ∈ Ideal.ker hA.toBoolHom :=
      Ideal.mem_ker.mpr (hA.toBoolHom_eq_false_iff.mpr ((hA.2 a).resolve_left haNotRad))
    exact (mvAdd_mvNeg_self a) ▸ J.mvAdd_mem haJ (hJ.le hneg)

/-- In any perfect MV-algebra `A`, the only Boolean elements are `mvZero` and `mvOne`. -/
theorem IsPerfect.isBoolean_iff {A : Type*} [MVAlgebra A] (hA : IsPerfect A) {e : A} :
    IsBoolean e ↔ e = mvZero ∨ e = mvOne := by
  refine ⟨fun he ↦ ?_, by rintro (rfl | rfl) <;> [exact isBoolean_zero; exact isBoolean_one]⟩
  rcases hA.2 e with herad | hecorad
  · left; have h1 := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg e).mp
      (mem_radical_iff_isInfinitesimal.mp herad) 1
    rw [mvNSMul_one] at h1; exact mvLe_zero_iff.mp (he.mvInf_mvNeg ▸ le_mvInf (mvLe_refl e) h1)
  · right; have h1 := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg (mvNeg e)).mp
      (mem_radical_iff_isInfinitesimal.mp hecorad) 1
    rw [mvNSMul_one, mvNeg_neg] at h1
    have hneg0 : mvNeg e = mvZero :=
      mvLe_zero_iff.mp ((mvNeg_neg e ▸ he.mvNeg.mvInf_mvNeg) ▸ le_mvInf (mvLe_refl (mvNeg e)) h1)
    simpa only [mvNeg_neg, ← mvOne_def] using congrArg mvNeg hneg0

private lemma isPerfect_of_mvEquiv {A B : Type*} [MVAlgebra A] [MVAlgebra B] (e : MVEquiv A B)
    (hA : IsPerfect A) : IsPerfect B := by
  refine ⟨⟨⟨e mvZero, e mvOne, e.injective.ne
    (nontrivial_iff_mvOne_ne_mvZero.mp hA.1).symm⟩⟩, fun y ↦ ?_⟩
  have hmem : ∀ z : A, z ∈ radical A → e z ∈ radical B := fun z hz ↦ by
    rw [mem_radical_iff_isInfinitesimal, isInfinitesimal_iff_forall_mvNSMul_le_mvNeg] at hz ⊢
    intro n; have hstep := e.toMVHom.map_mvLe (hz n)
    rwa [e.toMVHom.map_mvNSMul, e.toMVHom.map_mvNeg] at hstep
  rcases hA.2 (e.symm y) with hrad | hcorad
  · exact Or.inl (by simpa using hmem (e.symm y) hrad)
  · exact Or.inr (by simpa [e.map_mvNeg] using hmem (mvNeg (e.symm y)) hcorad)

/-- `IsPerfect` is invariant under MV-algebra isomorphisms `MVEquiv`. -/
theorem MVEquiv.isPerfect_iff {A B : Type*} [MVAlgebra A] [MVAlgebra B] (e : MVEquiv A B) :
    IsPerfect A ↔ IsPerfect B := ⟨isPerfect_of_mvEquiv e, isPerfect_of_mvEquiv e.symm⟩
end PerfectMVAlgebras

/-! ### Chang's Variety $V(C)$ (`IsInVC`) -/

section ChangVarietyVC

/-- Chang's variety $V(C)$ defined by `(x ⊕ x) ⊙ (x ⊕ x) = (x ⊙ x) ⊕ (x ⊙ x)`. -/
def IsInVC (A : Type*) [MVAlgebra A] : Prop :=
  ∀ x : A, mvMul (mvAdd x x) (mvAdd x x) = mvAdd (mvMul x x) (mvMul x x)

/-- Definitional equality unfolding `MVAlgebra.IsInVC A`. -/
lemma isInVC_def (A : Type*) [MVAlgebra A] :
    IsInVC A = (∀ x : A, mvMul (mvAdd x x) (mvAdd x x) = mvAdd (mvMul x x) (mvMul x x)) := rfl

/-- Equational characterization of `MVAlgebra.IsInVC A`. -/
@[simp, grind =] theorem isInVC_iff (A : Type*) [MVAlgebra A] :
    IsInVC A ↔ ∀ x : A, mvMul (mvAdd x x) (mvAdd x x) = mvAdd (mvMul x x) (mvMul x x) := Iff.rfl

/-- `IsInVC` is preserved under surjective MV-homomorphisms. -/
theorem IsInVC.of_surjective {A B : Type*} [MVAlgebra A] [MVAlgebra B] (hA : IsInVC A)
    (f : MVHom A B) (hf : Function.Surjective f) : IsInVC B := by
  intro y; obtain ⟨x, rfl⟩ := hf y
  rw [← f.map_mvAdd, ← f.map_mvMul, ← f.map_mvMul, ← f.map_mvAdd, hA x]

/-- `IsInVC` is inherited by every `MVSubalgebra`. -/
theorem IsInVC.subalgebra {A : Type*} [MVAlgebra A] (hA : IsInVC A) (S : MVSubalgebra A) :
    IsInVC S := fun x ↦ Subtype.ext (hA x.1)

/-- `IsInVC` is invariant under MV-algebra isomorphisms `MVEquiv`. -/
theorem MVEquiv.isInVC_iff {A B : Type*} [MVAlgebra A] [MVAlgebra B] (e : MVEquiv A B) :
    IsInVC A ↔ IsInVC B :=
  ⟨fun h ↦ h.of_surjective e.toMVHom e.surjective,
   fun h ↦ h.of_surjective e.symm.toMVHom e.symm.surjective⟩

/-- `IsInVC` is closed under binary products `A × B`. -/
theorem IsInVC.prod {A B : Type*} [MVAlgebra A] [MVAlgebra B] (hA : IsInVC A) (hB : IsInVC B) :
    IsInVC (A × B) := fun x ↦ Prod.ext (hA x.1) (hB x.2)

/-- `IsInVC` is closed under arbitrary indexed products `∀ i, F i`. -/
theorem IsInVC.pi {ι : Type*} {F : ι → Type*} [∀ i, MVAlgebra (F i)]
    (hF : ∀ i, IsInVC (F i)) : IsInVC (∀ i, F i) := fun x ↦ funext fun i ↦ hF i (x i)

/-- Every Boolean algebra (equipped with `MVAlgebra.ofBooleanAlgebra B`) belongs to $V(C)$. -/
theorem isInVC_ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] :
    @IsInVC B (ofBooleanAlgebra B) := by
  let _ : MVAlgebra B := ofBooleanAlgebra B
  intro x; have hx : IsBoolean x := isBoolean_ofBooleanAlgebra x; rw [hx, hx.mvMul_self, hx]

/-- Every perfect MV-algebra belongs to Chang's variety $V(C)$. -/
theorem IsPerfect.isInVC {A : Type*} [MVAlgebra A] (hA : IsPerfect A) : IsInVC A := by
  have hrad : ∀ z : A, z ∈ radical A → mvMul z z = mvZero := fun z hz ↦ by
    have h1 := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg z).mp
      (mem_radical_iff_isInfinitesimal.mp hz) 1
    rwa [mvNSMul_one, ← isPartialAddDefined_iff_mvLe_mvNeg, isPartialAddDefined_iff] at h1
  intro x; rcases hA.2 x with hx | hnx
  · rw [hrad (mvAdd x x) ((radical A).mvAdd_mem hx hx), hrad x hx, mvAdd_zero]
  · have h : mvNeg (mvMul (mvAdd x x) (mvAdd x x)) = mvNeg (mvAdd (mvMul x x) (mvMul x x)) := by
      rw [mvNeg_mvMul, mvNeg_mvAdd, mvNeg_mvAdd, mvNeg_mvMul, hrad (mvNeg x) hnx,
        hrad (mvAdd (mvNeg x) (mvNeg x)) ((radical A).mvAdd_mem hnx hnx), mvAdd_zero]
    simpa only [mvNeg_neg] using congrArg mvNeg h

private lemma mvMul_self_two_pow_eq_zero {A : Type*} [MVAlgebra A] {x : A}
    (hA : IsInVC A) (hxx : mvMul x x = mvZero) :
    ∀ k : ℕ, mvMul (mvNSMul (2 ^ k) x) (mvNSMul (2 ^ k) x) = mvZero
  | 0 => by simpa [mvNSMul_one] using hxx
  | k + 1 => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow, mvNSMul_add, hA (mvNSMul (2 ^ k) x), mvMul_self_two_pow_eq_zero hA hxx k, mvAdd_zero]

private lemma mvNSMul_mono_nat_le {A : Type*} [MVAlgebra A] (x : A) {m n : ℕ} (hmn : m ≤ n) :
    mvLe (mvNSMul m x) (mvNSMul n x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [mvNSMul_add]; exact mvLe_mvAdd_left (mvNSMul m x) (mvNSMul k x)

/-- In any MV-algebra `A ∈ V(C)`, `x ∈ radical A` if and only if `x ⊙ x = 0`. -/
theorem IsInVC.mem_radical_iff_mvMul_self_eq_zero {A : Type*} [MVAlgebra A]
    (hA : IsInVC A) {x : A} : x ∈ radical A ↔ mvMul x x = mvZero := by
  refine ⟨fun hx ↦ ?_, fun hxx ↦ ?_⟩
  · have h1 := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg x).mp
      (mem_radical_iff_isInfinitesimal.mp hx) 1
    rwa [mvNSMul_one, ← isPartialAddDefined_iff_mvLe_mvNeg, isPartialAddDefined_iff] at h1
  · rw [mem_radical_iff_isInfinitesimal, isInfinitesimal_iff_forall_mvNSMul_le_mvNeg]; intro n
    have hpow : mvLe (mvNSMul (2 ^ n) x) (mvNeg (mvNSMul (2 ^ n) x)) := by
      rw [← isPartialAddDefined_iff_mvLe_mvNeg, isPartialAddDefined_iff]
      exact mvMul_self_two_pow_eq_zero hA hxx n
    have hneg : mvLe (mvNeg (mvNSMul (2 ^ n) x)) (mvNeg x) := mvNeg_mvLe_mvNeg_iff.mpr
      (by simpa [mvNSMul_one] using mvNSMul_mono_nat_le x Nat.one_le_two_pow)
    exact mvLe_trans (mvNSMul_mono_nat_le x Nat.lt_two_pow_self.le) (mvLe_trans hpow hneg)

/-- In any MV-algebra `A ∈ V(C)`, `x ∈ coradical A` if and only if `x ⊕ x = 1`. -/
theorem IsInVC.mem_coradical_iff_mvAdd_self_eq_one {A : Type*} [MVAlgebra A]
    (hA : IsInVC A) {x : A} : x ∈ coradical A ↔ mvAdd x x = mvOne := by
  rw [mem_coradical_iff, hA.mem_radical_iff_mvMul_self_eq_zero, ← mvNeg_mvAdd]
  exact ⟨fun h ↦ by simpa [← mvOne_def] using congrArg mvNeg h, fun h ↦ by rw [h, mvNeg_one]⟩

/-- Every MV-chain belonging to Chang's variety $V(C)$ is a perfect MV-algebra. -/
theorem IsPerfect.of_isInVC_of_isMVChain {A : Type*} [MVAlgebra A]
    (hVC : IsInVC A) (hchain : IsMVChain A) : IsPerfect A := by
  refine ⟨hchain.1, fun x ↦ ?_⟩
  rcases hchain.2 x (mvNeg x) with hle | hle
  · left; rwa [hVC.mem_radical_iff_mvMul_self_eq_zero, ← isPartialAddDefined_iff,
      isPartialAddDefined_iff_mvLe_mvNeg]
  · right; rwa [hVC.mem_radical_iff_mvMul_self_eq_zero, ← isPartialAddDefined_iff,
      isPartialAddDefined_iff_mvLe_mvNeg, mvNeg_neg]

/-- In any MV-algebra `A ∈ V(C)`, `(x ⊙ x) ⊕ (x ⊙ x)` is a Boolean element. -/
theorem IsInVC.isBoolean_two_mvMul_self {A : Type*} [MVAlgebra A] (hA : IsInVC A) (x : A) :
    IsBoolean (mvAdd (mvMul x x) (mvMul x x)) := by
  let y := mvAdd (mvMul x x) (mvMul x x)
  rw [isBoolean_iff, ← mvDist_eq_zero_iff, ← Ideal.mem_bot (A := A), ← Ideal.sInf_isPrime_eq_bot,
    Ideal.mem_sInf]
  intro P hP
  rw [← P.quotientMk_eq_iff]
  have hQ : IsInVC P.Quotient := hA.of_surjective P.quotientMkHom P.quotientMkHom_surjective
  have hperf : IsPerfect P.Quotient :=
    IsPerfect.of_isInVC_of_isMVChain hQ (P.isMVChain_quotient_iff_isPrime.mpr hP)
  let q := P.quotientMk x
  have hy : P.quotientMk y = mvAdd (mvMul q q) (mvMul q q) := by
    simp only [y, q, P.quotientMk_mvAdd, P.quotientMk_mvMul]
  rw [P.quotientMk_mvAdd, hy]
  rcases hperf.mem_radical_or_coradical q with hrad | hcorad
  · rw [hQ.mem_radical_iff_mvMul_self_eq_zero.mp hrad, mvAdd_zero, mvAdd_zero]
  · rw [← hQ q, hQ.mem_coradical_iff_mvAdd_self_eq_one.mp hcorad, mvMul_one, mvAdd_one]

/-- In any MV-algebra `A ∈ V(C)`, `(x ⊕ x) ⊙ (x ⊕ x)` is a Boolean element. -/
theorem IsInVC.isBoolean_mvMul_mvAdd_self {A : Type*} [MVAlgebra A] (hA : IsInVC A) (x : A) :
    IsBoolean (mvMul (mvAdd x x) (mvAdd x x)) :=
  hA x ▸ hA.isBoolean_two_mvMul_self x
end ChangVarietyVC

/-! ### Boolean–Radical Gluing Inside $V(C)$ -/

section BooleanRadicalGluing

/-- Pointwise MV-algebra structure on `ι → Bool` via `ofBooleanAlgebra Bool`. -/
@[instance_reducible] def boolPiMVAlgebra (ι : Type*) : MVAlgebra (ι → Bool) :=
  @MVAlgebra.instMVAlgebraPi ι (fun _ ↦ Bool) (fun _ ↦ ofBooleanAlgebra Bool)

/-- Ambient MV-algebra structure on `({u : StoneSpectrum B // u ≠ u₀} → Bool) × P`. -/
@[instance_reducible] def glueAmbientMVAlgebra (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) (P : Type*) [MVAlgebra P] :
    MVAlgebra (({u : StoneSpectrum B // u ≠ u₀} → Bool) × P) :=
  @MVAlgebra.instMVAlgebraProd ({u : StoneSpectrum B // u ≠ u₀} → Bool) P
    (boolPiMVAlgebra _) inferInstance

private lemma stone_indicator_compl {B : Type*} [BooleanAlgebra B] (U : StoneSpectrum B) (b : B) :
    U.indicator bᶜ = !(U.indicator b) := by
  rw [Bool.eq_iff_iff, U.indicator_eq_true_iff, U.compl_mem_iff, Bool.not_eq_true',
    U.indicator_eq_false_iff]

private lemma stone_indicator_sup {B : Type*} [BooleanAlgebra B] (U : StoneSpectrum B) (a b : B) :
    U.indicator (a ⊔ b) = (U.indicator a || U.indicator b) := by
  rw [Bool.eq_iff_iff, U.indicator_eq_true_iff, U.sup_mem_iff, Bool.or_eq_true,
    U.indicator_eq_true_iff, U.indicator_eq_true_iff]

/-- Stone ultrafilter split embedding mapping `B` into `({u : StoneSpectrum B // u ≠ u₀} → Bool)
× Bool`. -/
noncomputable def stoneSplitEmbedding (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) :
    @MVHom B (({u : StoneSpectrum B // u ≠ u₀} → Bool) × Bool) (ofBooleanAlgebra B)
      (@MVAlgebra.instMVAlgebraProd ({u : StoneSpectrum B // u ≠ u₀} → Bool) Bool
        (boolPiMVAlgebra _) (ofBooleanAlgebra Bool)) :=
  @MVHom.mk B (({u : StoneSpectrum B // u ≠ u₀} → Bool) × Bool) (ofBooleanAlgebra B)
    (@MVAlgebra.instMVAlgebraProd
      ({u : StoneSpectrum B // u ≠ u₀} → Bool) Bool (boolPiMVAlgebra _) (ofBooleanAlgebra Bool))
    (fun b ↦ (fun u ↦ u.1.indicator b, u₀.indicator b))
    (by ext u; exacts [u.1.indicator_eq_false_iff.mpr u.1.bot_notMem,
      u₀.indicator_eq_false_iff.mpr u₀.bot_notMem])
    (fun b ↦ by ext u; exacts [stone_indicator_compl u.1 b, stone_indicator_compl u₀ b])
    (fun a b ↦ by ext u; exacts [stone_indicator_sup u.1 a b, stone_indicator_sup u₀ a b])

/-- Evaluation of `stoneSplitEmbedding B u₀ b`. -/
@[simp, grind =] theorem stoneSplitEmbedding_apply (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) (b : B) :
    stoneSplitEmbedding B u₀ b =
      (fun u : {u : StoneSpectrum B // u ≠ u₀} ↦ u.1.indicator b, u₀.indicator b) := rfl

/-- `stoneSplitEmbedding B u₀` is injective. -/
theorem stoneSplitEmbedding_injective (B : Type*) [BooleanAlgebra B] (u₀ : StoneSpectrum B) :
    Function.Injective (stoneSplitEmbedding B u₀) := by
  intro a b hab; apply StoneSpectrum.basicSet_injective; ext u
  rw [StoneSpectrum.mem_basicSet, StoneSpectrum.mem_basicSet,
    ← StoneSpectrum.indicator_eq_true_iff, ← StoneSpectrum.indicator_eq_true_iff]
  by_cases hu : u = u₀
  · subst hu; exact eq_iff_iff.mp (congrArg (· = true) (congrArg Prod.snd hab))
  · exact eq_iff_iff.mp (congrArg (· = true) (congrFun (congrArg Prod.fst hab) ⟨u, hu⟩))

/-- Boolean–radical gluing MV-subalgebra inside `({u : StoneSpectrum B // u ≠ u₀} → Bool) × P`. -/
noncomputable def booleanRadicalGlue (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) (P : Type*) [MVAlgebra P] (hP : IsPerfect P) :
    @MVSubalgebra (({u : StoneSpectrum B // u ≠ u₀} → Bool) × P) (glueAmbientMVAlgebra B u₀ P) :=
  let _ : MVAlgebra B := ofBooleanAlgebra B
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  let _ : MVAlgebra (({u : StoneSpectrum B // u ≠ u₀} → Bool) × P) := glueAmbientMVAlgebra B u₀ P
  { carrier := {x | ∃ b : B, stoneSplitEmbedding B u₀ b = (x.1, hP.toBoolHom x.2)}
    mvZero_mem' := by
      exact ⟨⊥, Prod.ext
        (funext fun u ↦ u.1.indicator_eq_false_iff.mpr u.1.bot_notMem)
        ((u₀.indicator_eq_false_iff.mpr u₀.bot_notMem).trans hP.toBoolHom.map_mvZero.symm)⟩
    mvNeg_mem' := fun {x} ⟨b, hb⟩ ↦ by
      exact ⟨bᶜ, Prod.ext
        (funext fun u ↦ (stone_indicator_compl u.1 b).trans
          (congrArg Bool.not (congrFun (congrArg Prod.fst hb) u)))
        ((stone_indicator_compl u₀ b).trans
          ((congrArg Bool.not (congrArg Prod.snd hb)).trans (hP.toBoolHom.map_mvNeg x.2).symm))⟩
    mvAdd_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      exact ⟨a ⊔ b, Prod.ext
        (funext fun u ↦ (stone_indicator_sup u.1 a b).trans
          (congrArg₂ Bool.or (congrFun (congrArg Prod.fst ha) u)
            (congrFun (congrArg Prod.fst hb) u)))
        ((stone_indicator_sup u₀ a b).trans
          ((congrArg₂ Bool.or (congrArg Prod.snd ha) (congrArg Prod.snd hb)).trans
            (hP.toBoolHom.map_mvAdd x.2 y.2).symm))⟩ }

/-- Membership characterization of `booleanRadicalGlue B u₀ P hP`. -/
@[simp, grind =] theorem mem_booleanRadicalGlue_iff {B : Type*} [BooleanAlgebra B]
    {u₀ : StoneSpectrum B} {P : Type*} [MVAlgebra P] {hP : IsPerfect P}
    {x : ({u : StoneSpectrum B // u ≠ u₀} → Bool) × P} :
    x ∈ booleanRadicalGlue B u₀ P hP ↔
      ∃ b : B, stoneSplitEmbedding B u₀ b = (x.1, hP.toBoolHom x.2) := Iff.rfl

/-- `booleanRadicalGlue B u₀ P hP` belongs to Chang's variety $V(C)$. -/
theorem isInVC_booleanRadicalGlue (B : Type*) [BooleanAlgebra B] (u₀ : StoneSpectrum B)
    (P : Type*) [MVAlgebra P] (hP : IsPerfect P) :
    IsInVC (booleanRadicalGlue B u₀ P hP) := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  exact (IsInVC.prod (IsInVC.pi fun _ ↦ isInVC_ofBooleanAlgebra Bool) hP.isInVC).subalgebra _

private lemma hP_toBoolHom_ite {Q : Type*} [MVAlgebra Q] (hQ : IsPerfect Q) (c : Bool) :
    hQ.toBoolHom (if c then (mvOne : Q) else mvZero) = c := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  cases c <;> [exact hQ.toBoolHom.map_mvZero; exact hQ.toBoolHom.map_mvOne]

private lemma isBoolean_glue_pair (B : Type*) [BooleanAlgebra B] (u₀ : StoneSpectrum B)
    (P : Type*) [MVAlgebra P] (u : {u : StoneSpectrum B // u ≠ u₀} → Bool)
    (h : ∀ i, @IsBoolean Bool (ofBooleanAlgebra Bool) (u i)) (c : Bool) :
    @IsBoolean (({u : StoneSpectrum B // u ≠ u₀} → Bool) × P) (glueAmbientMVAlgebra B u₀ P)
      (u, if c then (mvOne : P) else mvZero) := by
  let _ : MVAlgebra (({u : StoneSpectrum B // u ≠ u₀} → Bool) × P) := glueAmbientMVAlgebra B u₀ P
  apply Prod.ext (funext h)
  cases c <;> [exact mvAdd_zero (mvZero : P); exact mvAdd_one (mvOne : P)]

/-- Explicit MV-algebra isomorphism `ofBooleanAlgebra B ≃_MV BooleanSkeleton (booleanRadicalGlue
B u₀ P hP)`. -/
noncomputable def booleanRadicalGlueSkeletonEquiv (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) (P : Type*) [MVAlgebra P] (hP : IsPerfect P) :
    @MVEquiv B (BooleanSkeleton (booleanRadicalGlue B u₀ P hP)) (ofBooleanAlgebra B)
      (ofBooleanAlgebra (BooleanSkeleton (booleanRadicalGlue B u₀ P hP))) :=
  let toFun : B → BooleanSkeleton (booleanRadicalGlue B u₀ P hP) := fun b ↦
    ⟨⟨((stoneSplitEmbedding B u₀ b).1,
        if (stoneSplitEmbedding B u₀ b).2 then (mvOne : P) else mvZero),
      by exact ⟨b, Prod.ext rfl (hP_toBoolHom_ite hP _).symm⟩⟩,
     by exact Subtype.ext (isBoolean_glue_pair B u₀ P (stoneSplitEmbedding B u₀ b).1
       (fun u ↦ @isBoolean_ofBooleanAlgebra Bool _ ((stoneSplitEmbedding B u₀ b).1 u))
       (stoneSplitEmbedding B u₀ b).2)⟩
  @MVEquiv.mk B (BooleanSkeleton (booleanRadicalGlue B u₀ P hP)) (ofBooleanAlgebra B)
    (ofBooleanAlgebra (BooleanSkeleton (booleanRadicalGlue B u₀ P hP)))
    { toFun := toFun
      invFun := fun x ↦ Classical.choose x.1.2
      left_inv := fun b ↦ by
        exact stoneSplitEmbedding_injective B u₀
          ((Classical.choose_spec (toFun b).1.2).trans (Prod.ext rfl (hP_toBoolHom_ite hP _)))
      right_inv := fun x ↦ by
        let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
        have hs := Classical.choose_spec x.1.2
        have hfst : (stoneSplitEmbedding B u₀ (Classical.choose x.1.2)).1 = x.1.1.1 :=
          congrArg Prod.fst hs
        have hsnd : (stoneSplitEmbedding B u₀ (Classical.choose x.1.2)).2 =
            hP.toBoolHom x.1.1.2 :=
          congrArg Prod.snd hs
        have hxbool : IsBoolean x.1.1.2 :=
          congrArg (fun z : booleanRadicalGlue B u₀ P hP ↦ z.1.2) x.2
        rcases (hP.isBoolean_iff).mp hxbool with hp0 | hp1
        · have hite : (if (stoneSplitEmbedding B u₀ (Classical.choose x.1.2)).2
              then (mvOne : P) else mvZero) = mvZero := by
            rw [hsnd, hp0, hP.toBoolHom.map_mvZero]; rfl
          exact Subtype.ext (Subtype.ext (Prod.ext hfst (hite.trans hp0.symm)))
        · have hite : (if (stoneSplitEmbedding B u₀ (Classical.choose x.1.2)).2
              then (mvOne : P) else mvZero) = mvOne := by
            rw [hsnd, hp1, hP.toBoolHom.map_mvOne]; rfl
          exact Subtype.ext (Subtype.ext (Prod.ext hfst (hite.trans hp1.symm))) }
    (by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact funext fun u ↦ u.1.indicator_eq_false_iff.mpr u.1.bot_notMem
      · have h0 : (stoneSplitEmbedding B u₀ (⊥ : B)).2 = false :=
          u₀.indicator_eq_false_iff.mpr u₀.bot_notMem
        change (if (stoneSplitEmbedding B u₀ (⊥ : B)).2 then (mvOne : P) else mvZero) = mvZero
        rw [h0]; rfl)
    (fun b ↦ by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact funext fun u ↦ stone_indicator_compl u.1 b
      · have hn : (stoneSplitEmbedding B u₀ (bᶜ)).2 = !(stoneSplitEmbedding B u₀ b).2 :=
          stone_indicator_compl u₀ b
        change (if (stoneSplitEmbedding B u₀ (bᶜ)).2 then (mvOne : P) else mvZero) =
          mvNeg (if (stoneSplitEmbedding B u₀ b).2 then (mvOne : P) else mvZero)
        rw [hn]; rcases (stoneSplitEmbedding B u₀ b).2 with _ | _ <;> simp [← mvOne_def, mvNeg_one])
    (fun a b ↦ by
      let _ : MVAlgebra (({u : StoneSpectrum B // u ≠ u₀} → Bool) × P) :=
        glueAmbientMVAlgebra B u₀ P
      apply Subtype.ext
      have hbool : IsBoolean (toFun a).1 := (toFun a).2
      change (toFun (a ⊔ b)).1 = mvSup (toFun a).1 (toFun b).1
      rw [← hbool.mvAdd_eq_mvSup (toFun b).1]
      apply Subtype.ext; apply Prod.ext
      · exact funext fun u ↦ stone_indicator_sup u.1 a b
      · have ha : (stoneSplitEmbedding B u₀ (a ⊔ b)).2 =
            ((stoneSplitEmbedding B u₀ a).2 || (stoneSplitEmbedding B u₀ b).2) :=
          stone_indicator_sup u₀ a b
        change (if (stoneSplitEmbedding B u₀ (a ⊔ b)).2 then (mvOne : P) else mvZero) =
          mvAdd (if (stoneSplitEmbedding B u₀ a).2 then (mvOne : P) else mvZero)
            (if (stoneSplitEmbedding B u₀ b).2 then (mvOne : P) else mvZero)
        rw [ha]; rcases (stoneSplitEmbedding B u₀ a).2 with _ | _ <;>
          rcases (stoneSplitEmbedding B u₀ b).2 with _ | _ <;> simp [mvAdd_zero, mvAdd_one])

private lemma mem_radical_booleanRadicalGlue_iff (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) (P : Type*) [MVAlgebra P] (hP : IsPerfect P)
    {x : booleanRadicalGlue B u₀ P hP} :
    x ∈ radical (booleanRadicalGlue B u₀ P hP) ↔ x.1.1 = (fun _ ↦ false) ∧ x.1.2 ∈ radical P := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  let A := booleanRadicalGlue B u₀ P hP
  have hsnd_nsmul : ∀ (n : ℕ) (p : ({u : StoneSpectrum B // u ≠ u₀} → Bool) × P),
      (@mvNSMul _ (glueAmbientMVAlgebra B u₀ P) n p).2 = mvNSMul n p.2 := fun n p ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      change mvAdd (@mvNSMul _ (glueAmbientMVAlgebra B u₀ P) n p).2 p.2 = mvNSMul (n + 1) p.2
      rw [ih, mvNSMul_succ]
  rw [mem_radical_iff_isInfinitesimal, isInfinitesimal_iff_forall_mvNSMul_le_mvNeg]
  refine ⟨fun h ↦ ?_, fun ⟨hfst, hsnd⟩ n ↦ ?_⟩
  · have h1 := h 1; rw [mvNSMul_one, mvLe_subtype_iff] at h1
    obtain ⟨h1fst, _⟩ := mvLe_prod_iff.mp h1; refine ⟨funext fun u ↦ ?_, ?_⟩
    · have hu := mvLe_pi_iff.mp h1fst u; cases hgu : x.1.1 u
      · rfl
      · exfalso
        have htf : @mvLe Bool (ofBooleanAlgebra Bool) true false := by
          change @mvLe Bool (ofBooleanAlgebra Bool) (x.1.1 u) (x.1.1 u)ᶜ at hu
          rw [hgu] at hu; exact hu
        exact Bool.false_ne_true htf
    · rw [mem_radical_iff_isInfinitesimal, isInfinitesimal_iff_forall_mvNSMul_le_mvNeg]
      intro n; have hn := h n; rw [mvLe_subtype_iff, mvNSMul_subtype, A.coe_mvNeg] at hn
      have h2 := (mvLe_prod_iff.mp hn).2; rw [hsnd_nsmul n x.1] at h2; exact h2
  · rw [mvLe_subtype_iff, mvNSMul_subtype, A.coe_mvNeg, mvLe_prod_iff]
    refine ⟨mvLe_pi_iff.mpr fun u ↦ ?_, ?_⟩
    · change @mvLe Bool (ofBooleanAlgebra Bool) _ (x.1.1 u)ᶜ
      rw [hfst]; exact @mvLe_one Bool (ofBooleanAlgebra Bool) _
    · rw [hsnd_nsmul n x.1]
      exact (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg x.1.2).mp
        (mem_radical_iff_isInfinitesimal.mp hsnd) n

private lemma glueToPerfectA_mem (B : Type*) [BooleanAlgebra B] (u₀ : StoneSpectrum B)
    (P : Type*) [MVAlgebra P] (hP : IsPerfect P) (p : P)
    (hpMem : (fun _ ↦ hP.toBoolHom p, p) ∈ booleanRadicalGlue B u₀ P hP) :
    (⟨(fun _ ↦ hP.toBoolHom p, p), hpMem⟩ : booleanRadicalGlue B u₀ P hP) ∈
      perfectPart (booleanRadicalGlue B u₀ P hP) := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  let A := booleanRadicalGlue B u₀ P hP
  rcases hP.2 p with hp | hnp
  · exact Or.inl ((mem_radical_booleanRadicalGlue_iff B u₀ P hP).mpr
      ⟨funext fun _ ↦ hP.toBoolHom_eq_false_iff.mpr hp, hp⟩)
  · right; rw [mem_coradical_iff, mem_radical_booleanRadicalGlue_iff, A.coe_mvNeg]
    refine ⟨funext fun _ ↦ ?_, hnp⟩
    change (hP.toBoolHom p)ᶜ = false; rw [hP.toBoolHom_eq_true_iff.mpr hnp]; decide

/-- Explicit MV-algebra isomorphism `P ≃_MV perfectPart (booleanRadicalGlue B u₀ P hP)`. -/
noncomputable def booleanRadicalGluePerfectPartEquiv (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) (P : Type*) [MVAlgebra P] (hP : IsPerfect P) :
    MVEquiv P (perfectPart (booleanRadicalGlue B u₀ P hP)) :=
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  { toFun := fun p ↦
      let hmem : (fun _ ↦ hP.toBoolHom p, p) ∈ booleanRadicalGlue B u₀ P hP :=
        ⟨if hP.toBoolHom p then ⊤ else ⊥, by
          rcases h : hP.toBoolHom p with _ | _ <;> ext u <;> simp⟩
      ⟨⟨(fun _ ↦ hP.toBoolHom p, p), hmem⟩, by exact glueToPerfectA_mem B u₀ P hP p hmem⟩
    invFun := fun x ↦ x.1.1.2
    left_inv := fun _ ↦ rfl
    right_inv := fun x ↦ by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · rcases x.2 with hx | hcx
        · obtain ⟨hfst, hrad⟩ := (mem_radical_booleanRadicalGlue_iff B u₀ P hP).mp hx
          rw [hfst]; exact funext fun _ ↦ hP.toBoolHom_eq_false_iff.mpr hrad
        · obtain ⟨hfst, hrad⟩ := (mem_radical_booleanRadicalGlue_iff B u₀ P hP).mp hcx
          have htrue : hP.toBoolHom x.1.1.2 = true := hP.toBoolHom_eq_true_iff.mpr hrad
          ext u; change hP.toBoolHom x.1.1.2 = x.1.1.1 u; rw [htrue]
          rcases hx1 : x.1.1.1 u with _ | _
          · exfalso
            have h0 : (mvNeg x.1 : booleanRadicalGlue B u₀ P hP).1.1 u = true := by
              change (x.1.1.1 u)ᶜ = true; rw [hx1]; decide
            exact Bool.false_ne_true ((congrFun hfst u).symm.trans h0)
          · rfl
      · rfl
    map_mvZero' := Subtype.ext (Subtype.ext (Prod.ext (funext fun _ ↦ hP.toBoolHom.map_mvZero) rfl))
    map_mvNeg' := fun p ↦
      Subtype.ext (Subtype.ext (Prod.ext (funext fun _ ↦ hP.toBoolHom.map_mvNeg p) rfl))
    map_mvAdd' := fun p q ↦
      Subtype.ext (Subtype.ext (Prod.ext (funext fun _ ↦ hP.toBoolHom.map_mvAdd p q) rfl)) }

/-- Explicit bijection `radical P ≃ radical (booleanRadicalGlue B u₀ P hP)`. -/
noncomputable def booleanRadicalGlueRadicalEquiv (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) (P : Type*) [MVAlgebra P] (hP : IsPerfect P) :
    radical P ≃ radical (booleanRadicalGlue B u₀ P hP) :=
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  { toFun := fun p ↦
      ⟨⟨(fun _ ↦ false, p.1), ⟨⊥, by ext u <;> simp [hP.toBoolHom_eq_false_iff.mpr p.2]⟩⟩,
       by exact (mem_radical_booleanRadicalGlue_iff B u₀ P hP).mpr ⟨rfl, p.2⟩⟩
    invFun := fun x ↦ ⟨x.1.1.2, by exact ((mem_radical_booleanRadicalGlue_iff B u₀ P hP).mp x.2).2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun x ↦ by
      exact Subtype.ext (Subtype.ext (Prod.ext
        ((mem_radical_booleanRadicalGlue_iff B u₀ P hP).mp x.2).1.symm rfl)) }

/-- `booleanRadicalGlueRadicalEquiv` preserves and reflects `mvLe`. -/
theorem booleanRadicalGlueRadicalEquiv_mvLe_iff (B : Type*) [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) (P : Type*) [MVAlgebra P] (hP : IsPerfect P) (x y : radical P) :
    mvLe (booleanRadicalGlueRadicalEquiv B u₀ P hP x).1
      (booleanRadicalGlueRadicalEquiv B u₀ P hP y).1 ↔ mvLe x.1 y.1 := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  rw [mvLe_subtype_iff, mvLe_prod_iff]; exact and_iff_right (mvLe_refl _)

/-- **Boolean–Radical Gluing Theorem**: realizes any nontrivial Boolean algebra `B` and perfect
MV-algebra `P` inside an algebra `A ∈ V(C)` with matching Boolean skeleton and perfect part. -/
theorem boolean_radical_gluing {B : Type u} {P : Type v}
    [BooleanAlgebra B] [Nontrivial B] [MVAlgebra P] (hP : IsPerfect P) :
    ∃ (A : Type (max u v)) (_ : MVAlgebra A), IsInVC A ∧
      Nonempty (@MVEquiv B (BooleanSkeleton A)
        (ofBooleanAlgebra B) (ofBooleanAlgebra (BooleanSkeleton A))) ∧
      Nonempty (MVEquiv P (perfectPart A)) ∧
      ∃ e : radical P ≃ radical A,
        (∀ x y : radical P, mvLe (e x).1 (e y).1 ↔ mvLe x.1 y.1) ∧
        (e ⟨mvZero, (radical P).mvZero_mem⟩).1 = mvZero ∧
        (∀ x y : radical P,
          (e ⟨mvAdd x.1 y.1, (radical P).mvAdd_mem x.2 y.2⟩).1 = mvAdd (e x).1 (e y).1) ∧
        (∀ x y : radical P,
          (e ⟨mvInf x.1 y.1, (radical P).mvInf_mem_left x.2 y.1⟩).1 = mvInf (e x).1 (e y).1) ∧
        (∀ x y : radical P,
          (e ⟨mvSup x.1 y.1, (radical P).mvSup_mem_iff.mpr ⟨x.2, y.2⟩⟩).1 =
            mvSup (e x).1 (e y).1) ∧
        (∀ x y : radical P,
          (e ⟨mvSub x.1 y.1, (radical P).mem_of_mvLe (mvMul_le_left x.1 (mvNeg y.1)) x.2⟩).1 =
            mvSub (e x).1 (e y).1) ∧
        (∀ x y : radical P,
          IsPartialAddDefined (e x).1 (e y).1 ↔ IsPartialAddDefined x.1 y.1) := by
  obtain ⟨u₀⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr ‹Nontrivial B›
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  let e := booleanRadicalGlueRadicalEquiv B u₀ P hP
  refine ⟨booleanRadicalGlue B u₀ P hP, inferInstance, isInVC_booleanRadicalGlue B u₀ P hP,
    ⟨booleanRadicalGlueSkeletonEquiv B u₀ P hP⟩, ⟨booleanRadicalGluePerfectPartEquiv B u₀ P hP⟩,
    e, booleanRadicalGlueRadicalEquiv_mvLe_iff B u₀ P hP, rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ Subtype.ext (Prod.ext (funext fun _ ↦ rfl) rfl),
    fun _ _ ↦ Subtype.ext (Prod.ext (funext fun _ ↦ rfl) rfl),
    fun _ _ ↦ Subtype.ext (Prod.ext (funext fun _ ↦ rfl) rfl),
    fun x y ↦ by
      rw [isPartialAddDefined_iff, isPartialAddDefined_iff, Subtype.ext_iff, Prod.ext_iff]
      exact and_iff_right rfl⟩
end BooleanRadicalGluing
end MVAlgebra
