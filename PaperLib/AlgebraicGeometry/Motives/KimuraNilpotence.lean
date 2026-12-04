module

public import PaperLib.AlgebraicGeometry.Motives.NagataHigman
public import PaperLib.AlgebraicGeometry.Motives.SymmetricProjector
public import PaperLib.CategoryTheory.Preadditive.MorphismIdeal

import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Kimura–O'Sullivan–André–Kahn Nilpotence, Conservativity, and Idempotent Lifting

This module establishes the categorical biproduct nilpotence, conservativity, and Newton–Hensel
orthogonal idempotent-lifting calculus for `TauCeti.MorphismIdeal` and
`PaperLib.CategoryTheory.negligibleIdeal`, and combines it with André–Kahn partial-trace power
vanishing and the Dubnov–Ivanov–Nagata–Higman theorem to prove the Kimura–O'Sullivan–André–Kahn
theorem:

- **General morphism-ideal biproduct bounds, conservativity, and idempotent lifting**:
  `PaperLib.CategoryTheory.MorphismIdeal.isNilpotentOfBound_of_iso_biprod` proves the $2 N_+ N_-$
  pigeonhole sign-insertion bound across binary biproducts, while
  `PaperLib.CategoryTheory.MorphismIdeal.isZero_iff_isZero_quotientFunctor_obj`,
  `PaperLib.CategoryTheory.MorphismIdeal.isIso_iff_isIso_quotientFunctor_map`, and
  `PaperLib.CategoryTheory.MorphismIdeal.exists_orthogonal_idempotent_lift` establish zero-object
  conservativity, isomorphism conservativity, and strict orthogonal idempotent lifting modulo nil
  corner ideals.
- **Kimura–O'Sullivan–André–Kahn pure-parity and mixed-parity nilpotence**:
  `PaperLib.CategoryTheory.isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero`,
  `PaperLib.CategoryTheory.isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_parity_biprod`,
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.exists_isNilpotentOfBound_negligibleEndTwoSidedIdeal`,
  and
  `PaperLib.CategoryTheory.isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero`
  establish ideal nilpotence $\mathcal{N}(X, X)^{2^{\max(d, 1)} - 1} = 0$ on pure-parity objects
  and $\mathcal{N}(X, X)^{2 N_+ N_-} = 0$ on mixed-parity Kimura finite-dimensional objects.
- **Conservativity, phantom vanishing, and idempotent lifting on Kimura objects**:
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.isZero_tfae`,
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.isIso_iff_isIso_toNumericalQuotient_map`, and
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.exists_orthogonal_idempotent_lift_toNumericalQuotient`.

## Main declarations

- `PaperLib.CategoryTheory.MorphismIdeal.isNilpotentOfBound_of_iso`,
  `PaperLib.CategoryTheory.MorphismIdeal.isNilpotentOfBound_biprod`,
  `PaperLib.CategoryTheory.MorphismIdeal.isNilpotentOfBound_of_iso_biprod`
- `PaperLib.CategoryTheory.MorphismIdeal.isZero_iff_isZero_quotientFunctor_obj`,
  `PaperLib.CategoryTheory.MorphismIdeal.isZero_iff_id_mem_hom`,
  `PaperLib.CategoryTheory.MorphismIdeal.isIso_iff_isIso_quotientFunctor_map`,
  `PaperLib.CategoryTheory.MorphismIdeal.exists_orthogonal_idempotent_lift`
- `PaperLib.CategoryTheory.negligibleEndTwoSidedIdeal`,
  `PaperLib.CategoryTheory.isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero`,
  `PaperLib.CategoryTheory.isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_parity_biprod`,
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.exists_isNilpotentOfBound_negligibleEndTwoSidedIdeal`,
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal`,
  `PaperLib.CategoryTheory.isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero`
- `PaperLib.CategoryTheory.IsKimuraFiniteDim.isZero_iff_isZero_toNumericalQuotient_obj`,
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.isZero_iff_id_mem_negligibleIdeal`,
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.isZero_tfae`,
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.isIso_iff_isIso_toNumericalQuotient_map`,
  `PaperLib.CategoryTheory.IsKimuraFiniteDim.exists_orthogonal_idempotent_lift_toNumericalQuotient`
-/

open scoped ZeroObject PaperLib.CategoryTheory.MonoidalIdeal
  PaperLib.CategoryTheory.MonoidalQuotient
open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti

universe v u

namespace PaperLib.CategoryTheory

namespace MorphismIdeal

open TauCeti.MorphismIdeal

section PathHelpers

private lemma exists_strictMono_nat_of_le_card :
    ∀ {m : ℕ} {S : Finset ℕ}, m + 1 ≤ S.card →
      ∃ idx : ℕ → ℕ, (∀ i j, i < j → j ≤ m → idx i < idx j) ∧ ∀ r ≤ m, idx r ∈ S
  | 0, S, hS =>
    let ⟨a, ha⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.one_pos hS)
    ⟨fun _ ↦ a, fun _ _ hij hj ↦ by omega, fun _ _ ↦ ha⟩
  | m + 1, S, hS => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let top := S.max' hne
    have hcard' : m + 1 ≤ (S.erase top).card := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem S hne)]; omega
    obtain ⟨idx', hmono', hmem'⟩ := exists_strictMono_nat_of_le_card hcard'
    refine ⟨fun r ↦ if r = m + 1 then top else idx' r, fun i j hij hj ↦ ?_, fun r hr ↦ ?_⟩
    · have hi : i ≠ m + 1 := by omega
      by_cases hjm : j = m + 1
      · subst hjm; simp only [hi, ↓reduceIte]; have hmem_i := hmem' i (by omega)
        exact lt_of_le_of_ne (Finset.le_max' S _ (Finset.mem_of_mem_erase hmem_i))
          (Finset.mem_erase.mp hmem_i).1
      · simp only [hi, hjm, ↓reduceIte]; exact hmono' i j hij (by omega)
    · by_cases hrm : r = m + 1
      · simp [hrm, top, Finset.max'_mem S hne]
      · simp only [hrm, ↓reduceIte]; exact Finset.mem_of_mem_erase (hmem' r (by omega))

variable {C : Type u} [Category.{v} C]

private def compList {X : C} : List (X ⟶ X) → (X ⟶ X)
  | [] => 𝟙 X
  | f :: fs => f ≫ compList fs

private lemma compList_append {X : C} (l₁ l₂ : List (X ⟶ X)) :
    compList (l₁ ++ l₂) = compList l₁ ≫ compList l₂ := by
  induction l₁ with | nil => simp [compList] | cons _ _ ih => simp [compList, ih, Category.assoc]

private def intervalComp {X : C} (f : ℕ → (X ⟶ X)) (a : ℕ) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | d + 1 => intervalComp f a d ≫ f (a + d)

private lemma intervalComp_add {X : C} (f : ℕ → (X ⟶ X)) (a d₁ d₂ : ℕ) :
    intervalComp f a (d₁ + d₂) = intervalComp f a d₁ ≫ intervalComp f (a + d₁) d₂ := by
  induction d₂ with
  | zero => simp [intervalComp]
  | succ _ ih => rw [Nat.add_succ, intervalComp, intervalComp, ih, Category.assoc, Nat.add_assoc]

private lemma intervalComp_split {X : C} (f : ℕ → (X ⟶ X)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalComp f a (c - a) = intervalComp f a (b - a) ≫ intervalComp f b (c - b) := by
  rw [show c - a = (b - a) + (c - b) by omega, intervalComp_add, show a + (b - a) = b by omega]

private lemma compList_eq_intervalComp {X : C} [Zero (X ⟶ X)] (l : List (X ⟶ X)) :
    compList l = intervalComp (fun i ↦ l.getD i 0) 0 l.length := by
  have hcongr : ∀ {f g : ℕ → (X ⟶ X)} {d : ℕ},
      (∀ i < d, f i = g i) → intervalComp f 0 d = intervalComp g 0 d := fun {f g d} h ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [intervalComp, intervalComp, ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
        Nat.zero_add, h d (Nat.lt_succ_self d)]
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [compList_append, compList, compList, Category.comp_id, List.length_append,
      List.length_singleton, intervalComp, Nat.zero_add,
      hcongr (g := fun i ↦ xs.getD i 0) (fun i hi ↦ by
        simp [List.getD, List.getElem?_append_left hi]), ← ih]
    simp [List.getD]

private lemma asHom_list_prod_eq_compList_reverse {X : C} :
    ∀ l : List (End X), l.prod.asHom = compList (l.reverse.map End.asHom)
  | [] => rfl
  | _ :: us => by
    rw [List.prod_cons, End.mul_asHom X, asHom_list_prod_eq_compList_reverse us,
      List.reverse_cons, List.map_append, compList_append]; simp [compList]

end PathHelpers

section BiproductNilpotence

variable {C : Type u} [Category.{v} C] [Preadditive C]

private lemma compList_eq_zero_of_isNilpotentOfBound (I : MorphismIdeal C) {X : C} {N : ℕ}
    (hN : (I.endTwoSidedIdeal X).IsNilpotentOfBound N)
    {l : List (X ⟶ X)} (hl : ∀ f ∈ l, f ∈ I.hom X X) (hlen : l.length = N) : compList l = 0 := by
  let le : List (End X) := l.reverse.map End.of
  have hasHom := congrArg End.asHom <| hN le (fun u hu ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
    exact mem_endTwoSidedIdeal_iff.mpr (hl f (List.mem_reverse.mp hf))) (by simp [le, hlen])
  rw [asHom_list_prod_eq_compList_reverse] at hasHom
  have hmap : le.reverse.map End.asHom = l := by simp [le, List.map_map, Function.comp_def]
  rwa [hmap, End.zero_asHom] at hasHom

private lemma intervalComp_mem_of_pos (I : MorphismIdeal C) {X : C}
    {f : ℕ → (X ⟶ X)} (hf : ∀ i, f i ∈ I.hom X X) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    intervalComp f a d ∈ I.hom X X := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hd)
  rw [intervalComp]; exact I.comp_mem_left _ (hf (a + d'))

private def factorIdeal (I : MorphismIdeal C) (Y Z : C) : TwoSidedIdeal (End Z) :=
  TwoSidedIdeal.span {u : End Z | ∃ (a : Z ⟶ Y) (g : Y ⟶ Y) (b : Y ⟶ Z),
    g ∈ I.hom Y Y ∧ u.asHom = a ≫ g ≫ b}

private lemma factorIdeal_le {I : MorphismIdeal C} {Y Z : C} (P : End Z → Prop)
    (h0 : P 0) (hadd : ∀ {x y}, P x → P y → P (x + y)) (hneg : ∀ {x}, P x → P (-x))
    (hgen : ∀ (c x d : End Z) (a : Z ⟶ Y) (g : Y ⟶ Y) (b : Y ⟶ Z),
      g ∈ I.hom Y Y → x.asHom = a ≫ g ≫ b → P (c * x * d))
    {u : End Z} (hu : u ∈ factorIdeal I Y Z) : P u :=
  let H : AddSubgroup (End Z) :=
    { carrier := {t : End Z | P t}, zero_mem' := h0, add_mem' := hadd, neg_mem' := hneg }
  have hsub : (factorIdeal I Y Z : Set (End Z)) ⊆ H := by
    rw [factorIdeal, TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff]
    rintro c x ⟨a, g, b, hg, hx⟩ d; exact hgen c x d a g b hg hx
  hsub hu

private lemma mul_prod_factorIdeal_eq_zero (I : MorphismIdeal C) {Y Z : C} {Nneg : ℕ}
    (hNneg : (I.endTwoSidedIdeal Y).IsNilpotentOfBound Nneg) :
    ∀ (k : ℕ) (acc : List (Y ⟶ Y)),
      (∀ g ∈ acc, g ∈ I.hom Y Y) → acc.length + k = Nneg →
      ∀ (a₀ : Z ⟶ Y) (b₀ : Y ⟶ Z) {l : List (End Z)},
        (∀ u ∈ l, u ∈ factorIdeal I Y Z) → l.length = k →
        End.of (a₀ ≫ compList acc ≫ b₀) * l.prod = 0
  | 0, acc, hacc, hlen_acc, a₀, b₀, l, _, hlen => by
    rw [List.eq_nil_of_length_eq_zero hlen, List.prod_nil, mul_one,
      compList_eq_zero_of_isNilpotentOfBound I hNneg hacc (by omega), zero_comp, comp_zero]; rfl
  | k + 1, acc, hacc, hlen_acc, a₀, b₀, l, hl, hlen => by
    cases l with
    | nil => simp at hlen
    | cons u us =>
      rw [List.prod_cons, ← mul_assoc]
      refine factorIdeal_le (fun v ↦ (End.of (a₀ ≫ compList acc ≫ b₀) * v) * us.prod = 0)
        (by simp) (fun hx hy ↦ by rw [mul_add, add_mul, hx, hy, add_zero])
        (fun hx ↦ by rw [mul_neg, neg_mul, hx, neg_zero])
        (fun c x d a₁ g₁ b₁ hg₁ hx ↦ ?_) (hl u List.mem_cons_self)
      rw [show End.of (a₀ ≫ compList acc ≫ b₀) * (c * x * d) =
          End.of ((d.asHom ≫ a₁) ≫ compList ((g₁ ≫ b₁ ≫ c.asHom ≫ a₀) :: acc) ≫ b₀) from
        End.ext (by simp only [End.mul_asHom Z, hx, compList, Category.assoc])]
      refine mul_prod_factorIdeal_eq_zero I hNneg k ((g₁ ≫ b₁ ≫ c.asHom ≫ a₀) :: acc) ?_
        (by simp; omega) (d.asHom ≫ a₁) b₀
        (fun v hv ↦ hl v (List.mem_cons_of_mem u hv)) (Nat.succ.inj hlen)
      intro g hg; rcases List.mem_cons.mp hg with rfl | hg_acc
      · exact I.comp_mem_right (b₁ ≫ c.asHom ≫ a₀) hg₁
      · exact hacc g hg_acc

private lemma isNilpotentOfBound_factorIdeal (I : MorphismIdeal C) {Y Z : C} {Nneg : ℕ}
    (hpos : 1 ≤ Nneg) (hNneg : (I.endTwoSidedIdeal Y).IsNilpotentOfBound Nneg) :
    (factorIdeal I Y Z).IsNilpotentOfBound Nneg := fun l hl hlen ↦ by
  cases l with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons u us =>
    rw [List.prod_cons]
    refine factorIdeal_le (fun v ↦ v * us.prod = 0) (by simp)
      (fun hx hy ↦ by rw [add_mul, hx, hy, add_zero]) (fun hx ↦ by rw [neg_mul, hx, neg_zero])
      (fun c x d a₀ g₀ b₀ hg₀ hx ↦ ?_) (hl u List.mem_cons_self)
    rw [show c * x * d = End.of ((d.asHom ≫ a₀) ≫ compList [g₀] ≫ (b₀ ≫ c.asHom)) from
      End.ext (by simp only [End.mul_asHom Z, hx, compList, Category.comp_id, Category.assoc])]
    exact mul_prod_factorIdeal_eq_zero I hNneg (Nneg - 1) [g₀]
      (fun g hg ↦ (List.mem_singleton.mp hg) ▸ hg₀) (by simp; omega)
      (d.asHom ≫ a₀) (b₀ ≫ c.asHom) (fun v hv ↦ hl v (List.mem_cons_of_mem u hv))
      (by simp only [List.length_cons] at hlen; omega)

/-- Isomorphic objects have isomorphic endomorphism corner ideals, preserving
`IsNilpotentOfBound`. -/
public theorem isNilpotentOfBound_of_iso (I : MorphismIdeal C) {X Y : C} (e : X ≅ Y) {N : ℕ}
    (hY : (I.endTwoSidedIdeal Y).IsNilpotentOfBound N) :
    (I.endTwoSidedIdeal X).IsNilpotentOfBound N := by
  let φ : End X ≃+* End Y :=
    { toFun := fun u ↦ End.of (e.inv ≫ u.asHom ≫ e.hom)
      invFun := fun v ↦ End.of (e.hom ≫ v.asHom ≫ e.inv)
      left_inv := fun u ↦ End.ext (by simp [Category.assoc])
      right_inv := fun v ↦ End.ext (by simp [Category.assoc])
      map_mul' := fun u₁ u₂ ↦ End.ext (by simp [End.mul_asHom X, End.mul_asHom Y, Category.assoc])
      map_add' := fun u₁ u₂ ↦ End.ext (by simp [Preadditive.comp_add, Preadditive.add_comp]) }
  have hcomap : (I.endTwoSidedIdeal Y).comap φ.toRingHom = I.endTwoSidedIdeal X := by
    ext u; rw [TwoSidedIdeal.mem_comap, mem_endTwoSidedIdeal_iff, mem_endTwoSidedIdeal_iff]
    change e.inv ≫ u.asHom ≫ e.hom ∈ I.hom Y Y ↔ u.asHom ∈ I.hom X X
    exact ⟨fun h ↦ by simpa [Category.assoc] using I.comp_mem_left e.hom (I.comp_mem_right e.inv h),
      fun h ↦ I.comp_mem_left e.inv (I.comp_mem_right e.hom h)⟩
  rwa [← hcomap, TwoSidedIdeal.isNilpotentOfBound_comap_ringEquiv_iff]

section HasBinaryBiproducts

variable [HasBinaryBiproducts C]

private noncomputable def biprodProj (Xpos Xneg : C) (b : Bool) : (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg) :=
  cond b (biprod.fst ≫ biprod.inl) (biprod.snd ≫ biprod.inr)

private lemma biprodProj_idem (Xpos Xneg : C) (b : Bool) :
    biprodProj Xpos Xneg b ≫ biprodProj Xpos Xneg b = biprodProj Xpos Xneg b := by
  cases b <;> simp [biprodProj]

private noncomputable def signPath (Xpos Xneg : C)
    (f : ℕ → (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg)) (s : ℕ → Bool) : ℕ → (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg)
  | 0 => biprodProj Xpos Xneg (s 0)
  | m + 1 => signPath Xpos Xneg f s m ≫ f m ≫ biprodProj Xpos Xneg (s (m + 1))

private def extendBool {m : ℕ} (w : Fin (m + 1) → Bool) (i : ℕ) : Bool :=
  if h : i < m + 1 then w ⟨i, h⟩ else true

private lemma signPath_eq_biprodProj_comp_intervalComp (Xpos Xneg : C)
    (f : ℕ → (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg)) (s : ℕ → Bool) :
    ∀ m : ℕ, signPath Xpos Xneg f s m = biprodProj Xpos Xneg (s 0) ≫
      intervalComp (fun i ↦ biprodProj Xpos Xneg (s i) ≫ f i ≫ biprodProj Xpos Xneg (s (i + 1))) 0 m
  | 0 => by simp [signPath, intervalComp]
  | m + 1 => by
    let step := fun i ↦ biprodProj Xpos Xneg (s i) ≫ f i ≫ biprodProj Xpos Xneg (s (i + 1))
    have hend : ∀ k : ℕ, biprodProj Xpos Xneg (s 0) ≫ intervalComp step 0 k ≫
        biprodProj Xpos Xneg (s k) = biprodProj Xpos Xneg (s 0) ≫ intervalComp step 0 k := by
      intro k; induction k with
      | zero => simp [intervalComp, biprodProj_idem]
      | succ _ _ => simp only [step, intervalComp, Nat.zero_add, Category.assoc, biprodProj_idem]
    rw [signPath, signPath_eq_biprodProj_comp_intervalComp Xpos Xneg f s m, intervalComp,
      Nat.zero_add, ← Category.assoc (biprodProj Xpos Xneg (s 0)), ← Category.assoc,
      ← Category.assoc]
    simpa only [Category.assoc] using
      congrArg (· ≫ f m ≫ biprodProj Xpos Xneg (s (m + 1))) (hend m).symm

private lemma intervalComp_stepHom_ends (Xpos Xneg : C)
    (f : ℕ → (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg)) (s : ℕ → Bool) {a b : ℕ} (hab : a < b) :
    intervalComp (fun i ↦ biprodProj Xpos Xneg (s i) ≫ f i ≫ biprodProj Xpos Xneg (s (i + 1)))
        a (b - a) = biprodProj Xpos Xneg (s a) ≫
      intervalComp (fun i ↦ biprodProj Xpos Xneg (s i) ≫ f i ≫ biprodProj Xpos Xneg (s (i + 1)))
        a (b - a) ≫ biprodProj Xpos Xneg (s b) := by
  let step := fun i ↦ biprodProj Xpos Xneg (s i) ≫ f i ≫ biprodProj Xpos Xneg (s (i + 1))
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (Nat.sub_pos_of_lt hab))
  have hright : intervalComp step a (b - a) ≫ biprodProj Xpos Xneg (s b) =
      intervalComp step a (b - a) := by
    rw [show s b = s (a + (b - a)) by rw [Nat.add_sub_of_le (Nat.le_of_lt hab)], hd']
    simp only [step, intervalComp, Nat.add_assoc, Category.assoc, biprodProj_idem]
  have hleft : biprodProj Xpos Xneg (s a) ≫ intervalComp step a (b - a) =
      intervalComp step a (b - a) := by
    rw [hd', show d'.succ = 1 + d' by omega, intervalComp_add]
    simp only [step, intervalComp, Nat.add_zero, Category.id_comp, ← Category.assoc,
      biprodProj_idem]
  change intervalComp step a (b - a) = biprodProj Xpos Xneg (s a) ≫
    (intervalComp step a (b - a) ≫ biprodProj Xpos Xneg (s b))
  rw [hright, hleft]

private lemma intervalComp_stepHom_true_chain (Xpos Xneg : C)
    (f : ℕ → (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg)) (s : ℕ → Bool) (idx : ℕ → ℕ) :
    ∀ {r : ℕ}, 1 ≤ r →
      (∀ i j, i < j → j ≤ r → idx i < idx j) → (∀ j ≤ r, s (idx j) = true) →
      intervalComp (fun i ↦ biprodProj Xpos Xneg (s i) ≫ f i ≫ biprodProj Xpos Xneg (s (i + 1)))
          (idx 0) (idx r - idx 0) =
        biprod.fst ≫ compList ((List.range r).map fun j ↦ biprod.inl ≫
          intervalComp (fun i ↦ biprodProj Xpos Xneg (s i) ≫ f i ≫ biprodProj Xpos Xneg (s (i + 1)))
            (idx j) (idx (j + 1) - idx j) ≫ biprod.fst) ≫ biprod.inl
  | 0, hr, _, _ => absurd hr (Nat.not_succ_le_zero 0)
  | 1, _, hmono, htrue => by
    rw [intervalComp_stepHom_ends Xpos Xneg f s (hmono 0 1 Nat.one_pos le_rfl),
      htrue 0 (by omega), htrue 1 le_rfl]
    simp only [List.range_one, List.map, compList, Category.comp_id, biprodProj, Bool.cond_true,
      Nat.zero_add, Category.assoc]
  | r + 2, _, hmono, htrue => by
    let r' := r + 1
    have hr' : 1 ≤ r' := Nat.succ_pos r
    have h0r : idx 0 ≤ idx r' := Nat.le_of_lt (hmono 0 r' hr' (Nat.le_succ r'))
    have hrr1 : idx r' ≤ idx (r' + 1) :=
      Nat.le_of_lt (hmono r' (r' + 1) (Nat.lt_succ_self r') le_rfl)
    have ih1 := intervalComp_stepHom_true_chain Xpos Xneg f s idx hr'
      (fun i j hij hj ↦ hmono i j hij (Nat.le_succ_of_le hj))
      (fun j hj ↦ htrue j (Nat.le_succ_of_le hj))
    have ih2 := intervalComp_stepHom_true_chain Xpos Xneg f s (fun k ↦ idx (r' + k)) le_rfl
      (fun i j hij hj ↦ hmono (r' + i) (r' + j) (by omega) (by omega))
      (fun j hj ↦ htrue (r' + j) (by omega))
    simp only [Nat.add_zero] at ih2
    have hrange : List.range (r + 2) = List.range r' ++ [r'] := List.range_succ
    rw [intervalComp_split _ h0r hrr1, ih1, ih2, hrange, List.map_append, compList_append]
    simp only [List.range_one, List.map, compList, Category.comp_id, Nat.add_zero, Category.assoc,
      biprod.inl_fst_assoc]

private lemma intervalComp_eq_sum_signPath (Xpos Xneg : C)
    (f : ℕ → (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg)) :
    ∀ m : ℕ, intervalComp f 0 m = ∑ w : Fin (m + 1) → Bool, signPath Xpos Xneg f (extendBool w) m
  | 0 => by
    rw [intervalComp, Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b ↦ biprodProj Xpos Xneg b) (fun w ↦ by simp [signPath, extendBool])]
    simp [biprodProj, biprod.total]
  | m + 1 => by
    have hcongr : ∀ {s₁ s₂ : ℕ → Bool} {k : ℕ}, (∀ i ≤ k, s₁ i = s₂ i) →
        signPath Xpos Xneg f s₁ k = signPath Xpos Xneg f s₂ k := fun {s₁ s₂ k} hs ↦ by
      induction k with
      | zero => simp [signPath, hs 0 le_rfl]
      | succ k ih =>
        rw [signPath, signPath, ih (fun i hi ↦ hs i (Nat.le_succ_of_le hi)), hs (k + 1) le_rfl]
    rw [intervalComp, Nat.zero_add, intervalComp_eq_sum_signPath Xpos Xneg f m]
    have hsplit : (∑ w : Fin (m + 2) → Bool, signPath Xpos Xneg f (extendBool w) (m + 1)) =
        ∑ p : Bool × (Fin (m + 1) → Bool),
          (signPath Xpos Xneg f (extendBool p.2) m ≫ f m ≫ biprodProj Xpos Xneg p.1) := by
      refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 2) ↦ Bool)).symm _ _ fun w ↦ ?_
      rw [signPath, hcongr (s₂ := extendBool (Fin.init w)) fun k hk ↦ by
        have hk1 : k < m + 1 := Nat.lt_succ_of_le hk
        have hk2 : k < m + 2 := Nat.lt_succ_of_lt hk1
        simp only [extendBool, hk1, hk2, ↓reduceDIte, Fin.init]; rfl]
      simp [extendBool, Fin.last]
    rw [hsplit, Fintype.sum_prod_type_right, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_bool, ← Preadditive.comp_add, ← Preadditive.comp_add, biprodProj, biprodProj]
    simp [biprod.total]

private lemma signPath_mem_factorIdeal (I : MorphismIdeal C) {Xpos Xneg : C} {Npos : ℕ}
    (hpos : 1 ≤ Npos) (hNpos : (I.endTwoSidedIdeal Xpos).IsNilpotentOfBound Npos)
    {f : ℕ → (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg)} (hf : ∀ i, f i ∈ I.hom _ _) (s : ℕ → Bool) :
    End.of (signPath Xpos Xneg f s (2 * Npos)) ∈ factorIdeal I Xneg (Xpos ⊞ Xneg) := by
  let step := fun i ↦ biprodProj Xpos Xneg (s i) ≫ f i ≫ biprodProj Xpos Xneg (s (i + 1))
  have hstep_mem : ∀ i, step i ∈ I.hom _ _ := fun i ↦ I.comp_mem_left _ (I.comp_mem_right _ (hf i))
  rw [signPath_eq_biprodProj_comp_intervalComp]
  let S_false := (Finset.range (2 * Npos + 1)).filter (fun i ↦ s i = false)
  let S_true := (Finset.range (2 * Npos + 1)).filter (fun i ↦ s i = true)
  by_cases hfalse : 2 ≤ S_false.card
  · obtain ⟨idx, hmono, hmem⟩ := exists_strictMono_nat_of_le_card (m := 1) hfalse
    have hi0 : idx 0 ∈ S_false := hmem 0 (by omega)
    have hi1 : idx 1 ∈ S_false := hmem 1 le_rfl
    have hlt01 : idx 0 < idx 1 := hmono 0 1 Nat.one_pos le_rfl
    have hle1 : idx 1 ≤ 2 * Npos :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi1).1)
    have hsplit1 := intervalComp_split step (Nat.zero_le (idx 0))
      (le_trans (Nat.le_of_lt hlt01) hle1)
    simp only [Nat.sub_zero] at hsplit1
    have hmid : intervalComp step (idx 0) (idx 1 - idx 0) = biprod.snd ≫
        (biprod.inr ≫ intervalComp step (idx 0) (idx 1 - idx 0) ≫ biprod.snd) ≫ biprod.inr := by
      have hends := intervalComp_stepHom_ends Xpos Xneg f s hlt01
      rw [(Finset.mem_filter.mp hi0).2, (Finset.mem_filter.mp hi1).2] at hends
      exact hends.trans (by simp only [biprodProj, Bool.cond_false, Category.assoc]; rfl)
    rw [hsplit1, intervalComp_split step (Nat.le_of_lt hlt01) hle1, hmid]
    refine TwoSidedIdeal.subset_span ⟨biprodProj Xpos Xneg (s 0) ≫
      intervalComp step 0 (idx 0) ≫ biprod.snd,
      biprod.inr ≫ intervalComp step (idx 0) (idx 1 - idx 0) ≫ biprod.snd,
      biprod.inr ≫ intervalComp step (idx 1) (2 * Npos - idx 1),
      I.comp_mem_left _ (I.comp_mem_right _
        (intervalComp_mem_of_pos I hstep_mem _ (Nat.sub_pos_of_lt hlt01))), ?_⟩
    simp only [Category.assoc]
  · have hsum_card : S_true.card + S_false.card = 2 * Npos + 1 := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := Finset.range (2 * Npos + 1)) (fun i ↦ s i = true)
      have heq : (Finset.range (2 * Npos + 1)).filter (fun i ↦ ¬ s i = true) = S_false := by
        ext i; cases s i <;> simp [S_false]
      rwa [heq, Finset.card_range] at hcard
    obtain ⟨idx, hmono, hmem⟩ :=
      exists_strictMono_nat_of_le_card (m := Npos) (S := S_true) (by omega)
    have hle_top : idx Npos ≤ 2 * Npos :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hmem Npos le_rfl)).1)
    have hle0 : idx 0 ≤ idx Npos := Nat.le_of_lt (hmono 0 Npos hpos le_rfl)
    have hsplit1 := intervalComp_split step (Nat.zero_le (idx 0)) (le_trans hle0 hle_top)
    simp only [Nat.sub_zero] at hsplit1
    have hchain := intervalComp_stepHom_true_chain Xpos Xneg f s idx hpos hmono
      (fun j hj ↦ (Finset.mem_filter.mp (hmem j hj)).2)
    have hblocks_zero : compList ((List.range Npos).map fun j ↦
        biprod.inl ≫ intervalComp step (idx j) (idx (j + 1) - idx j) ≫ biprod.fst) = 0 := by
      refine compList_eq_zero_of_isNilpotentOfBound I hNpos (fun g hg ↦ ?_) (by simp)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      exact I.comp_mem_left _ (I.comp_mem_right _ (intervalComp_mem_of_pos I hstep_mem _
        (Nat.sub_pos_of_lt (hmono j (j + 1) (Nat.lt_succ_self j) (List.mem_range.mp hj)))))
    rw [hsplit1, intervalComp_split step hle0 hle_top, hchain, hblocks_zero,
      zero_comp, comp_zero, zero_comp, comp_zero, comp_zero]
    exact (factorIdeal I Xneg (Xpos ⊞ Xneg)).zero_mem

/-- **Mixed-Parity Biproduct Nilpotence Bound**: if $1 \le N_+$, $1 \le N_-$,
`I.endTwoSidedIdeal Xpos` is word-nilpotent of bound $N_+$, and `I.endTwoSidedIdeal Xneg` is
word-nilpotent of bound $N_-$, then `I.endTwoSidedIdeal (Xpos ⊞ Xneg)` is word-nilpotent of bound
$2 N_+ N_-$. -/
public theorem isNilpotentOfBound_biprod (I : MorphismIdeal C) {Xpos Xneg : C} {Npos Nneg : ℕ}
    (hpos : 1 ≤ Npos) (hneg : 1 ≤ Nneg)
    (hNpos : (I.endTwoSidedIdeal Xpos).IsNilpotentOfBound Npos)
    (hNneg : (I.endTwoSidedIdeal Xneg).IsNilpotentOfBound Nneg) :
    (I.endTwoSidedIdeal (Xpos ⊞ Xneg)).IsNilpotentOfBound (2 * Npos * Nneg) := by
  have hblock : ∀ {l : List (End (Xpos ⊞ Xneg))},
      (∀ u ∈ l, u ∈ I.endTwoSidedIdeal (Xpos ⊞ Xneg)) →
      l.length = 2 * Npos → l.prod ∈ factorIdeal I Xneg (Xpos ⊞ Xneg) := fun {l} hl hlen ↦ by
    let lhom : List (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg) := l.reverse.map End.asHom
    have hf_mem : ∀ i : ℕ, lhom.getD i 0 ∈ I.hom (Xpos ⊞ Xneg) (Xpos ⊞ Xneg) := fun i ↦ by
      by_cases hi : i < lhom.length
      · obtain ⟨u, hu, heq⟩ := List.mem_map.mp (List.getElem_mem hi)
        simpa [List.getD, List.getElem?_eq_getElem hi, ← heq] using
          mem_endTwoSidedIdeal_iff.mp (hl u (List.mem_reverse.mp hu))
      · simp [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hi), zero_mem]
    have hprod_eq : l.prod = ∑ w : Fin (2 * Npos + 1) → Bool,
        End.of (signPath Xpos Xneg (fun i ↦ lhom.getD i 0) (extendBool w) (2 * Npos)) := by
      apply End.ext
      rw [asHom_list_prod_eq_compList_reverse, compList_eq_intervalComp,
        show lhom.length = 2 * Npos by simp [lhom, hlen], intervalComp_eq_sum_signPath]
      have hsum_asHom : ∀ (S : Finset (Fin (2 * Npos + 1) → Bool))
          (g : (Fin (2 * Npos + 1) → Bool) → (Xpos ⊞ Xneg ⟶ Xpos ⊞ Xneg)),
          (∑ w ∈ S, End.of (g w)).asHom = ∑ w ∈ S, g w := fun S g ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, End.add_asHom, ih]
      exact (hsum_asHom Finset.univ _).symm
    rw [hprod_eq]
    exact sum_mem fun w _ ↦
      signPath_mem_factorIdeal I hpos hNpos hf_mem (extendBool w)
  have hgroup : ∀ (m : ℕ) {l : List (End (Xpos ⊞ Xneg))},
      (∀ u ∈ l, u ∈ I.endTwoSidedIdeal (Xpos ⊞ Xneg)) → l.length = 2 * Npos * m →
      ∃ blks : List (End (Xpos ⊞ Xneg)),
        (∀ b ∈ blks, b ∈ factorIdeal I Xneg (Xpos ⊞ Xneg)) ∧
          blks.length = m ∧ l.prod = blks.prod := fun m ↦ by
    induction m with
    | zero =>
      intro l _ hlen
      have hnil_l : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil_l; exact ⟨[], by simp, rfl, rfl⟩
    | succ m ih =>
      intro l hl hlen
      let l₁ := l.take (2 * Npos)
      have hle_len : 2 * Npos ≤ l.length := by
        rw [hlen]; exact Nat.le_mul_of_pos_right (2 * Npos) (Nat.succ_pos m)
      have hl₂_len : (l.drop (2 * Npos)).length = 2 * Npos * m := by
        simp only [List.length_drop, hlen, Nat.mul_succ, Nat.add_sub_cancel]
      obtain ⟨blks, hblks_mem, hblks_len, hblks_prod⟩ :=
        ih (fun u hu ↦ hl u (List.mem_of_mem_drop hu)) hl₂_len
      refine ⟨l₁.prod :: blks, ?_, by simp [hblks_len], ?_⟩
      · intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact hblock (fun u hu ↦ hl u (List.mem_of_mem_take hu)) (List.length_take_of_le hle_len)
        · exact hblks_mem b hb'
      · rw [← List.take_append_drop (2 * Npos) l, List.prod_append, List.prod_cons, hblks_prod]
  intro l hl hlen
  obtain ⟨blks, hblks_mem, hblks_len, hblks_prod⟩ := hgroup Nneg hl hlen
  rw [hblks_prod]; exact isNilpotentOfBound_factorIdeal I hneg hNneg blks hblks_mem hblks_len

/-- **Mixed-Parity Biproduct Nilpotence Bound Across Isomorphisms**: if $X \cong X_+ \oplus X_-$,
$1 \le N_+$, $1 \le N_-$, `I.endTwoSidedIdeal Xpos` has bound $N_+$, and
`I.endTwoSidedIdeal Xneg` has bound $N_-$, then `I.endTwoSidedIdeal X` has bound $2 N_+ N_-$. -/
public theorem isNilpotentOfBound_of_iso_biprod (I : MorphismIdeal C) {X Xpos Xneg : C}
    (e : X ≅ Xpos ⊞ Xneg) {Npos Nneg : ℕ} (hpos : 1 ≤ Npos) (hneg : 1 ≤ Nneg)
    (hNpos : (I.endTwoSidedIdeal Xpos).IsNilpotentOfBound Npos)
    (hNneg : (I.endTwoSidedIdeal Xneg).IsNilpotentOfBound Nneg) :
    (I.endTwoSidedIdeal X).IsNilpotentOfBound (2 * Npos * Nneg) :=
  isNilpotentOfBound_of_iso I e (isNilpotentOfBound_biprod I hpos hneg hNpos hNneg)

end HasBinaryBiproducts

end BiproductNilpotence

section ConservativityAndIdempotents

variable {C : Type u} [Category.{v} C] [Preadditive C] (I : MorphismIdeal C)

/-- **Zero-Object Conservativity**: when every endomorphism in `I.endTwoSidedIdeal X` is nilpotent,
$X$ is a zero object in $C$ if and only if its image `I.quotientFunctor.obj X` is a zero object in
$C / I$. -/
public theorem isZero_iff_isZero_quotientFunctor_obj {X : C}
    (hX : ∀ u ∈ I.endTwoSidedIdeal X, IsNilpotent u) :
    IsZero X ↔ IsZero (I.quotientFunctor.obj X) := by
  rw [I.isZero_quotientFunctor_obj_iff, IsZero.iff_id_eq_zero]
  refine ⟨fun hid ↦ hid ▸ zero_mem _, fun hid ↦ ?_⟩
  obtain ⟨m, hm⟩ := hX (1 : End X) (mem_endTwoSidedIdeal_iff.mpr hid)
  exact congrArg End.asHom (by simpa only [one_pow] using hm : (1 : End X) = 0)

/-- **Phantom Vanishing Criterion**: when every endomorphism in `I.endTwoSidedIdeal X` is
nilpotent, $X$ is a zero object in $C$ if and only if $\mathrm{id}_X \in I(X, X)$. -/
public theorem isZero_iff_id_mem_hom {X : C} (hX : ∀ u ∈ I.endTwoSidedIdeal X, IsNilpotent u) :
    IsZero X ↔ 𝟙 X ∈ I.hom X X :=
  (isZero_iff_isZero_quotientFunctor_obj I hX).trans (I.isZero_quotientFunctor_obj_iff X)

/-- **Isomorphism Conservativity**: if every endomorphism in `I.endTwoSidedIdeal X` and in
`I.endTwoSidedIdeal Y` is nilpotent, then $f : X \to Y$ is an isomorphism in $C$ if and only if
`I.quotientFunctor.map f` is an isomorphism in $C / I$. -/
public theorem isIso_iff_isIso_quotientFunctor_map {X Y : C}
    (hX : ∀ u ∈ I.endTwoSidedIdeal X, IsNilpotent u)
    (hY : ∀ v ∈ I.endTwoSidedIdeal Y, IsNilpotent v) (f : X ⟶ Y) :
    IsIso f ↔ IsIso (I.quotientFunctor.map f) := by
  refine ⟨fun _ ↦ inferInstance, fun hf ↦ ?_⟩
  obtain ⟨g, hfg, hgf⟩ := (I.isIso_quotientFunctor_map_iff f).mp hf
  obtain ⟨uX, huX⟩ := (hX (End.of (𝟙 X - f ≫ g)) (by
    rw [mem_endTwoSidedIdeal_iff, ← neg_sub]; exact neg_mem hfg)).isUnit_one_sub
  obtain ⟨uY, hvY⟩ := (hY (End.of (𝟙 Y - g ≫ f)) (by
    rw [mem_endTwoSidedIdeal_iff, ← neg_sub]; exact neg_mem hgf)).isUnit_one_sub
  have hfg_unit : (uX : End X) = End.of (f ≫ g) := by rw [huX]; exact End.ext (by simp)
  have hgf_unit : (uY : End Y) = End.of (g ≫ f) := by rw [hvY]; exact End.ext (by simp)
  let r : Y ⟶ X := g ≫ (↑uX⁻¹ : End X).asHom
  let s : Y ⟶ X := (↑uY⁻¹ : End Y).asHom ≫ g
  have hfr : f ≫ r = 𝟙 X := by
    have h1 := congrArg End.asHom uX.inv_mul
    rw [End.mul_asHom X, hfg_unit] at h1; simpa [r, Category.assoc] using h1
  have hsf : s ≫ f = 𝟙 Y := by
    have h2 := congrArg End.asHom uY.mul_inv
    rw [End.mul_asHom Y, hgf_unit] at h2; simpa [s, Category.assoc] using h2
  have hrs : s = r := by
    rw [← Category.comp_id s, ← hfr, ← Category.assoc, hsf, Category.id_comp]
  exact ⟨⟨r, hfr, hrs ▸ hsf⟩⟩

/-- **Strict Orthogonal Idempotent Lifting**: if every endomorphism in `I.endTwoSidedIdeal X` is
nilpotent, then every idempotent endomorphism $\bar{e}$ of `I.quotientFunctor.obj X` lifts to an
idempotent $e : X \to X$ with complementary orthogonal idempotent $\mathrm{id}_X - e$ lifting
$\mathrm{id} - \bar{e}$. -/
public theorem exists_orthogonal_idempotent_lift {X : C}
    (hX : ∀ u ∈ I.endTwoSidedIdeal X, IsNilpotent u)
    (ebar : I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj X) (hebar : ebar ≫ ebar = ebar) :
    ∃ e : X ⟶ X, e ≫ e = e ∧ I.quotientFunctor.map e = ebar ∧
      (𝟙 X - e) ≫ (𝟙 X - e) = 𝟙 X - e ∧ e ≫ (𝟙 X - e) = 0 ∧ (𝟙 X - e) ≫ e = 0 ∧
      I.quotientFunctor.map (𝟙 X - e) = 𝟙 (I.quotientFunctor.obj X) - ebar := by
  obtain ⟨a₀, ha₀⟩ := I.quotientFunctor.map_surjective ebar
  have hd₀ : (End.of a₀) ^ 2 - End.of a₀ ∈ I.endTwoSidedIdeal X := by
    rw [mem_endTwoSidedIdeal_iff, sq, End.sub_asHom, End.mul_asHom X]
    change a₀ ≫ a₀ - a₀ ∈ I.hom X X
    rw [← I.quotientFunctor_map_eq_iff, I.quotientFunctor.map_comp, ha₀, hebar]
  obtain ⟨eEnd, heEnd_idem, heEnd_mod⟩ :=
    TwoSidedIdeal.exists_idempotent_lift_of_isNilpotent hX hd₀
  let e : X ⟶ X := eEnd.asHom
  have he_idem : e ≫ e = e := by
    have h := congrArg End.asHom heEnd_idem; rwa [End.mul_asHom X] at h
  have he_map : I.quotientFunctor.map e = ebar := by
    rw [← ha₀]; exact I.quotientFunctor_map_eq_iff.mpr (mem_endTwoSidedIdeal_iff.mp heEnd_mod)
  exact ⟨e, he_idem, he_map,
    by simp [Preadditive.sub_comp, Preadditive.comp_sub, he_idem],
    by simp [Preadditive.comp_sub, he_idem],
    by simp [Preadditive.sub_comp, he_idem],
    by rw [I.quotientFunctor.map_sub, I.quotientFunctor.map_id, he_map]⟩

end ConservativityAndIdempotents

end MorphismIdeal

section NumericalQuotientSpecialization

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C]

/-- The two-sided ideal $\mathcal{N}(X, X) \subseteq \mathrm{End}_C(X)$ of numerically trivial
endomorphisms of $X$. -/
@[expose] public noncomputable def negligibleEndTwoSidedIdeal (X : C) : TwoSidedIdeal (End X) :=
  (negligibleIdeal C).toMorphismIdeal.endTwoSidedIdeal X

/-- Definitional unfolding of `PaperLib.CategoryTheory.negligibleEndTwoSidedIdeal`. -/
public lemma negligibleEndTwoSidedIdeal_def (X : C) :
    negligibleEndTwoSidedIdeal X = (negligibleIdeal C).toMorphismIdeal.endTwoSidedIdeal X := rfl

/-- An endomorphism `u : End X` belongs to `negligibleEndTwoSidedIdeal X` if and only if
`u.asHom ∈ (negligibleIdeal C).hom X X`. -/
@[simp, grind =] public lemma mem_negligibleEndTwoSidedIdeal_iff {X : C} {u : End X} :
    u ∈ negligibleEndTwoSidedIdeal X ↔ u.asHom ∈ (negligibleIdeal C).hom X X :=
  TauCeti.MorphismIdeal.mem_endTwoSidedIdeal_iff

/-- Mixed-parity biproduct bound specialized to `negligibleEndTwoSidedIdeal`: if
$X \cong X_+ \oplus X_-$, $\mathcal{N}(X_+, X_+)^{N_+} = 0$ ($N_+ \ge 1$), and
$\mathcal{N}(X_-, X_-)^{N_-} = 0$ ($N_- \ge 1$), then $\mathcal{N}(X, X)^{2 N_+ N_-} = 0$. -/
public theorem isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_iso_biprod [HasBinaryBiproducts C]
    {X Xpos Xneg : C} (e : X ≅ Xpos ⊞ Xneg) {Npos Nneg : ℕ}
    (hpos : 1 ≤ Npos) (hneg : 1 ≤ Nneg)
    (hNpos : (negligibleEndTwoSidedIdeal Xpos).IsNilpotentOfBound Npos)
    (hNneg : (negligibleEndTwoSidedIdeal Xneg).IsNilpotentOfBound Nneg) :
    (negligibleEndTwoSidedIdeal X).IsNilpotentOfBound (2 * Npos * Nneg) :=
  MorphismIdeal.isNilpotentOfBound_of_iso_biprod (negligibleIdeal C).toMorphismIdeal e
    hpos hneg hNpos hNneg

/-- Zero-object conservativity along `toNumericalQuotient C` when every negligible endomorphism of
$X$ is nilpotent. -/
public theorem isZero_iff_isZero_toNumericalQuotient_obj {X : C}
    (hX : ∀ u : End X, u.asHom ∈ (negligibleIdeal C).hom X X → IsNilpotent u) :
    IsZero X ↔ IsZero ((toNumericalQuotient C).obj X) :=
  MorphismIdeal.isZero_iff_isZero_quotientFunctor_obj (negligibleIdeal C).toMorphismIdeal
    fun u hu ↦ hX u (TauCeti.MorphismIdeal.mem_endTwoSidedIdeal_iff.mp hu)

/-- Phantom vanishing criterion for `negligibleIdeal C`: when every negligible endomorphism of $X$
is nilpotent, $X$ is a zero object if and only if $\mathrm{id}_X \in \mathcal{N}(X, X)$. -/
public theorem isZero_iff_id_mem_negligibleIdeal {X : C}
    (hX : ∀ u : End X, u.asHom ∈ (negligibleIdeal C).hom X X → IsNilpotent u) :
    IsZero X ↔ 𝟙 X ∈ (negligibleIdeal C).hom X X :=
  MorphismIdeal.isZero_iff_id_mem_hom (negligibleIdeal C).toMorphismIdeal fun u hu ↦
    hX u (TauCeti.MorphismIdeal.mem_endTwoSidedIdeal_iff.mp hu)

/-- Isomorphism conservativity along `toNumericalQuotient C`: if every negligible endomorphism of
$X$ and of $Y$ is nilpotent, then $f : X \to Y$ is an isomorphism in $C$ if and only if
`(toNumericalQuotient C).map f` is an isomorphism in `NumericalQuotient C`. -/
public theorem isIso_iff_isIso_toNumericalQuotient_map {X Y : C}
    (hX : ∀ u : End X, u.asHom ∈ (negligibleIdeal C).hom X X → IsNilpotent u)
    (hY : ∀ v : End Y, v.asHom ∈ (negligibleIdeal C).hom Y Y → IsNilpotent v) (f : X ⟶ Y) :
    IsIso f ↔ IsIso ((toNumericalQuotient C).map f) :=
  MorphismIdeal.isIso_iff_isIso_quotientFunctor_map (negligibleIdeal C).toMorphismIdeal
    (fun u hu ↦ hX u (TauCeti.MorphismIdeal.mem_endTwoSidedIdeal_iff.mp hu))
    (fun v hv ↦ hY v (TauCeti.MorphismIdeal.mem_endTwoSidedIdeal_iff.mp hv)) f

/-- Strict orthogonal idempotent lifting along `toNumericalQuotient C`: if every negligible
endomorphism of $X$ is nilpotent, then every idempotent $\bar{e}$ on
`(toNumericalQuotient C).obj X` lifts to an idempotent $e : X \to X$ with complementary orthogonal
idempotent $\mathrm{id}_X - e$ lifting $\mathrm{id} - \bar{e}$. -/
public theorem exists_orthogonal_idempotent_lift_toNumericalQuotient {X : C}
    (hX : ∀ u : End X, u.asHom ∈ (negligibleIdeal C).hom X X → IsNilpotent u)
    (ebar : (toNumericalQuotient C).obj X ⟶ (toNumericalQuotient C).obj X)
    (hebar : ebar ≫ ebar = ebar) :
    ∃ e : X ⟶ X, e ≫ e = e ∧ (toNumericalQuotient C).map e = ebar ∧
      (𝟙 X - e) ≫ (𝟙 X - e) = 𝟙 X - e ∧ e ≫ (𝟙 X - e) = 0 ∧ (𝟙 X - e) ≫ e = 0 ∧
      (toNumericalQuotient C).map (𝟙 X - e) = 𝟙 ((toNumericalQuotient C).obj X) - ebar :=
  MorphismIdeal.exists_orthogonal_idempotent_lift (negligibleIdeal C).toMorphismIdeal
    (fun u hu ↦ hX u (TauCeti.MorphismIdeal.mem_endTwoSidedIdeal_iff.mp hu)) ebar hebar

end NumericalQuotientSpecialization

section KimuraNilpotenceTheorem

private lemma one_le_two_pow_max_sub_one (d : ℕ) : 1 ≤ 2 ^ max d 1 - 1 := by
  have h2 : 2 ≤ 2 ^ max d 1 :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (le_max_right d 1))
  omega

section PureAndMixedParity

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C]
  [SymmetricCategory C] [RigidCategory C]

/-- **Kimura–O'Sullivan–André–Kahn Theorem (i)** (even-parity power vanishing): if
`antisymmetrizer X (d + 1) = 0`, then every $u \in \mathcal{N}(X, X)$ satisfies $u^d = 0$. -/
public theorem pow_eq_zero_of_mem_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero
    {X : C} {d : ℕ} (halt : antisymmetrizer X (d + 1) = 0)
    {u : End X} (hu : u ∈ negligibleEndTwoSidedIdeal X) : u ^ d = 0 :=
  pow_eq_zero_of_antisymmetrizer_eq_zero halt (mem_negligibleEndTwoSidedIdeal_iff.mp hu)

/-- If `antisymmetrizer X (d + 1) = 0`, then every $u \in \mathcal{N}(X, X)$ satisfies
$u^{\max(d, 1)} = 0$. -/
public theorem pow_max_eq_zero_of_mem_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero
    {X : C} {d : ℕ} (halt : antisymmetrizer X (d + 1) = 0)
    {u : End X} (hu : u ∈ negligibleEndTwoSidedIdeal X) : u ^ max d 1 = 0 :=
  pow_eq_zero_of_le (le_max_left d 1)
    (pow_eq_zero_of_mem_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero halt hu)

/-- **Kimura–O'Sullivan–André–Kahn Theorem (i)** (even-parity ideal nilpotence bound): if
`antisymmetrizer X (d + 1) = 0`, then $\mathcal{N}(X, X)^{2^{\max(d, 1)} - 1} = 0$. -/
public theorem isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero
    {X : C} {d : ℕ} (halt : antisymmetrizer X (d + 1) = 0) :
    (negligibleEndTwoSidedIdeal X).IsNilpotentOfBound (2 ^ max d 1 - 1) :=
  TwoSidedIdeal.isNilpotentOfBound_nagata_higman (le_max_right d 1) fun _ hu ↦
    pow_max_eq_zero_of_mem_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero halt hu

/-- **Kimura–O'Sullivan–André–Kahn Theorem (i)** (odd-parity power vanishing): if
`symmetrizer X (d + 1) = 0`, then every $u \in \mathcal{N}(X, X)$ satisfies $u^d = 0$. -/
public theorem pow_eq_zero_of_mem_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero
    {X : C} {d : ℕ} (hsym : symmetrizer X (d + 1) = 0)
    {u : End X} (hu : u ∈ negligibleEndTwoSidedIdeal X) : u ^ d = 0 :=
  pow_eq_zero_of_symmetrizer_eq_zero hsym (mem_negligibleEndTwoSidedIdeal_iff.mp hu)

/-- If `symmetrizer X (d + 1) = 0`, then every $u \in \mathcal{N}(X, X)$ satisfies
$u^{\max(d, 1)} = 0$. -/
public theorem pow_max_eq_zero_of_mem_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero
    {X : C} {d : ℕ} (hsym : symmetrizer X (d + 1) = 0)
    {u : End X} (hu : u ∈ negligibleEndTwoSidedIdeal X) : u ^ max d 1 = 0 :=
  pow_eq_zero_of_le (le_max_left d 1)
    (pow_eq_zero_of_mem_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero hsym hu)

/-- **Kimura–O'Sullivan–André–Kahn Theorem (i)** (odd-parity ideal nilpotence bound): if
`symmetrizer X (d + 1) = 0`, then $\mathcal{N}(X, X)^{2^{\max(d, 1)} - 1} = 0$. -/
public theorem isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero
    {X : C} {d : ℕ} (hsym : symmetrizer X (d + 1) = 0) :
    (negligibleEndTwoSidedIdeal X).IsNilpotentOfBound (2 ^ max d 1 - 1) :=
  TwoSidedIdeal.isNilpotentOfBound_nagata_higman (le_max_right d 1) fun _ hu ↦
    pow_max_eq_zero_of_mem_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero hsym hu

/-- For any evenly finite-dimensional object $X$, `negligibleEndTwoSidedIdeal X` is word-nilpotent
of some positive bound $N \ge 1$. -/
public theorem IsEvenlyFiniteDim.exists_isNilpotentOfBound_negligibleEndTwoSidedIdeal
    {X : C} (hX : IsEvenlyFiniteDim X) :
    ∃ N ≥ 1, (negligibleEndTwoSidedIdeal X).IsNilpotentOfBound N := by
  obtain ⟨d, hd⟩ := isEvenlyFiniteDim_iff.mp hX
  exact ⟨2 ^ max d 1 - 1, one_le_two_pow_max_sub_one d,
    isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero hd⟩

/-- For any oddly finite-dimensional object $X$, `negligibleEndTwoSidedIdeal X` is word-nilpotent
of some positive bound $N \ge 1$. -/
public theorem IsOddlyFiniteDim.exists_isNilpotentOfBound_negligibleEndTwoSidedIdeal
    {X : C} (hX : IsOddlyFiniteDim X) :
    ∃ N ≥ 1, (negligibleEndTwoSidedIdeal X).IsNilpotentOfBound N := by
  obtain ⟨d, hd⟩ := isOddlyFiniteDim_iff.mp hX
  exact ⟨2 ^ max d 1 - 1, one_le_two_pow_max_sub_one d,
    isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero hd⟩

section BinaryBiproducts

variable [HasBinaryBiproducts C]

/-- **Kimura–O'Sullivan–André–Kahn Theorem (ii)** (explicit mixed-parity bound): if
$X \cong X_+ \oplus X_-$ with `antisymmetrizer Xpos (d₁ + 1) = 0` and
`symmetrizer Xneg (d₂ + 1) = 0`, then `negligibleEndTwoSidedIdeal X` is word-nilpotent of bound
$2 (2^{\max(d_1, 1)} - 1) (2^{\max(d_2, 1)} - 1)$. -/
public theorem isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_parity_biprod
    {X Xpos Xneg : C} (e : X ≅ Xpos ⊞ Xneg) {d₁ d₂ : ℕ}
    (halt : antisymmetrizer Xpos (d₁ + 1) = 0) (hsym : symmetrizer Xneg (d₂ + 1) = 0) :
    (negligibleEndTwoSidedIdeal X).IsNilpotentOfBound
      (2 * (2 ^ max d₁ 1 - 1) * (2 ^ max d₂ 1 - 1)) :=
  isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_iso_biprod e
    (one_le_two_pow_max_sub_one d₁) (one_le_two_pow_max_sub_one d₂)
    (isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_antisymmetrizer_eq_zero halt)
    (isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_symmetrizer_eq_zero hsym)

/-- **Kimura–O'Sullivan–André–Kahn Theorem (ii)**: for every Kimura–O'Sullivan finite-dimensional
object $X$, the two-sided ideal $\mathcal{N}(X, X) \subseteq \mathrm{End}_C(X)$ is word-nilpotent
of some positive bound $N \ge 1$. -/
public theorem IsKimuraFiniteDim.exists_isNilpotentOfBound_negligibleEndTwoSidedIdeal
    {X : C} (hX : IsKimuraFiniteDim X) :
    ∃ N ≥ 1, (negligibleEndTwoSidedIdeal X).IsNilpotentOfBound N := by
  obtain ⟨Xpos, Xneg, hpos, hneg, ⟨e⟩⟩ := isKimuraFiniteDim_iff.mp hX
  obtain ⟨d₁, hd₁⟩ := isEvenlyFiniteDim_iff.mp hpos
  obtain ⟨d₂, hd₂⟩ := isOddlyFiniteDim_iff.mp hneg
  have h1 := one_le_two_pow_max_sub_one d₁
  have h2 := one_le_two_pow_max_sub_one d₂
  exact ⟨2 * (2 ^ max d₁ 1 - 1) * (2 ^ max d₂ 1 - 1),
    Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.one_pos h2) |>.trans'
      (Nat.le_mul_of_pos_left _ (by decide) |>.trans' h1),
    isNilpotentOfBound_negligibleEndTwoSidedIdeal_of_parity_biprod e hd₁ hd₂⟩

/-- Every endomorphism in `negligibleEndTwoSidedIdeal X` of a Kimura–O'Sullivan finite-dimensional
object $X$ is nilpotent in `End X`. -/
public theorem IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal
    {X : C} (hX : IsKimuraFiniteDim X) {u : End X} (hu : u ∈ negligibleEndTwoSidedIdeal X) :
    IsNilpotent u := by
  obtain ⟨_, _, hN⟩ :=
    IsKimuraFiniteDim.exists_isNilpotentOfBound_negligibleEndTwoSidedIdeal hX
  exact hN.isNilpotent hu

/-- Categorical morphism form of `IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal`:
every numerically trivial endomorphism $f : X \to X$ of a Kimura–O'Sullivan finite-dimensional
object satisfies `(End.of f ^ m).asHom = 0` for some $m \in \mathbb{N}$. -/
public theorem IsKimuraFiniteDim.exists_pow_asHom_eq_zero_of_mem_negligibleIdeal
    {X : C} (hX : IsKimuraFiniteDim X) {f : X ⟶ X} (hf : f ∈ (negligibleIdeal C).hom X X) :
    ∃ m : ℕ, (End.of f ^ m).asHom = 0 := by
  obtain ⟨m, hm⟩ := IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal hX
    (mem_negligibleEndTwoSidedIdeal_iff.mpr hf)
  exact ⟨m, congrArg End.asHom hm⟩

end BinaryBiproducts

end PureAndMixedParity

section ConservativityAndIdempotentsKimura

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C]
  [SymmetricCategory C] [RigidCategory C] [HasBinaryBiproducts C]

/-- **Kimura–O'Sullivan–André–Kahn Theorem (iii)** (zero-object conservativity): a
Kimura–O'Sullivan finite-dimensional object $X$ is a zero object in $C$ if and only if
`(toNumericalQuotient C).obj X` is a zero object in `NumericalQuotient C`. -/
public theorem IsKimuraFiniteDim.isZero_iff_isZero_toNumericalQuotient_obj
    {X : C} (hX : IsKimuraFiniteDim X) :
    IsZero X ↔ IsZero ((toNumericalQuotient C).obj X) :=
  PaperLib.CategoryTheory.isZero_iff_isZero_toNumericalQuotient_obj fun _ hu ↦
    IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal hX
      (mem_negligibleEndTwoSidedIdeal_iff.mpr hu)

/-- **Kimura–O'Sullivan–André–Kahn Theorem (iii)** (absence of nonzero phantoms): a
Kimura–O'Sullivan finite-dimensional object $X$ is a zero object in $C$ if and only if
$\mathrm{id}_X \in \mathcal{N}(X, X)$. -/
public theorem IsKimuraFiniteDim.isZero_iff_id_mem_negligibleIdeal
    {X : C} (hX : IsKimuraFiniteDim X) :
    IsZero X ↔ 𝟙 X ∈ (negligibleIdeal C).hom X X :=
  PaperLib.CategoryTheory.isZero_iff_id_mem_negligibleIdeal fun _ hu ↦
    IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal hX
      (mem_negligibleEndTwoSidedIdeal_iff.mpr hu)

/-- Three-way `List.TFAE` equivalence for zero-object detection on a Kimura–O'Sullivan
finite-dimensional object $X$. -/
public theorem IsKimuraFiniteDim.isZero_tfae {X : C} (hX : IsKimuraFiniteDim X) :
    [IsZero X,
      IsZero ((toNumericalQuotient C).obj X),
      𝟙 X ∈ (negligibleIdeal C).hom X X].TFAE := by
  tfae_have 1 ↔ 2 := IsKimuraFiniteDim.isZero_iff_isZero_toNumericalQuotient_obj hX
  tfae_have 1 ↔ 3 := IsKimuraFiniteDim.isZero_iff_id_mem_negligibleIdeal hX
  tfae_finish

/-- **Kimura–O'Sullivan–André–Kahn Theorem (iii)** (isomorphism conservativity): for any morphism
$f : X \to Y$ between Kimura–O'Sullivan finite-dimensional objects, $f$ is an isomorphism in $C$ if
and only if `(toNumericalQuotient C).map f` is an isomorphism in `NumericalQuotient C`. -/
public theorem IsKimuraFiniteDim.isIso_iff_isIso_toNumericalQuotient_map
    {X Y : C} (hX : IsKimuraFiniteDim X) (hY : IsKimuraFiniteDim Y) (f : X ⟶ Y) :
    IsIso f ↔ IsIso ((toNumericalQuotient C).map f) :=
  PaperLib.CategoryTheory.isIso_iff_isIso_toNumericalQuotient_map
    (fun _ hu ↦ IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal hX
      (mem_negligibleEndTwoSidedIdeal_iff.mpr hu))
    (fun _ hv ↦ IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal hY
      (mem_negligibleEndTwoSidedIdeal_iff.mpr hv)) f

/-- **Kimura–O'Sullivan–André–Kahn Theorem (iii)** (strict orthogonal idempotent lifting): for any
Kimura–O'Sullivan finite-dimensional object $X$, every idempotent endomorphism $\bar{e}$ of
`(toNumericalQuotient C).obj X` lifts to a strict idempotent $e : X \to X$ with complementary
orthogonal idempotent $\mathrm{id}_X - e$ lifting $\mathrm{id} - \bar{e}$. -/
public theorem IsKimuraFiniteDim.exists_orthogonal_idempotent_lift_toNumericalQuotient
    {X : C} (hX : IsKimuraFiniteDim X)
    (ebar : (toNumericalQuotient C).obj X ⟶ (toNumericalQuotient C).obj X)
    (hebar : ebar ≫ ebar = ebar) :
    ∃ e : X ⟶ X, e ≫ e = e ∧ (toNumericalQuotient C).map e = ebar ∧
      (𝟙 X - e) ≫ (𝟙 X - e) = 𝟙 X - e ∧ e ≫ (𝟙 X - e) = 0 ∧ (𝟙 X - e) ≫ e = 0 ∧
      (toNumericalQuotient C).map (𝟙 X - e) = 𝟙 ((toNumericalQuotient C).obj X) - ebar :=
  PaperLib.CategoryTheory.exists_orthogonal_idempotent_lift_toNumericalQuotient
    (fun _ hu ↦ IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal hX
      (mem_negligibleEndTwoSidedIdeal_iff.mpr hu)) ebar hebar

end ConservativityAndIdempotentsKimura

end KimuraNilpotenceTheorem

/-! ### Non-vacuity check on `FGModuleCat.{0} ℚ` -/

example :
    let U : FGModuleCat.{0} ℚ := 𝟙_ (FGModuleCat.{0} ℚ)
    Nontrivial (FGModuleCat.{0} ℚ) ∧
      Nontrivial (NumericalQuotient (FGModuleCat.{0} ℚ)) ∧
      IsKimuraFiniteDim U ∧
      ¬ IsZero U ∧
      ¬ IsZero ((toNumericalQuotient (FGModuleCat.{0} ℚ)).obj U) ∧
      ¬ IsIso (0 : U ⟶ U) ∧
      ¬ IsIso ((toNumericalQuotient (FGModuleCat.{0} ℚ)).map (0 : U ⟶ U)) := by
  dsimp only
  let U : FGModuleCat.{0} ℚ := 𝟙_ (FGModuleCat.{0} ℚ)
  have hntQ : Nontrivial (NumericalQuotient (FGModuleCat.{0} ℚ)) := by
    refine ⟨(toNumericalQuotient (FGModuleCat.{0} ℚ)).obj 0,
      (toNumericalQuotient (FGModuleCat.{0} ℚ)).obj U, fun h ↦ ?_⟩
    have hz0 : IsZero ((toNumericalQuotient (FGModuleCat.{0} ℚ)).obj 0) :=
      ((negligibleIdeal (FGModuleCat.{0} ℚ)).toMorphismIdeal.isZero_quotientFunctor_obj_iff 0).mpr
        (by rw [(Limits.isZero_zero (FGModuleCat.{0} ℚ)).eq_of_src (𝟙 0) 0]; exact zero_mem _)
    rw [h] at hz0
    have hid :=
      ((negligibleIdeal (FGModuleCat.{0} ℚ)).toMorphismIdeal.isZero_quotientFunctor_obj_iff U).mp
        hz0
    rw [negligibleIdeal_hom_unit, AddSubgroup.mem_bot] at hid
    exact one_ne_zero (α := ℚ) <|
      congrArg (fun f : U ⟶ U ↦ f.hom.hom (1 : ℚ)) hid
  have hKim : IsKimuraFiniteDim U := isEvenlyFiniteDim_tensorUnit.isKimuraFiniteDim
  have hnotZero : ¬ IsZero U := fun hzero ↦
    one_ne_zero (α := ℚ) <|
      congrArg (fun f : U ⟶ U ↦ f.hom.hom (1 : ℚ)) (hzero.eq_of_src (𝟙 U) 0)
  have hnotIso : ¬ IsIso (0 : U ⟶ U) := fun h ↦ by
    let _ := h
    have hid : (𝟙 U : U ⟶ U) = 0 := by rw [← IsIso.hom_inv_id (0 : U ⟶ U), zero_comp]
    exact one_ne_zero (α := ℚ) <| congrArg (fun f : U ⟶ U ↦ f.hom.hom (1 : ℚ)) hid
  exact ⟨instNontrivialFGModuleCatRat, hntQ, hKim, hnotZero,
    fun hz ↦ hnotZero (IsKimuraFiniteDim.isZero_iff_isZero_toNumericalQuotient_obj hKim |>.mpr hz),
    hnotIso,
    fun hi ↦ hnotIso
      ((IsKimuraFiniteDim.isIso_iff_isIso_toNumericalQuotient_map hKim hKim (0 : U ⟶ U)).mpr hi)⟩

end PaperLib.CategoryTheory
