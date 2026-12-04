module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.JoyalSmallObject

/-!
# Countable Subcomplex Closure for Joyal Trivial Cofibrations

This module builds coherent closed `K₀`-subcomplex systems inside the explicit `ℕ`-step
factorization `k0Colim f` and combines them with countable closure for trivial Kan fibrations to
prove Lurie's countable subcomplex theorem (`SSet.exists_countable_joyalTrivCof_subcomplex`,
HTT Proposition 2.2.5.7 / Cisinski Lemma 3.3.2).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

namespace SSet

section ClosedSystems

private lemma mem_iSup_subcomplex_iff {X : SSet.{u}} {ι : Sort*} (S : ι → X.Subcomplex)
    {d : SimplexCategoryᵒᵖ} {x : X.obj d} :
    x ∈ (⨆ i, S i).obj d ↔ ∃ i, x ∈ (S i).obj d := by
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]

private lemma isCountableSSet_biSup {X : SSet.{u}} {ι : Type*} {I : Set ι} (hI : I.Countable)
    (S : ι → X.Subcomplex) (hS : ∀ i ∈ I, IsCountableSSet (S i : SSet.{u})) :
    IsCountableSSet ((⨆ (i : ι) (_ : i ∈ I), S i : X.Subcomplex) : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set]
  intro d
  have hEq : (⨆ (i : ι) (_ : i ∈ I), S i).obj d = ⋃ i ∈ I, (S i).obj d := by
    ext x; simp [Subfunctor.iSup_obj]
  rw [hEq]
  exact hI.biUnion fun i hi ↦ (isCountableSSet_iff_countable_set _).1 (hS i hi) d

/-- A coherent family of subcomplexes `S k ≤ Y k` and cell subsets `I k` in `k0ChainObj f`
satisfying the exact `attachK₀Sub` recurrence at every stage `k`. -/
private structure ClosedK₀Tower {X Z : SSet.{u}} (f : X ⟶ Z) where
  S : ∀ k : ℕ, (k0ChainObj f k).1.Subcomplex
  I : ∀ k : ℕ, Set (AttachK₀Idx (k0ChainObj f k).2)
  hI_bdry : ∀ k, ∀ α ∈ I k, ∀ d a, α.top.app d a ∈ (S k).obj d
  hS_inl : ∀ k d x, Sum.inl x ∈ (S (k + 1)).obj d ↔ x ∈ (S k).obj d
  hS_inr : ∀ k d (α : AttachK₀Idx (k0ChainObj f k).2) (y : (K₀Gen.tgt.{u} α.g).obj d)
    (hy : y ∉ Set.range ((K₀Gen.hom.{u} α.g).app d)),
    Sum.inr ⟨α, y, hy⟩ ∈ (S (k + 1)).obj d ↔ α ∈ I k

namespace ClosedK₀Tower

/-- The subcomplex of `k0Colim f` formed by the union of a closed `K₀`-tower. -/
private noncomputable def subcomplex {X Z : SSet.{u}} {f : X ⟶ Z} (C : ClosedK₀Tower f) :
    (k0Colim f).Subcomplex :=
  ⨆ k : ℕ, (C.S k).image (k0ColimIncl f k)

private lemma preimage_k0ChainTrans {X Z : SSet.{u}} {f : X ⟶ Z} (C : ClosedK₀Tower f)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (d : SimplexCategoryᵒᵖ) (x : (k0ChainObj f k₁).1.obj d) :
    (k0ChainTrans f h).app d x ∈ (C.S k₂).obj d ↔ x ∈ (C.S k₁).obj d := by
  induction k₂ with
  | zero =>
    have h10 : k₁ = 0 := by omega
    subst h10; rw [k0ChainTrans_refl]; rfl
  | succ m ih =>
    by_cases hkm : k₁ = m + 1
    · subst hkm; rw [k0ChainTrans_refl]; rfl
    · have h' : k₁ ≤ m := by omega
      rw [k0ChainTrans_succ f h']
      change Sum.inl ((k0ChainTrans f h').app d x) ∈ (C.S (m + 1)).obj d ↔ _
      rw [C.hS_inl, ih h']

private lemma preimage_colimIncl {X Z : SSet.{u}} {f : X ⟶ Z} (C : ClosedK₀Tower f) (k : ℕ) :
    C.subcomplex.preimage (k0ColimIncl f k) = C.S k := by
  apply le_antisymm
  · intro d x hx
    simp only [Subcomplex.preimage_obj, Set.mem_preimage, subcomplex, Subfunctor.iSup_obj,
      Set.mem_iUnion, Subcomplex.image_obj, Set.mem_image] at hx
    obtain ⟨m, y, hy, heq⟩ := hx
    obtain ⟨r, hmr, hkr, hr⟩ := Quotient.exact heq
    have hyr : (k0ChainTrans f hmr).app d y ∈ (C.S r).obj d :=
      (C.preimage_k0ChainTrans hmr d y).2 hy
    rw [hr] at hyr
    exact (C.preimage_k0ChainTrans hkr d x).1 hyr
  · intro d x hx
    simp only [Subcomplex.preimage_obj, Set.mem_preimage, subcomplex, Subfunctor.iSup_obj,
      Set.mem_iUnion, Subcomplex.image_obj, Set.mem_image]
    exact ⟨k, x, hx, rfl⟩

/-- The inclusion `C.S 0 ↪ C.subcomplex` has the LLP against every `p ∈ k0MorphismProperty.rlp`. -/
private lemma incl0_mem_llp_rlp_k0 {X Z : SSet.{u}} {f : X ⟶ Z} (C : ClosedK₀Tower f) :
    k0MorphismProperty.rlp.llp
      (Subcomplex.lift ((C.S 0).ι ≫ k0ColimIncl f 0) (by
        rintro d _ ⟨⟨x₀, hx₀⟩, rfl⟩
        rw [← C.preimage_colimIncl 0] at hx₀; exact hx₀) :
        ((C.S 0) : SSet.{u}) ⟶ (C.subcomplex : SSet.{u})) := by
  intro U V p hp
  have hstep (k : ℕ) : HasLiftingProperty
      (Subcomplex.lift ((C.S k).ι ≫ k0ChainIncl f k) (by
        rintro d _ ⟨⟨x₀, hx₀⟩, rfl⟩; exact (C.hS_inl k d x₀).2 hx₀) :
        ((C.S k) : SSet.{u}) ⟶ ((C.S (k + 1)) : SSet.{u})) p := by
    have h1 := hasLiftingProperty_attachK₀Sub (C.S k) (C.I k) (C.hI_bdry k) p hp
    let subK := attachK₀Sub (C.S k) (C.I k) (C.hI_bdry k)
    let e : ((C.S (k + 1)) : SSet.{u}) ≅ (subK : SSet.{u}) :=
      { hom :=
          { app := fun d ↦ ↾fun s ↦ ⟨s.1, by
              rcases s with ⟨s, hs⟩
              cases s with
              | inl x => exact (C.hS_inl k d x).1 hs
              | inr q => rcases q with ⟨α, y, hy⟩; exact (C.hS_inr k d α y hy).1 hs⟩
            naturality := fun _ _ _ ↦ by ext s; rfl }
        inv :=
          { app := fun d ↦ ↾fun s ↦ ⟨s.1, by
              rcases s with ⟨s, hs⟩
              cases s with
              | inl x => exact (C.hS_inl k d x).2 hs
              | inr q => rcases q with ⟨α, y, hy⟩; exact (C.hS_inr k d α y hy).2 hs⟩
            naturality := fun _ _ _ ↦ by ext s; rfl }
        hom_inv_id := by apply NatTrans.ext; funext d; ext s; rfl
        inv_hom_id := by apply NatTrans.ext; funext d; ext s; rfl }
    let iSJ : ((C.S k) : SSet.{u}) ⟶ (subK : SSet.{u}) :=
      Subcomplex.lift ((C.S k).ι ≫ attachK₀Incl (k0ChainObj f k).2) (by
        rintro d _ ⟨⟨x₀, hx₀⟩, rfl⟩; exact hx₀)
    have hcomm : Subcomplex.lift ((C.S k).ι ≫ k0ChainIncl f k) (by
        rintro d _ ⟨⟨x₀, hx₀⟩, rfl⟩; exact (C.hS_inl k d x₀).2 hx₀) ≫ e.hom = iSJ := by
      apply NatTrans.ext; funext d; ext x; rfl
    refine ⟨fun {t b} sq ↦ ?_⟩
    have hsq' : CommSq t iSJ p (e.inv ≫ b) := ⟨by
      rw [sq.w, ← hcomm]; apply NatTrans.ext; funext d; ext x; rfl⟩
    have : HasLiftingProperty iSJ p := h1
    refine ⟨⟨{ l := e.hom ≫ hsq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← Category.assoc, hcomm, hsq'.fac_left]
    · rw [Category.assoc, hsq'.fac_right, ← Category.assoc, e.hom_inv_id, Category.id_comp]
  refine ⟨fun {t b} sq ↦ ?_⟩
  let inclSub (k : ℕ) : ((C.S k) : SSet.{u}) ⟶ (C.subcomplex : SSet.{u}) :=
    Subcomplex.lift ((C.S k).ι ≫ k0ColimIncl f k) (by
      rintro d _ ⟨⟨x₀, hx₀⟩, rfl⟩; rw [← C.preimage_colimIncl k] at hx₀; exact hx₀)
  let stepSub (k : ℕ) : ((C.S k) : SSet.{u}) ⟶ ((C.S (k + 1)) : SSet.{u}) :=
    Subcomplex.lift ((C.S k).ι ≫ k0ChainIncl f k) (by
      rintro d _ ⟨⟨x₀, hx₀⟩, rfl⟩; exact (C.hS_inl k d x₀).2 hx₀)
  have hstep_incl (k : ℕ) : stepSub k ≫ inclSub (k + 1) = inclSub k := by
    apply NatTrans.ext; funext d; ext x
    apply Subtype.ext
    have h1 := k0ChainTrans_comp_colimIncl f (Nat.le_succ k)
    rw [k0ChainTrans_succ f (le_refl k), k0ChainTrans_refl, Category.id_comp] at h1
    exact congrArg (fun φ : (k0ChainObj f k).1 ⟶ k0Colim f ↦ φ.app d x.1) h1
  let recLift : ∀ k : ℕ, { l : ((C.S k) : SSet.{u}) ⟶ U // l ≫ p = inclSub k ≫ b } :=
    Nat.rec ⟨t, sq.w⟩ fun k prev ↦
      let sqk : CommSq prev.1 (stepSub k) p (inclSub (k + 1) ≫ b) :=
        ⟨by rw [prev.2, ← Category.assoc, hstep_incl k]⟩
      let hl : sqk.HasLift := @HasLiftingProperty.sq_hasLift _ _ _ _ _ _ _ _ (hstep k) _ _ sqk
      ⟨@CommSq.lift _ _ _ _ _ _ _ _ _ _ sqk hl, @CommSq.fac_right _ _ _ _ _ _ _ _ _ _ sqk hl⟩
  have hrec_step (k : ℕ) : stepSub k ≫ (recLift (k + 1)).1 = (recLift k).1 := by
    dsimp only [recLift]
    exact @CommSq.fac_left _ _ _ _ _ _ _ _ _ _ _
      (@HasLiftingProperty.sq_hasLift _ _ _ _ _ _ _ _ (hstep k) _ _ _)
  have hrec_trans {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (d : SimplexCategoryᵒᵖ)
      (x : (C.S k₁).obj d) :
      (recLift k₂).1.app d ⟨(k0ChainTrans f h).app d x.1,
        (C.preimage_k0ChainTrans h d x.1).2 x.2⟩ = (recLift k₁).1.app d x := by
    induction k₂ with
    | zero =>
      have h10 : k₁ = 0 := by omega
      subst h10; congr 1; apply Subtype.ext
      change (k0ChainTrans f h).app d x.1 = x.1
      rw [k0ChainTrans_refl]; rfl
    | succ m ih =>
      by_cases hkm : k₁ = m + 1
      · subst hkm; congr 1; apply Subtype.ext
        change (k0ChainTrans f h).app d x.1 = x.1
        rw [k0ChainTrans_refl]; rfl
      · have h' : k₁ ≤ m := by omega
        have h1 : (recLift (m + 1)).1.app d ((stepSub m).app d
            ⟨(k0ChainTrans f h').app d x.1, (C.preimage_k0ChainTrans h' d x.1).2 x.2⟩) =
            (recLift m).1.app d
              ⟨(k0ChainTrans f h').app d x.1, (C.preimage_k0ChainTrans h' d x.1).2 x.2⟩ :=
          congrArg (fun φ : ((C.S m) : SSet.{u}) ⟶ U ↦ φ.app d
            ⟨(k0ChainTrans f h').app d x.1, (C.preimage_k0ChainTrans h' d x.1).2 x.2⟩)
            (hrec_step m)
        have h2 : (⟨(k0ChainTrans f h).app d x.1,
            (C.preimage_k0ChainTrans h d x.1).2 x.2⟩ : (C.S (m + 1)).obj d) =
            (stepSub m).app d ⟨(k0ChainTrans f h').app d x.1,
              (C.preimage_k0ChainTrans h' d x.1).2 x.2⟩ := by
          apply Subtype.ext
          change (k0ChainTrans f h).app d x.1 =
            (k0ChainIncl f m).app d ((k0ChainTrans f h').app d x.1)
          rw [k0ChainTrans_succ f h']; rfl
        rw [h2]
        exact h1.trans (ih h')
  have hex (d : SimplexCategoryᵒᵖ) (s : C.subcomplex.obj d) :
      ∃ (k : ℕ) (x : (C.S k).obj d), (inclSub k).app d x = s := by
    have hs := s.2
    simp only [subcomplex, Subfunctor.iSup_obj, Set.mem_iUnion, Subcomplex.image_obj,
      Set.mem_image] at hs
    obtain ⟨k, x, hx, heq⟩ := hs
    exact ⟨k, ⟨x, hx⟩, Subtype.ext heq⟩
  have hwell (d : SimplexCategoryᵒᵖ) {k₁ k₂ : ℕ} (x₁ : (C.S k₁).obj d) (x₂ : (C.S k₂).obj d)
      (heq : (inclSub k₁).app d x₁ = (inclSub k₂).app d x₂) :
      (recLift k₁).1.app d x₁ = (recLift k₂).1.app d x₂ := by
    have heq' : (k0ColimIncl f k₁).app d x₁.1 = (k0ColimIncl f k₂).app d x₂.1 :=
      congrArg Subtype.val heq
    obtain ⟨m, h₁, h₂, hm⟩ := Quotient.exact heq'
    rw [← hrec_trans h₁ d x₁, ← hrec_trans h₂ d x₂]
    congr 1; exact Subtype.ext hm
  classical
  let L : (C.subcomplex : SSet.{u}) ⟶ U :=
    { app := fun d ↦ ↾fun s ↦
        (recLift (Classical.choose (hex d s))).1.app d
          (Classical.choose (Classical.choose_spec (hex d s)))
      naturality := fun d₁ d₂ θ ↦ by
        ext s
        let k₁ := Classical.choose (hex d₁ s)
        let x₁ := Classical.choose (Classical.choose_spec (hex d₁ s))
        have hx₁ : (inclSub k₁).app d₁ x₁ = s :=
          Classical.choose_spec (Classical.choose_spec (hex d₁ s))
        let k₂ := Classical.choose (hex d₂ ((C.subcomplex : SSet.{u}).map θ s))
        let x₂ := Classical.choose
          (Classical.choose_spec (hex d₂ ((C.subcomplex : SSet.{u}).map θ s)))
        have hx₂ : (inclSub k₂).app d₂ x₂ = (C.subcomplex : SSet.{u}).map θ s :=
          Classical.choose_spec
            (Classical.choose_spec (hex d₂ ((C.subcomplex : SSet.{u}).map θ s)))
        change (recLift k₂).1.app d₂ x₂ = U.map θ ((recLift k₁).1.app d₁ x₁)
        rw [← NatTrans.naturality_apply (recLift k₁).1]
        apply hwell d₂ x₂ (((C.S k₁) : SSet.{u}).map θ x₁)
        rw [hx₂, NatTrans.naturality_apply (inclSub k₁), hx₁] }
  refine ⟨⟨{ l := L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext d; ext x
    let k := Classical.choose (hex d ((inclSub 0).app d x))
    let y := Classical.choose (Classical.choose_spec (hex d ((inclSub 0).app d x)))
    have hy : (inclSub k).app d y = (inclSub 0).app d x :=
      Classical.choose_spec (Classical.choose_spec (hex d ((inclSub 0).app d x)))
    exact hwell d y x hy
  · apply NatTrans.ext; funext d; ext s
    let k := Classical.choose (hex d s)
    let x := Classical.choose (Classical.choose_spec (hex d s))
    have hx : (inclSub k).app d x = s :=
      Classical.choose_spec (Classical.choose_spec (hex d s))
    have hp1 : p.app d ((recLift k).1.app d x) = b.app d ((inclSub k).app d x) :=
      congrArg (fun φ : ((C.S k) : SSet.{u}) ⟶ V ↦ φ.app d x) (recLift k).2
    rw [hx] at hp1
    exact hp1

/-- Countable union of closed `K₀`-towers is a closed `K₀`-tower. -/
private noncomputable def iSupNat {X Z : SSet.{u}} {f : X ⟶ Z} (C : ℕ → ClosedK₀Tower f) :
    ClosedK₀Tower f where
  S k := ⨆ r : ℕ, (C r).S k
  I k := ⋃ r : ℕ, (C r).I k
  hI_bdry k α hα d a := by
    rw [Set.mem_iUnion] at hα; obtain ⟨r, hr⟩ := hα
    rw [mem_iSup_subcomplex_iff]
    exact ⟨r, (C r).hI_bdry k α hr d a⟩
  hS_inl k d x :=
    (mem_iSup_subcomplex_iff (fun r ↦ (C r).S (k + 1))).trans
      ((exists_congr fun r ↦ (C r).hS_inl k d x).trans
        (mem_iSup_subcomplex_iff (fun r ↦ (C r).S k)).symm)
  hS_inr k d α y hy :=
    (mem_iSup_subcomplex_iff (fun r ↦ (C r).S (k + 1))).trans
      ((exists_congr fun r ↦ (C r).hS_inr k d α y hy).trans Set.mem_iUnion.symm)

private lemma iSupNat_subcomplex {X Z : SSet.{u}} {f : X ⟶ Z} (C : ℕ → ClosedK₀Tower f) :
    (iSupNat C).subcomplex = ⨆ r : ℕ, (C r).subcomplex := by
  apply le_antisymm <;> intro d y hy
  · simp only [subcomplex, iSupNat, Subfunctor.iSup_obj, Set.mem_iUnion,
      Subcomplex.image_obj, Set.mem_image] at hy ⊢
    obtain ⟨k, x, ⟨r, hxr⟩, rfl⟩ := hy
    exact ⟨r, k, x, hxr, rfl⟩
  · simp only [subcomplex, iSupNat, Subfunctor.iSup_obj, Set.mem_iUnion,
      Subcomplex.image_obj, Set.mem_image] at hy ⊢
    obtain ⟨r, k, x, hxr, rfl⟩ := hy
    exact ⟨k, x, ⟨r, hxr⟩, rfl⟩

/-- Countability predicate on a closed `K₀`-tower. -/
private def IsCountable {X Z : SSet.{u}} {f : X ⟶ Z} (C : ClosedK₀Tower f) : Prop :=
  (∀ k, IsCountableSSet ((C.S k) : SSet.{u})) ∧ ∀ k, (C.I k).Countable

private lemma isCountable_subcomplex {X Z : SSet.{u}} {f : X ⟶ Z} {C : ClosedK₀Tower f}
    (hC : C.IsCountable) : IsCountableSSet (C.subcomplex : SSet.{u}) :=
  isCountableSSet_iSup_nat _ fun k ↦ isCountableSSet_image _ _ (hC.1 k)

private lemma isCountable_iSupNat {X Z : SSet.{u}} {f : X ⟶ Z} (C : ℕ → ClosedK₀Tower f)
    (hC : ∀ r, (C r).IsCountable) : (iSupNat C).IsCountable :=
  ⟨fun k ↦ isCountableSSet_iSup_nat _ fun r ↦ (hC r).1 k,
   fun k ↦ Set.countable_iUnion fun r ↦ (hC r).2 k⟩

/-- Empty closed `K₀`-tower. -/
private noncomputable def bot {X Z : SSet.{u}} (f : X ⟶ Z) : ClosedK₀Tower f where
  S _ := ⊥
  I _ := ∅
  hI_bdry _ _ h := False.elim h
  hS_inl _ _ _ := Iff.rfl
  hS_inr _ _ _ _ _ := Iff.rfl

private lemma isCountable_bot {X Z : SSet.{u}} (f : X ⟶ Z) : (bot f).IsCountable :=
  ⟨fun _k ↦ isCountableSSet_bot _, fun _ ↦ Set.countable_empty⟩

/-- Closing any countable subcomplex `T ≤ k0Colim f` and countable closed `K₀`-tower `C₀`
produces a countable closed `K₀`-tower containing both `C₀` and `T`. -/
private theorem exists_closure {X Z : SSet.{u}} (f : X ⟶ Z)
    (C₀ : ClosedK₀Tower f) (hC₀ : C₀.IsCountable)
    (T : (k0Colim f).Subcomplex) (hT : IsCountableSSet (T : SSet.{u})) :
    ∃ C : ClosedK₀Tower f, C.IsCountable ∧
      (∀ k, C₀.S k ≤ C.S k) ∧ (∀ k, C₀.I k ⊆ C.I k) ∧ T ≤ C.subcomplex := by
  classical
  let seedSet (k : ℕ) (d : SimplexCategoryᵒᵖ) : Set ((k0ChainObj f k).1.obj d) :=
    (C₀.S k).obj d ∪
      Set.ofPred (fun x ↦ ∃ (y : T.obj d), (k0ColimIncl f k).app d x = y.1 ∧
        k = (Quotient.out y.1).1)
  have hseed_cnt (k : ℕ) (d : SimplexCategoryᵒᵖ) : (seedSet k d).Countable := by
    refine ((isCountableSSet_iff_countable_set (C₀.S k)).1 (hC₀.1 k) d).union ?_
    have hsub : Set.ofPred (fun x : (k0ChainObj f k).1.obj d ↦ ∃ (y : T.obj d),
        (k0ColimIncl f k).app d x = y.1 ∧ k = (Quotient.out y.1).1) ⊆
        (k0ColimIncl f k).app d ⁻¹' (T.obj d) := by
      rintro x ⟨y, hy, _⟩; rw [Set.mem_preimage, hy]; exact y.2
    exact ((isCountableSSet_iff_countable_set T).1 hT d).preimage
      (k0ColimIncl_app_injective f k d) |>.mono hsub
  let stepCell (k : ℕ) (S : (k0ChainObj f (k + 1)).1.Subcomplex) :
      Set (AttachK₀Idx (k0ChainObj f k).2) :=
    Set.ofPred fun α ↦ ∃ (d : SimplexCategoryᵒᵖ) (y : (K₀Gen.tgt.{u} α.g).obj d)
      (hy : y ∉ Set.range ((K₀Gen.hom.{u} α.g).app d)),
      Sum.inr ⟨α, y, hy⟩ ∈ S.obj d
  have hstepCell_cnt (k : ℕ) (S : (k0ChainObj f (k + 1)).1.Subcomplex)
      (hS : IsCountableSSet (S : SSet.{u})) : (stepCell k S).Countable := by
    have : Countable SimplexCategory := countable_simplexCategory
    have : Countable SimplexCategoryᵒᵖ := Opposite.unop_injective.countable
    let proj : (Σ d : SimplexCategoryᵒᵖ, S.obj d) → Option (AttachK₀Idx (k0ChainObj f k).2) :=
      fun ⟨_, s⟩ ↦ match s.1 with
        | Sum.inl _ => none
        | Sum.inr ⟨α, _, _⟩ => some α
    have : Countable (Σ d : SimplexCategoryᵒᵖ, S.obj d) :=
      @instCountableSigma _ _ _ fun d ↦ hS d
    have hsub : Set.image some (stepCell k S) ⊆ Set.range proj := by
      rintro _ ⟨α, ⟨d, y, hy, hmem⟩, rfl⟩
      exact ⟨⟨d, ⟨Sum.inr ⟨α, y, hy⟩, hmem⟩⟩, rfl⟩
    have h1 : (Set.image some (stepCell k S)).Countable :=
      (Set.countable_range proj).mono hsub
    exact (h1.preimage (Option.some_injective _)).mono (Set.subset_preimage_image some _)
  let recPair : ℕ → (∀ k : ℕ, (k0ChainObj f k).1.Subcomplex) ×
      (∀ k : ℕ, Set (AttachK₀Idx (k0ChainObj f k).2)) :=
    Nat.rec (fun k ↦ genSubcomplex (seedSet k), C₀.I) fun _ prev ↦
      let Inext (k : ℕ) : Set (AttachK₀Idx (k0ChainObj f k).2) :=
        prev.2 k ∪ stepCell k (prev.1 (k + 1))
      let Snext (k : ℕ) : (k0ChainObj f k).1.Subcomplex :=
        prev.1 k ⊔
        (prev.1 (k + 1)).preimage (attachK₀Incl (k0ChainObj f k).2) ⊔
        (⨆ (α : AttachK₀Idx (k0ChainObj f k).2) (_ : α ∈ Inext k), Subcomplex.range α.top) ⊔
        (match k with
        | 0 => (⊥ : (k0ChainObj f 0).1.Subcomplex)
        | m + 1 =>
          ((prev.1 m).image (attachK₀Incl (k0ChainObj f m).2) ⊔
          (⨆ (α : AttachK₀Idx (k0ChainObj f m).2) (_ : α ∈ Inext m),
            Subcomplex.range (attachK₀Cell α)) : (k0ChainObj f (m + 1)).1.Subcomplex))
      (Snext, Inext)
  have hrec_cnt : ∀ r, (∀ k, IsCountableSSet ((recPair r).1 k : SSet.{u})) ∧
      (∀ k, ((recPair r).2 k).Countable) := by
    intro r
    induction r with
    | zero =>
      exact ⟨fun k ↦ isCountableSSet_genSubcomplex (seedSet k) (hseed_cnt k), hC₀.2⟩
    | succ r ih =>
      have hInext (k : ℕ) : ((recPair (r + 1)).2 k).Countable :=
        (ih.2 k).union (hstepCell_cnt k _ (ih.1 (k + 1)))
      refine ⟨fun k ↦ ?_, hInext⟩
      have h1 : IsCountableSSet (((recPair r).1 k) : SSet.{u}) := ih.1 k
      have h2 : IsCountableSSet
          ((((recPair r).1 (k + 1)).preimage (attachK₀Incl (k0ChainObj f k).2)) : SSet.{u}) :=
        @isCountableSSet_preimage_of_mono _ _ ((recPair r).1 (k + 1))
          (attachK₀Incl (k0ChainObj f k).2) (mono_attachK₀Incl _) (ih.1 (k + 1))
      have h3 : IsCountableSSet
          ((⨆ (α : AttachK₀Idx (k0ChainObj f k).2) (_ : α ∈ (recPair (r + 1)).2 k),
            Subcomplex.range α.top : (k0ChainObj f k).1.Subcomplex) : SSet.{u}) :=
        isCountableSSet_biSup (hInext k) (fun α ↦ Subcomplex.range α.top) fun α _ ↦
          isCountableSSet_range α.top (K₀Gen.isCountableSSet_src α.g)
      cases k with
      | zero =>
        exact isCountableSSet_sup (isCountableSSet_sup (isCountableSSet_sup h1 h2) h3)
          (isCountableSSet_bot _)
      | succ m =>
        exact isCountableSSet_sup (isCountableSSet_sup (isCountableSSet_sup h1 h2) h3)
          (isCountableSSet_sup (isCountableSSet_image _ _ (ih.1 m))
            (isCountableSSet_biSup (hInext m) (fun α ↦ Subcomplex.range (attachK₀Cell α))
              fun α _ ↦ isCountableSSet_range (attachK₀Cell α) (K₀Gen.isCountableSSet_tgt α.g)))
  let C : ClosedK₀Tower f :=
    { S := fun k ↦ ⨆ r : ℕ, (recPair r).1 k
      I := fun k ↦ ⋃ r : ℕ, (recPair r).2 k
      hI_bdry := fun k α hα d a ↦ by
        rw [Set.mem_iUnion] at hα; obtain ⟨r, hr⟩ := hα
        refine (mem_iSup_subcomplex_iff (fun r ↦ (recPair r).1 k)).2 ⟨r + 1, ?_⟩
        have hmemI : α ∈ (recPair (r + 1)).2 k := Or.inl hr
        exact Or.inl (Or.inr (
          (mem_iSup_subcomplex_iff _).2 ⟨α, (mem_iSup_subcomplex_iff _).2 ⟨hmemI, a, rfl⟩⟩))
      hS_inl := fun k d x ↦ by
        refine (mem_iSup_subcomplex_iff (fun r ↦ (recPair r).1 (k + 1))).trans ?_
        refine Iff.trans ?_ (mem_iSup_subcomplex_iff (fun r ↦ (recPair r).1 k)).symm
        constructor
        · rintro ⟨r, hr⟩
          exact ⟨r + 1, Or.inl (Or.inl (Or.inr hr))⟩
        · rintro ⟨r, hr⟩
          exact ⟨r + 1, Or.inr (Or.inl ⟨x, hr, rfl⟩)⟩
      hS_inr := fun k d α y hy ↦ by
        refine (mem_iSup_subcomplex_iff (fun r ↦ (recPair r).1 (k + 1))).trans ?_
        refine Iff.trans ?_ Set.mem_iUnion.symm
        constructor
        · rintro ⟨r, hr⟩
          exact ⟨r + 1, Or.inr ⟨d, y, hy, hr⟩⟩
        · rintro ⟨r, hr⟩
          refine ⟨r + 1, Or.inr (Or.inr ?_)⟩
          exact (mem_iSup_subcomplex_iff _).2
            ⟨α, (mem_iSup_subcomplex_iff _).2 ⟨Or.inl hr, y, evalAttachCell_of_notMem α d hy⟩⟩ }
  refine ⟨C, ⟨fun k ↦ isCountableSSet_iSup_nat _ fun r ↦ (hrec_cnt r).1 k,
    fun k ↦ Set.countable_iUnion fun r ↦ (hrec_cnt r).2 k⟩, ?_, ?_, ?_⟩
  · intro k d x hx
    rw [mem_iSup_subcomplex_iff]
    exact ⟨0, le_genSubcomplex (seedSet k) (Or.inl hx)⟩
  · intro k α hα
    exact Set.mem_iUnion.2 ⟨0, hα⟩
  · intro d y hy
    let rep := Quotient.out y
    have hrep : (k0ColimIncl f rep.1).app d rep.2 = y := Quotient.out_eq y
    rw [subcomplex, mem_iSup_subcomplex_iff]
    refine ⟨rep.1, rep.2, ?_, hrep⟩
    rw [mem_iSup_subcomplex_iff]
    exact ⟨0, le_genSubcomplex (seedSet rep.1) (Or.inr ⟨⟨y, hy⟩, hrep, rfl⟩)⟩

end ClosedK₀Tower

end ClosedSystems

/-! ### 4. Countable Subcomplex Closure for Joyal Trivial Cofibrations -/

section CountableJoyalTrivCof

/-- Given a trivial Kan fibration `p : R ⟶ Q` and a choice of fillers `Φ` for boundary lifting
problems, the subcomplex of `R` generated by all `Φ`-fillers of squares landing in `(R₀, Q₀)` is
countable whenever `R₀` and `Q₀` are countable. -/
private lemma countable_trivFib_fillers {R Q : SSet.{u}} (p : R ⟶ Q)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (R₀ : R.Subcomplex) (Q₀ : Q.Subcomplex)
    (hR₀ : IsCountableSSet (R₀ : SSet.{u})) (hQ₀ : IsCountableSSet (Q₀ : SSet.{u})) :
    ∃ (F : R.Subcomplex), IsCountableSSet (F : SSet.{u}) ∧
      ∀ (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ (R₀ : SSet.{u}))
        (b : (Δ[n] : SSet.{u}) ⟶ (Q₀ : SSet.{u})),
        t ≫ R₀.ι ≫ p = ∂Δ[n].ι ≫ b ≫ Q₀.ι →
        ∃ l : (Δ[n] : SSet.{u}) ⟶ (F : SSet.{u}),
          ∂Δ[n].ι ≫ l ≫ F.ι = t ≫ R₀.ι ∧ l ≫ F.ι ≫ p = b ≫ Q₀.ι := by
  classical
  let Sq (n : ℕ) := { tb : ((∂Δ[n] : SSet.{u}) ⟶ (R₀ : SSet.{u})) ×
    ((Δ[n] : SSet.{u}) ⟶ (Q₀ : SSet.{u})) //
    tb.1 ≫ R₀.ι ≫ p = ∂Δ[n].ι ≫ tb.2 ≫ Q₀.ι }
  have hSq_cnt (n : ℕ) : Countable (Sq n) := by
    have : Countable ((∂Δ[n] : SSet.{u}) ⟶ (R₀ : SSet.{u})) := countable_hom_boundary hR₀ n
    have : Countable ((Δ[n] : SSet.{u}) ⟶ (Q₀ : SSet.{u})) := countable_hom_stdSimplex hQ₀ n
    exact inferInstance
  let filler (n : ℕ) (s : Sq n) : (Δ[n] : SSet.{u}) ⟶ R :=
    have : HasLiftingProperty ∂Δ[n].ι p := hp ∂Δ[n].ι inferInstance
    (CommSq.mk (by simpa [Category.assoc] using s.2) :
      CommSq (s.1.1 ≫ R₀.ι) ∂Δ[n].ι p (s.1.2 ≫ Q₀.ι)).lift
  let F : R.Subcomplex := ⨆ (n : ℕ), ⨆ (s : Sq n), Subcomplex.range (filler n s)
  have hF_cnt : IsCountableSSet (F : SSet.{u}) := by
    refine isCountableSSet_iSup_nat _ fun n ↦ ?_
    rw [isCountableSSet_iff_countable_set]
    intro d
    have hEq : (⨆ (s : Sq n), Subcomplex.range (filler n s)).obj d =
        ⋃ (s : Sq n), (Subcomplex.range (filler n s)).obj d := by
      ext x; simp [Subfunctor.iSup_obj]
    rw [hEq]
    have : Countable (Sq n) := hSq_cnt n
    exact Set.countable_iUnion fun s ↦
      (isCountableSSet_iff_countable_set _).1
        (isCountableSSet_range (filler n s) (isCountableSSet_stdSimplex n)) d
  refine ⟨F, hF_cnt, fun n t b hw ↦ ?_⟩
  let s : Sq n := ⟨(t, b), hw⟩
  let _ : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p :=
    (rlp_monomorphisms ▸ hp) _ ⟨n⟩
  have hle : Subcomplex.range (filler n s) ≤ F :=
    le_iSup_of_le n (le_iSup (fun s' : Sq n ↦ Subcomplex.range (filler n s')) s)
  refine ⟨Subcomplex.lift (filler n s) hle, ?_, ?_⟩
  · rw [Subcomplex.lift_ι]
    exact (CommSq.fac_left (CommSq.mk (by simpa [Category.assoc] using s.2) :
      CommSq (s.1.1 ≫ R₀.ι) ∂Δ[n].ι p (s.1.2 ≫ Q₀.ι)))
  · rw [← Category.assoc, Subcomplex.lift_ι]
    exact (CommSq.fac_right (CommSq.mk (by simpa [Category.assoc] using s.2) :
      CommSq (s.1.1 ≫ R₀.ι) ∂Δ[n].ι p (s.1.2 ≫ Q₀.ι)))

/-- A morphism `∂Δ[n] ⟶ ⨆ k, S k` into a monotone `ℕ`-union of subcomplexes factors through some
finite stage `S k`. -/
private lemma boundary_factors_iSup_nat {X : SSet.{u}} (S : ℕ → X.Subcomplex)
    (hmono : Monotone S) (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ ((⨆ k, S k : X.Subcomplex) : SSet.{u})) :
    ∃ (k : ℕ) (t' : (∂Δ[n] : SSet.{u}) ⟶ (S k : SSet.{u})),
      t' ≫ (S k).ι = t ≫ (⨆ r, S r).ι := by
  classical
  cases n with
  | zero =>
    have hinit : IsInitial (∂Δ[0] : SSet.{u}) :=
      Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero).symm
    exact ⟨0, hinit.to _, hinit.hom_ext _ _⟩
  | succ m =>
    have hmem (j : Fin (m + 2)) :
        ∃ k : ℕ, (t.app (op ⦋m⦌) (boundaryFace m j)).1 ∈ (S k).obj (op ⦋m⦌) := by
      have h := (t.app (op ⦋m⦌) (boundaryFace m j)).2
      rw [mem_iSup_subcomplex_iff] at h
      exact h
    let k : ℕ := Finset.univ.sup fun j : Fin (m + 2) ↦ Classical.choose (hmem j)
    have hle : Subcomplex.range (t ≫ (⨆ r, S r).ι) ≤ S k := by
      rintro d x ⟨s, rfl⟩
      obtain ⟨j, ψ, rfl⟩ := boundary_simplex_eq_map_face s
      have hk : Classical.choose (hmem j) ≤ k :=
        Finset.le_sup (f := fun j : Fin (m + 2) ↦ Classical.choose (hmem j)) (Finset.mem_univ j)
      have h1 : (t.app (op ⦋m⦌) (boundaryFace m j)).1 ∈ (S k).obj (op ⦋m⦌) :=
        hmono hk (op ⦋m⦌) (Classical.choose_spec (hmem j))
      change (t ≫ (⨆ r, S r).ι).app d ((∂Δ[m + 1] : SSet.{u}).map ψ (boundaryFace m j)) ∈
        (S k).obj d
      rw [NatTrans.naturality_apply (t ≫ (⨆ r, S r).ι)]
      exact (S k).map ψ h1
    exact ⟨k, Subcomplex.lift (t ≫ (⨆ r, S r).ι) hle, Subcomplex.lift_ι _ _⟩

/-- A morphism `Δ[n] ⟶ ⨆ k, S k` into a monotone `ℕ`-union of subcomplexes factors through some
finite stage `S k`. -/
private lemma stdSimplex_factors_iSup_nat {X : SSet.{u}} (S : ℕ → X.Subcomplex)
    (n : ℕ) (b : (Δ[n] : SSet.{u}) ⟶ ((⨆ k, S k : X.Subcomplex) : SSet.{u})) :
    ∃ (k : ℕ) (b' : (Δ[n] : SSet.{u}) ⟶ (S k : SSet.{u})),
      b' ≫ (S k).ι = b ≫ (⨆ r, S r).ι := by
  have hv := (yonedaEquiv b).2
  rw [mem_iSup_subcomplex_iff] at hv
  obtain ⟨k, hk⟩ := hv
  have hle : Subcomplex.range (b ≫ (⨆ r, S r).ι) ≤ S k := by
    rintro d x ⟨s, rfl⟩
    have h1 : (b ≫ (⨆ r, S r).ι).app d s =
        X.map (stdSimplex.objEquiv s).op (yonedaEquiv b).1 := by
      have h2 := NatTrans.naturality_apply (b ≫ (⨆ r, S r).ι) (stdSimplex.objEquiv s).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
      have h3 : (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv s).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = s := by
        apply stdSimplex.objEquiv.injective
        exact Category.comp_id (stdSimplex.objEquiv s)
      rw [h3] at h2; exact h2
    rw [h1]; exact (S k).map _ hk
  exact ⟨k, Subcomplex.lift (b ≫ (⨆ r, S r).ι) hle, Subcomplex.lift_ι _ _⟩

/-- The canonical stage-`0` inclusion `X ⟶ k0Colim f` is a Joyal weak equivalence. -/
private lemma k0ColimIncl_zero_mem_joyalWeakEquivalences {X Z : SSet.{u}} (f : X ⟶ Z) :
    joyalWeakEquivalences (k0ColimIncl f 0) := by
  have : Mono (k0ColimIncl f 0) := mono_k0ColimIncl f 0
  let Ctop : ClosedK₀Tower f :=
    { S := fun _ ↦ ⊤, I := fun _ ↦ Set.univ,
      hI_bdry := fun _ _ _ _ _ ↦ trivial,
      hS_inl := fun _ _ _ ↦ Iff.rfl,
      hS_inr := fun _ _ _ _ _ ↦ Iff.rfl }
  have hllp := Ctop.incl0_mem_llp_rlp_k0
  have hsubTop : Ctop.subcomplex = ⊤ := by
    apply le_antisymm le_top
    intro d y _
    obtain ⟨⟨k, x⟩, rfl⟩ := Quotient.exists_rep y
    exact (mem_iSup_subcomplex_iff (fun k ↦ (Ctop.S k).image (k0ColimIncl f k))).2
      ⟨k, x, trivial, rfl⟩
  let eSrc : ((Ctop.S 0) : SSet.{u}) ≅ X := Subcomplex.topIso X
  let eTgt : (Ctop.subcomplex : SSet.{u}) ≅ k0Colim f :=
    Subcomplex.eqToIso hsubTop ≪≫ Subcomplex.topIso (k0Colim f)
  have hArr : Arrow.mk (k0ColimIncl f 0) ≅
      Arrow.mk (Subcomplex.lift ((Ctop.S 0).ι ≫ k0ColimIncl f 0) (by
        rintro d _ ⟨⟨x₁, hx₁⟩, rfl⟩
        rw [← Ctop.preimage_colimIncl 0] at hx₁; exact hx₁) :
        ((Ctop.S 0) : SSet.{u}) ⟶ (Ctop.subcomplex : SSet.{u})) :=
    Arrow.isoMk eSrc.symm eTgt.symm (by
      apply NatTrans.ext; funext d; ext a; apply Subtype.ext; rfl)
  exact mono_llp_rlp_k0_le_joyalWeakEquivalences (k0ColimIncl f 0)
    ((k0MorphismProperty.rlp.llp.arrow_mk_iso_iff hArr).2 hllp)

/-- One alternating countable closure step for `(B', CQ, CR)` with all monotonicity,
compatibility, and trivial-fibration filler invariants packaged cleanly. -/
private lemma exists_joyalClosureStep {B : SSet.{u}} (A : B.Subcomplex)
    {tA : (A : SSet.{u}) ⟶ (Δ[0] : SSet.{u})}
    {r : B ⟶ k0Colim tA}
    (hp_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp (k0ColimProj r))
    (B' : B.Subcomplex) (CQ : ClosedK₀Tower tA) (CR : ClosedK₀Tower r)
    (hB' : IsCountableSSet (B' : SSet.{u})) (hCQ : CQ.IsCountable) (hCR : CR.IsCountable) :
    ∃ (B'' : B.Subcomplex) (CQ' : ClosedK₀Tower tA) (CR' : ClosedK₀Tower r),
      IsCountableSSet (B'' : SSet.{u}) ∧ CQ'.IsCountable ∧ CR'.IsCountable ∧
      B' ≤ B'' ∧ CQ.subcomplex ≤ CQ'.subcomplex ∧ CR.subcomplex ≤ CR'.subcomplex ∧
      (CQ.S 0).image A.ι ≤ B'' ∧ CR.S 0 ≤ B'' ∧
      B'.image (k0ColimIncl r 0) ≤ CR'.subcomplex ∧
      (B'.preimage A.ι).image (k0ColimIncl tA 0) ≤ CQ'.subcomplex ∧
      CR'.subcomplex.image (k0ColimProj r) ≤ CQ'.subcomplex ∧
      (∀ (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ (CR.subcomplex : SSet.{u}))
        (b : (Δ[n] : SSet.{u}) ⟶ (CQ.subcomplex : SSet.{u})),
        t ≫ CR.subcomplex.ι ≫ k0ColimProj r = ∂Δ[n].ι ≫ b ≫ CQ.subcomplex.ι →
        ∃ l : (Δ[n] : SSet.{u}) ⟶ (CR'.subcomplex : SSet.{u}),
          ∂Δ[n].ι ≫ l ≫ CR'.subcomplex.ι = t ≫ CR.subcomplex.ι ∧
          l ≫ CR'.subcomplex.ι ≫ k0ColimProj r = b ≫ CQ.subcomplex.ι) := by
  let B1 : B.Subcomplex := B' ⊔ (CQ.S 0).image A.ι ⊔ CR.S 0
  have hB1 : IsCountableSSet (B1 : SSet.{u}) :=
    isCountableSSet_sup (isCountableSSet_sup hB' (isCountableSSet_image _ _ (hCQ.1 0))) (hCR.1 0)
  obtain ⟨F_R, hFR_cnt, hFR_fill⟩ := countable_trivFib_fillers (k0ColimProj r) hp_rlp
    CR.subcomplex CQ.subcomplex
    (ClosedK₀Tower.isCountable_subcomplex hCR) (ClosedK₀Tower.isCountable_subcomplex hCQ)
  let R_plus : (k0Colim r).Subcomplex := CR.subcomplex ⊔ B1.image (k0ColimIncl r 0) ⊔ F_R
  have hR_plus : IsCountableSSet (R_plus : SSet.{u}) :=
    isCountableSSet_sup
      (isCountableSSet_sup (ClosedK₀Tower.isCountable_subcomplex hCR)
        (isCountableSSet_image _ _ hB1))
      hFR_cnt
  obtain ⟨CR', hCR'_cnt, _, _, hR_le⟩ := ClosedK₀Tower.exists_closure r CR hCR R_plus hR_plus
  let Q_plus : (k0Colim tA).Subcomplex :=
    CQ.subcomplex ⊔ CR'.subcomplex.image (k0ColimProj r) ⊔
      (B1.preimage A.ι).image (k0ColimIncl tA 0)
  have hQ_plus : IsCountableSSet (Q_plus : SSet.{u}) :=
    isCountableSSet_sup
      (isCountableSSet_sup (ClosedK₀Tower.isCountable_subcomplex hCQ)
        (isCountableSSet_image _ _ (ClosedK₀Tower.isCountable_subcomplex hCR'_cnt)))
      (isCountableSSet_image _ _ (isCountableSSet_preimage_of_mono _ _ hB1))
  obtain ⟨CQ', hCQ'_cnt, _, _, hQ_le⟩ := ClosedK₀Tower.exists_closure tA CQ hCQ Q_plus hQ_plus
  let B'' : B.Subcomplex := B1 ⊔ (CQ'.S 0).image A.ι ⊔ CR'.S 0
  have hB'' : IsCountableSSet (B'' : SSet.{u}) :=
    isCountableSSet_sup
      (isCountableSSet_sup hB1 (isCountableSSet_image _ _ (hCQ'_cnt.1 0)))
      (hCR'_cnt.1 0)
  have hB'_le_B1 : B' ≤ B1 := le_trans le_sup_left le_sup_left
  have hB'_pre : B'.preimage A.ι ≤ B1.preimage A.ι := fun d a ha ↦ hB'_le_B1 d ha
  refine ⟨B'', CQ', CR', hB'', hCQ'_cnt, hCR'_cnt,
    le_trans hB'_le_B1 (le_trans le_sup_left le_sup_left),
    le_trans (le_trans le_sup_left le_sup_left) hQ_le,
    le_trans (le_trans le_sup_left le_sup_left) hR_le,
    le_trans (le_trans le_sup_right le_sup_left) (le_trans le_sup_left le_sup_left),
    le_trans le_sup_right (le_trans le_sup_left le_sup_left),
    le_trans (le_trans (Subcomplex.image_monotone (k0ColimIncl r 0) hB'_le_B1)
      (le_trans le_sup_right le_sup_left)) hR_le,
    le_trans (le_trans (Subcomplex.image_monotone (k0ColimIncl tA 0) hB'_pre) le_sup_right) hQ_le,
    le_trans (le_trans le_sup_right le_sup_left) hQ_le, ?_⟩
  intro n t b hw
  obtain ⟨lF, hlF_left, hlF_right⟩ := hFR_fill n t b hw
  have hF_le : F_R ≤ CR'.subcomplex := le_trans le_sup_right hR_le
  refine ⟨lF ≫ Subcomplex.homOfLE hF_le, ?_, ?_⟩
  · rw [Category.assoc, Subcomplex.homOfLE_ι, hlF_left]
  · rw [Category.assoc, ← Category.assoc (Subcomplex.homOfLE hF_le),
      Subcomplex.homOfLE_ι, hlF_right]

/-- **Countable Subcomplex Closure for Joyal Trivial Cofibrations** (Lurie, *Higher Topos Theory*,
Proposition 2.2.5.7 / Cisinski, Lemma 3.3.2): given a subcomplex `A ≤ B` whose inclusion `A.ι` is a
Joyal weak equivalence and any simplex `x ∈ B.obj d₀`, there exists a countable subcomplex `B₀ ≤ B`
containing `x` such that the inclusion `A ⊓ B₀ ↪ B₀` is a Joyal weak equivalence. -/
theorem exists_countable_joyalTrivCof_subcomplex {B : SSet.{u}} (A : B.Subcomplex)
    (hA : joyalWeakEquivalences A.ι) {d₀ : SimplexCategoryᵒᵖ} (x₀ : B.obj d₀) :
    ∃ B₀ : B.Subcomplex, IsCountableSSet (B₀ : SSet.{u}) ∧ x₀ ∈ B₀.obj d₀ ∧
      joyalWeakEquivalences (Subcomplex.homOfLE (inf_le_right : A ⊓ B₀ ≤ B₀)) := by
  classical
  -- Step 1: Build `A ↪^u Q ⟶ Δ[0]` via `k0Colim` so `Q` is a quasicategory.
  let tA : (A : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  let Q : SSet.{u} := k0Colim tA
  let u : (A : SSet.{u}) ⟶ Q := k0ColimIncl tA 0
  have : Mono u := mono_k0ColimIncl tA 0
  let qQ : Q ⟶ (Δ[0] : SSet.{u}) := k0ColimProj tA
  have hqQ_cat : CategoricalFibration qQ :=
    (categoricalFibration_iff_rlp_k0 qQ).2 (k0ColimProj_mem_rlp_k0 tA)
  have : Quasicategory Q := quasicategory_of_innerFibration qQ
  have hu_weq : joyalWeakEquivalences u := k0ColimIncl_zero_mem_joyalWeakEquivalences tA
  -- Step 2: Extend `u : A ⟶ Q` along `A.ι : A ↪ B` to `r : B ⟶ Q`.
  have : HasLiftingProperty A.ι qQ :=
    hasLiftingProperty_of_mono_joyalWeakEquivalence_categoricalFibration A.ι hA qQ
  let sqr : CommSq u A.ι qQ (stdSimplex.isTerminalObj₀.from B) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let r : B ⟶ Q := sqr.lift
  have hr : A.ι ≫ r = u := sqr.fac_left
  -- Step 3: Factor `r : B ⟶ Q` via `k0Colim` as `B ↪^v R ⟶^p Q`; then `p` is a trivial Kan fib!
  let R : SSet.{u} := k0Colim r
  let v : B ⟶ R := k0ColimIncl r 0
  have : Mono v := mono_k0ColimIncl r 0
  let p : R ⟶ Q := k0ColimProj r
  have hvp : v ≫ p = r := k0ColimIncl_comp_proj r 0
  have hp_cat : CategoricalFibration p :=
    (categoricalFibration_iff_rlp_k0 p).2 (k0ColimProj_mem_rlp_k0 r)
  have hv_weq : joyalWeakEquivalences v := k0ColimIncl_zero_mem_joyalWeakEquivalences r
  have hp_weq : joyalWeakEquivalences p := by
    have hcomp : joyalWeakEquivalences ((A.ι ≫ v) ≫ p) := by
      rw [Category.assoc, hvp, hr]; exact hu_weq
    exact joyalWeakEquivalences.of_precomp (A.ι ≫ v) p
      (joyalWeakEquivalences.comp_mem _ _ hA hv_weq) hcomp
  have hp_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp p :=
    rlp_monomorphisms_of_categoricalFibration_of_joyalWeakEquivalence p hp_weq
  -- Step 4: Alternating `ℕ`-closure via `exists_joyalClosureStep`.
  let B_init : B.Subcomplex := Subcomplex.range (yonedaEquiv.symm x₀)
  have hB_init_cnt : IsCountableSSet (B_init : SSet.{u}) :=
    isCountableSSet_range _ (isCountableSSet_stdSimplex d₀.unop.len)
  have hx₀_init : x₀ ∈ B_init.obj d₀ :=
    ⟨stdSimplex.objEquiv.symm (𝟙 d₀.unop), Equiv.apply_symm_apply yonedaEquiv x₀⟩
  let State := Σ (B' : B.Subcomplex) (CQ : ClosedK₀Tower tA) (CR : ClosedK₀Tower r),
    PLift (IsCountableSSet (B' : SSet.{u}) ∧ CQ.IsCountable ∧ CR.IsCountable)
  let stepEx (st : State) := exists_joyalClosureStep A hp_rlp st.1 st.2.1 st.2.2.1
    st.2.2.2.down.1 st.2.2.2.down.2.1 st.2.2.2.down.2.2
  let chain : ℕ → State :=
    Nat.rec
      ⟨B_init, ClosedK₀Tower.bot tA, ClosedK₀Tower.bot r,
        ⟨⟨hB_init_cnt, ClosedK₀Tower.isCountable_bot tA, ClosedK₀Tower.isCountable_bot r⟩⟩⟩
      fun _ prev ↦
        let B'' := Classical.choose (stepEx prev)
        let CQ' := Classical.choose (Classical.choose_spec (stepEx prev))
        let CR' := Classical.choose (Classical.choose_spec (Classical.choose_spec (stepEx prev)))
        let hsp := Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (stepEx prev)))
        ⟨B'', CQ', CR', ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1⟩⟩⟩
  let Bseq (k : ℕ) : B.Subcomplex := (chain k).1
  let CQseq (k : ℕ) : ClosedK₀Tower tA := (chain k).2.1
  let CRseq (k : ℕ) : ClosedK₀Tower r := (chain k).2.2.1
  have hstep (k : ℕ) := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (stepEx (chain k))))
  have hB_mono : Monotone Bseq := monotone_nat_of_le_succ fun k ↦ (hstep k).2.2.2.1
  have hCQ_sub_mono : Monotone (fun k ↦ (CQseq k).subcomplex) :=
    monotone_nat_of_le_succ fun k ↦ (hstep k).2.2.2.2.1
  have hCR_sub_mono : Monotone (fun k ↦ (CRseq k).subcomplex) :=
    monotone_nat_of_le_succ fun k ↦ (hstep k).2.2.2.2.2.1
  let B_inf : B.Subcomplex := ⨆ k : ℕ, Bseq k
  let CQ_inf : ClosedK₀Tower tA := ClosedK₀Tower.iSupNat CQseq
  let CR_inf : ClosedK₀Tower r := ClosedK₀Tower.iSupNat CRseq
  let Q_inf : Q.Subcomplex := CQ_inf.subcomplex
  let R_inf : R.Subcomplex := CR_inf.subcomplex
  have hB_inf_cnt : IsCountableSSet (B_inf : SSet.{u}) :=
    isCountableSSet_iSup_nat Bseq fun k ↦ (chain k).2.2.2.down.1
  have hx₀_inf : x₀ ∈ B_inf.obj d₀ := by
    rw [mem_iSup_subcomplex_iff]; exact ⟨0, hx₀_init⟩
  -- Step 5: Verify exact subcomplex identities:
  --   `CQ_inf.S 0 = B_inf.preimage A.ι`, `CR_inf.S 0 = B_inf`, `R_inf.image p ≤ Q_inf`.
  have hCQ0 : CQ_inf.S 0 = B_inf.preimage A.ι := by
    apply le_antisymm
    · intro d a ha
      obtain ⟨k, hk⟩ := (mem_iSup_subcomplex_iff (fun k ↦ (CQseq k).S 0)).1 ha
      exact (mem_iSup_subcomplex_iff Bseq).2 ⟨k + 1, (hstep k).2.2.2.2.2.2.1 d ⟨a, hk, rfl⟩⟩
    · intro d a ha
      obtain ⟨k, hk⟩ := (mem_iSup_subcomplex_iff Bseq).1 ha
      have hu_mem : u.app d a ∈ (CQseq (k + 1)).subcomplex.obj d :=
        (hstep k).2.2.2.2.2.2.2.2.2.1 d ⟨a, hk, rfl⟩
      have ha_mem : a ∈ ((CQseq (k + 1)).S 0).obj d := by
        rw [← (CQseq (k + 1)).preimage_colimIncl 0]; exact hu_mem
      exact (mem_iSup_subcomplex_iff (fun k ↦ (CQseq k).S 0)).2 ⟨k + 1, ha_mem⟩
  have hCR0 : CR_inf.S 0 = B_inf := by
    apply le_antisymm
    · intro d b hb
      obtain ⟨k, hk⟩ := (mem_iSup_subcomplex_iff (fun k ↦ (CRseq k).S 0)).1 hb
      exact (mem_iSup_subcomplex_iff Bseq).2 ⟨k + 1, (hstep k).2.2.2.2.2.2.2.1 d hk⟩
    · intro d b hb
      obtain ⟨k, hk⟩ := (mem_iSup_subcomplex_iff Bseq).1 hb
      have hv_mem : v.app d b ∈ (CRseq (k + 1)).subcomplex.obj d :=
        (hstep k).2.2.2.2.2.2.2.2.1 d ⟨b, hk, rfl⟩
      have hb_mem : b ∈ ((CRseq (k + 1)).S 0).obj d := by
        rw [← (CRseq (k + 1)).preimage_colimIncl 0]; exact hv_mem
      exact (mem_iSup_subcomplex_iff (fun k ↦ (CRseq k).S 0)).2 ⟨k + 1, hb_mem⟩
  have hR_eq : R_inf = ⨆ k, (CRseq k).subcomplex := ClosedK₀Tower.iSupNat_subcomplex CRseq
  have hQ_eq : Q_inf = ⨆ k, (CQseq k).subcomplex := ClosedK₀Tower.iSupNat_subcomplex CQseq
  have hRp_le_Q : R_inf.image p ≤ Q_inf := by
    rintro d q ⟨y, hy, rfl⟩
    change y ∈ R_inf.obj d at hy
    rw [hR_eq, mem_iSup_subcomplex_iff] at hy
    rw [hQ_eq, mem_iSup_subcomplex_iff]
    obtain ⟨k, hk⟩ := hy
    cases k with
    | zero =>
      rw [ClosedK₀Tower.subcomplex, mem_iSup_subcomplex_iff] at hk
      obtain ⟨_, _, hbot, _⟩ := hk; exact False.elim hbot
    | succ m =>
      exact ⟨m + 1, (hstep m).2.2.2.2.2.2.2.2.2.2.1 d ⟨y, hk, rfl⟩⟩
  -- Step 6: Verify `p_inf : R_inf ⟶ Q_inf` lies in `(monomorphisms SSet).rlp`.
  let p_inf : (R_inf : SSet.{u}) ⟶ (Q_inf : SSet.{u}) :=
    Subcomplex.lift (R_inf.ι ≫ p) (by
      rintro d q ⟨y, rfl⟩; exact hRp_le_Q d ⟨y.1, y.2, rfl⟩)
  have hp_inf_ι : p_inf ≫ Q_inf.ι = R_inf.ι ≫ p := Subcomplex.lift_ι _ _
  have hp_inf_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp p_inf := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨k₁, t', ht'⟩ := boundary_factors_iSup_nat (fun k ↦ (CRseq k).subcomplex) hCR_sub_mono n
      (t ≫ (Subcomplex.eqToIso hR_eq).hom)
    obtain ⟨k₂, b', hb'⟩ := stdSimplex_factors_iSup_nat (fun k ↦ (CQseq k).subcomplex) n
      (b ≫ (Subcomplex.eqToIso hQ_eq).hom)
    let k := max k₁ k₂
    let t_k : (∂Δ[n] : SSet.{u}) ⟶ ((CRseq k).subcomplex : SSet.{u}) :=
      t' ≫ Subcomplex.homOfLE (hCR_sub_mono (le_max_left k₁ k₂))
    let b_k : (Δ[n] : SSet.{u}) ⟶ ((CQseq k).subcomplex : SSet.{u}) :=
      b' ≫ Subcomplex.homOfLE (hCQ_sub_mono (le_max_right k₁ k₂))
    have ht_k_eq : t_k ≫ (CRseq k).subcomplex.ι = t ≫ R_inf.ι := by
      dsimp only [t_k]; rw [Category.assoc, Subcomplex.homOfLE_ι, ht']; rfl
    have hb_k_eq : b_k ≫ (CQseq k).subcomplex.ι = b ≫ Q_inf.ι := by
      dsimp only [b_k]; rw [Category.assoc, Subcomplex.homOfLE_ι, hb']; rfl
    have hw_k : t_k ≫ (CRseq k).subcomplex.ι ≫ p = ∂Δ[n].ι ≫ b_k ≫ (CQseq k).subcomplex.ι := by
      rw [← Category.assoc, ht_k_eq, Category.assoc, hb_k_eq]
      have hsq' := congrArg (· ≫ Q_inf.ι) sq.w
      rw [Category.assoc, hp_inf_ι, Category.assoc] at hsq'
      exact hsq'
    obtain ⟨lStep, hl_left, hl_right⟩ := (hstep k).2.2.2.2.2.2.2.2.2.2.2 n t_k b_k hw_k
    have hCR_le : (CRseq (k + 1)).subcomplex ≤ R_inf := by
      rw [hR_eq]; exact le_iSup (fun m ↦ (CRseq m).subcomplex) (k + 1)
    let l : (Δ[n] : SSet.{u}) ⟶ (R_inf : SSet.{u}) := lStep ≫ Subcomplex.homOfLE hCR_le
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← cancel_mono R_inf.ι, Category.assoc, Category.assoc, Subcomplex.homOfLE_ι,
        hl_left, ht_k_eq]
    · rw [← cancel_mono Q_inf.ι, Category.assoc, hp_inf_ι]
      dsimp only [l]
      rw [Category.assoc, ← Category.assoc (Subcomplex.homOfLE hCR_le), Subcomplex.homOfLE_ι]
      exact hl_right.trans hb_k_eq
  -- Step 7: Conclude by 2-out-of-3 on `A ⊓ B_inf ↪ B_inf ↪ R_inf ⟶ Q_inf`.
  let u_inf : ((CQ_inf.S 0) : SSet.{u}) ⟶ (Q_inf : SSet.{u}) :=
    Subcomplex.lift ((CQ_inf.S 0).ι ≫ u) (by
      rintro d _ ⟨⟨x₁, hx₁⟩, rfl⟩
      rw [← CQ_inf.preimage_colimIncl 0] at hx₁; exact hx₁)
  let v_inf : ((CR_inf.S 0) : SSet.{u}) ⟶ (R_inf : SSet.{u}) :=
    Subcomplex.lift ((CR_inf.S 0).ι ≫ v) (by
      rintro d _ ⟨⟨x₁, hx₁⟩, rfl⟩
      rw [← CR_inf.preimage_colimIncl 0] at hx₁; exact hx₁)
  have hu_inf_mono : Mono u_inf := by
    have : Mono (u_inf ≫ Q_inf.ι) := by
      have h : u_inf ≫ Q_inf.ι = (CQ_inf.S 0).ι ≫ u := by
        apply NatTrans.ext; funext d; ext x; rfl
      rw [h]; exact @mono_comp SSet.{u} _ _ _ _ ((CQ_inf.S 0).ι)
        inferInstance u (mono_k0ColimIncl tA 0)
    exact mono_of_mono u_inf Q_inf.ι
  have hv_inf_mono : Mono v_inf := by
    have : Mono (v_inf ≫ R_inf.ι) := by
      have h : v_inf ≫ R_inf.ι = (CR_inf.S 0).ι ≫ v := by
        apply NatTrans.ext; funext d; ext x; rfl
      rw [h]; exact @mono_comp SSet.{u} _ _ _ _ ((CR_inf.S 0).ι)
        inferInstance v (mono_k0ColimIncl r 0)
    exact mono_of_mono v_inf R_inf.ι
  have hu_inf_weq : joyalWeakEquivalences u_inf :=
    mono_llp_rlp_k0_le_joyalWeakEquivalences u_inf CQ_inf.incl0_mem_llp_rlp_k0
  have hv_inf_weq : joyalWeakEquivalences v_inf :=
    mono_llp_rlp_k0_le_joyalWeakEquivalences v_inf CR_inf.incl0_mem_llp_rlp_k0
  have hp_inf_weq : joyalWeakEquivalences p_inf :=
    rlp_monomorphisms_le_joyalWeakEquivalences p_inf hp_inf_rlp
  let eA : ((A ⊓ B_inf : B.Subcomplex) : SSet.{u}) ≅ ((CQ_inf.S 0) : SSet.{u}) :=
    { hom := Subcomplex.lift (Subcomplex.lift (Subcomplex.homOfLE inf_le_left ≫ A.ι)
        (by rintro d _ ⟨x, rfl⟩; exact x.2.1))
        (by
          rintro d _ ⟨x, rfl⟩
          rw [hCQ0]; exact x.2.2)
      inv := Subcomplex.lift ((CQ_inf.S 0).ι ≫ A.ι) (by
        rintro d _ ⟨a, rfl⟩
        refine ⟨a.1.2, ?_⟩
        have h : a.1 ∈ (B_inf.preimage A.ι).obj d := by rw [← hCQ0]; exact a.2
        exact h)
      hom_inv_id := by apply NatTrans.ext; funext d; ext x; rfl
      inv_hom_id := by apply NatTrans.ext; funext d; ext a; rfl }
  let eB : (B_inf : SSet.{u}) ≅ ((CR_inf.S 0) : SSet.{u}) := Subcomplex.eqToIso hCR0.symm
  have htri : Subcomplex.homOfLE (inf_le_right : A ⊓ B_inf ≤ B_inf) ≫
      (eB.hom ≫ v_inf ≫ p_inf) = eA.hom ≫ u_inf := by
    rw [← cancel_mono Q_inf.ι]
    apply NatTrans.ext; funext d; ext x
    have h1 : p.app d (v.app d x.1) = r.app d x.1 :=
      congrArg (fun φ : B ⟶ Q ↦ φ.app d x.1) hvp
    have h2 : r.app d x.1 = u.app d ⟨x.1, x.2.1⟩ :=
      congrArg (fun φ : (A : SSet.{u}) ⟶ Q ↦ φ.app d ⟨x.1, x.2.1⟩) hr
    change p.app d (v.app d x.1) = u.app d ⟨x.1, x.2.1⟩
    exact h1.trans h2
  have hcomp_weq : joyalWeakEquivalences
      (Subcomplex.homOfLE (inf_le_right : A ⊓ B_inf ≤ B_inf) ≫ (eB.hom ≫ v_inf ≫ p_inf)) := by
    rw [htri]
    let _ : IsIso eA.hom := Iso.isIso_hom eA
    exact joyalWeakEquivalences.comp_mem _ _
      (MorphismProperty.of_isIso joyalWeakEquivalences eA.hom) hu_inf_weq
  have hright_weq : joyalWeakEquivalences (eB.hom ≫ v_inf ≫ p_inf) := by
    let _ : IsIso eB.hom := Iso.isIso_hom eB
    exact joyalWeakEquivalences.comp_mem _ _
      (MorphismProperty.of_isIso joyalWeakEquivalences eB.hom)
      (joyalWeakEquivalences.comp_mem _ _ hv_inf_weq hp_inf_weq)
  exact ⟨B_inf, hB_inf_cnt, hx₀_inf,
    joyalWeakEquivalences.of_postcomp _ _ hright_weq hcomp_weq⟩

end CountableJoyalTrivCof

end SSet
