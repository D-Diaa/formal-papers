module

public import PaperLib.CategoryTheory.Monad.KleisliComonad
public import PaperLib.CategoryTheory.MorphismProperty.FactorizationSystem
public import PaperLib.ModelTheory.BackAndForth.RelationalCategory
public import PaperLib.ModelTheory.BackAndForth.GameComonad
public import PaperLib.ModelTheory.BackAndForth.CountingLogic

import Mathlib.Data.List.OfFn

/-!
# Ehrenfeucht–Fraïssé Comonad Paths and Open Pathwise-Embedding Bisimulation

Path subcategory of `(efComonad L k).Coalgebra`, equivalence with categorical abstract paths
(`CategoryTheory.MorphismProperty.IsAbstractPath`), and comonadic bisimulation characterization of
`k`-round Ehrenfeucht–Fraïssé games and bounded quantifier-rank equivalence `FO_k`.
All results are proved under standard Lean axioms.
-/

open CategoryTheory

universe u v w

namespace FirstOrder.Language

private lemma list_take_succ_ne_nil {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) ≠ [] := fun h ↦ by
  have hlen := congrArg List.length h; simp only [List.length_take, List.length_nil] at hlen; omega
private lemma list_take_succ_length_le {α : Type*} {l : List α} {i k : ℕ} (hlen : l.length ≤ k) :
    (l.take (i + 1)).length ≤ k := by rw [List.length_take]; omega
private lemma list_take_succ_getLast {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).getLast (list_take_succ_ne_nil hi) = l[i] := by
  rw [List.getLast_eq_getElem]
  simp [show (l.take (i + 1)).length = i + 1 by rw [List.length_take]; omega]
private lemma list_eq_of_prefix_of_length_eq {α : Type*} {l₁ l₂ : List α}
    (h : l₁ <+: l₂) (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  obtain ⟨r, rfl⟩ := h; rw [List.length_append] at hlen
  simp [List.eq_nil_of_length_eq_zero (by omega : r.length = 0)]
private lemma list_prefix_or_prefix_of_prefixes {α : Type*} {l₁ l₂ l : List α}
    (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  have h1 : l₁ = l.take l₁.length := by obtain ⟨r, rfl⟩ := h₁; simp
  have h2 : l₂ = l.take l₂.length := by obtain ⟨r, rfl⟩ := h₂; simp
  rcases le_total l₁.length l₂.length with hle | hle
  · exact Or.inl (by rw [h1, h2, show l.take l₁.length = (l.take l₂.length).take l₁.length by
      rw [List.take_take, Nat.min_eq_left hle] ]; exact List.take_prefix _ _)
  · exact Or.inr (by rw [h1, h2, show l.take l₂.length = (l.take l₁.length).take l₂.length by
      rw [List.take_take, Nat.min_eq_left hle] ]; exact List.take_prefix _ _)
private lemma list_take_eq_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {m : ℕ} (hm : m ≤ l₁.length) : l₂.take m = l₁.take m := by
  obtain ⟨r, rfl⟩ := h; rw [List.take_append_of_le_length hm]
private lemma list_getElem_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁[i] = l₂[i]'(lt_of_lt_of_le hi h.length_le) := by
  obtain ⟨r, rfl⟩ := h; exact (List.getElem_append_left hi).symm
private lemma hom_const {L : Language.{u, v}} {A B : Struc.{w} L} (f : A ⟶ B) (c : L.Constants) :
    f (Structure.funMap (L := L) c Fin.elim0) = Structure.funMap (L := L) c Fin.elim0 := by
  have h := (Struc.toHom f).map_fun c Fin.elim0
  rwa [show (f ∘ Fin.elim0 : Fin 0 → B) = Fin.elim0 from funext fun i ↦ i.elim0] at h

/-! ### 1. EF Coalgebra Embeddings and Paths -/

@[expose] public section

/-- The morphism property of coalgebra embeddings in `(efComonad L k).Coalgebra`: coalgebra
homomorphisms whose underlying morphism in `Struc L` is strong injective. -/
def efCoalgebraEmbedding (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ) :
    MorphismProperty ((efComonad.{u, v, w} L k).Coalgebra) :=
  (strongInjectiveHom.{u, v, max u w} L).inverseImage (efComonad.{u, v, w} L k).forget

/-- Explicit formula for `efCoalgebraEmbedding`. -/
theorem efCoalgebraEmbedding_def (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ) :
    efCoalgebraEmbedding.{u, v, w} L k =
      (strongInjectiveHom.{u, v, max u w} L).inverseImage (efComonad.{u, v, w} L k).forget := rfl

/-- Characterization of `efCoalgebraEmbedding` as strong injectivity of the underlying
`L`-homomorphism. -/
@[simp] theorem efCoalgebraEmbedding_iff {L : Language.{u, v}} [L.IsRelationalWithConstants]
    {k : ℕ} {α β : (efComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) :
    efCoalgebraEmbedding L k f ↔ IsStrongInjective (Struc.toHom f.f) := Iff.rfl

end

namespace EFCoalgebra

section Paths

variable {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}

@[expose] public section

/-- An `(efComonad L k)`-coalgebra `α` is a path when the prefix order `EFCoalgebra.Le α` is
total on non-constant elements and there are finitely many non-constant elements. -/
def IsPath (α : (efComonad.{u, v, w} L k).Coalgebra) : Prop :=
  (∀ x y : α.A, IsNonConst α x → IsNonConst α y → Le α x y ∨ Le α y x) ∧
    Finite {x : α.A // IsNonConst α x}

/-- Explicit formula for `EFCoalgebra.IsPath`. -/
theorem isPath_def (α : (efComonad.{u, v, w} L k).Coalgebra) :
    IsPath α =
      ((∀ x y : α.A, IsNonConst α x → IsNonConst α y → Le α x y ∨ Le α y x) ∧
        Finite {x : α.A // IsNonConst α x}) := rfl

/-- Characterization of `EFCoalgebra.IsPath`. -/
theorem isPath_iff (α : (efComonad.{u, v, w} L k).Coalgebra) :
    IsPath α ↔
      (∀ x y : α.A, IsNonConst α x → IsNonConst α y → Le α x y ∨ Le α y x) ∧
        Finite {x : α.A // IsNonConst α x} := Iff.rfl

/-- Totality of `EFCoalgebra.Le α` on non-constant elements automatically implies finiteness of
non-constant elements (since play words have length at most `k`), hence `EFCoalgebra.IsPath α`. -/
theorem isPath_iff_total (α : (efComonad.{u, v, w} L k).Coalgebra) :
    IsPath α ↔ ∀ x y : α.A, IsNonConst α x → IsNonConst α y → Le α x y ∨ Le α y x := by
  refine ⟨fun h ↦ h.1, fun htot ↦ ⟨htot, ?_⟩⟩; classical
  let lenMap : {x : α.A // IsNonConst α x} → Fin (k + 1) := fun x ↦
    ⟨((isNonConst_iff α x.1).mp x.2).choose.1.length,
      Nat.lt_succ_of_le ((isNonConst_iff α x.1).mp x.2).choose.2.2⟩
  refine Finite.of_injective lenMap fun x y hxy ↦ Subtype.ext ?_
  have hlen := congrArg Fin.val hxy
  set wx := ((isNonConst_iff α x.1).mp x.2).choose
  set wy := ((isNonConst_iff α y.1).mp y.2).choose
  have hwx : α.a x.1 = Sum.inl wx := ((isNonConst_iff α x.1).mp x.2).choose_spec
  have hwy : α.a y.1 = Sum.inl wy := ((isNonConst_iff α y.1).mp y.2).choose_spec
  rcases htot x.1 y.1 x.2 y.2 with ⟨_, _, hx', hy', hpre⟩ | ⟨_, _, hy', hx', hpre⟩
  · cases Sum.inl.inj (hx'.symm.trans hwx); cases Sum.inl.inj (hy'.symm.trans hwy)
    exact a_injective α (by rw [hwx, hwy, Subtype.ext (list_eq_of_prefix_of_length_eq hpre hlen)])
  · cases Sum.inl.inj (hy'.symm.trans hwy); cases Sum.inl.inj (hx'.symm.trans hwx)
    exact a_injective α
      (by rw [hwx, hwy, Subtype.ext (list_eq_of_prefix_of_length_eq hpre hlen.symm).symm])

end

private lemma exists_path_enum_aux (α : (efComonad.{u, v, w} L k).Coalgebra)
    (htot : ∀ x y : α.A, IsNonConst α x → IsNonConst α y → Le α x y ∨ Le α y x) :
    ∀ n : ℕ, (∀ x : α.A, ∀ w : EFWord k α.A.carrier, α.a x = Sum.inl w → w.1.length ≤ n) →
      ∃ (ps : List α.A) (hpsk : ps.length ≤ k), ps.length ≤ n ∧
        (∀ x : α.A, IsNonConst α x ↔ x ∈ ps) ∧
        (∀ (j : ℕ) (hj : j < ps.length),
          α.a ps[j] = Sum.inl ⟨ps.take (j + 1), list_take_succ_ne_nil hj,
            list_take_succ_length_le hpsk⟩)
  | 0, hbound => ⟨[], Nat.zero_le k, le_rfl, fun x ↦ by
      simp only [List.not_mem_nil, iff_false]; intro hx
      obtain ⟨w, hw⟩ := (isNonConst_iff α x).mp hx
      have := List.length_pos_of_ne_nil w.2.1; have := hbound x w hw; omega,
      fun _ hj ↦ by simp at hj⟩
  | n + 1, hbound => by
    classical
    by_cases hex : ∃ (x : α.A) (w : EFWord k α.A.carrier), α.a x = Sum.inl w ∧ w.1.length = n + 1
    · rcases hex with ⟨xmax, wmax, hxmax, hlen⟩
      refine ⟨wmax.1, wmax.2.2, hlen.le, fun y ↦ ?_, fun j hj ↦ a_getElem α hxmax hj⟩
      rw [mem_iff_le α hxmax]; refine ⟨fun hy ↦ ?_, isNonConst_left_of_le⟩
      obtain ⟨wy, hwy⟩ := (isNonConst_iff α y).mp hy
      have hymax : IsNonConst α xmax := (isNonConst_iff α xmax).mpr ⟨wmax, hxmax⟩
      rcases htot y xmax hy hymax with hle | ⟨_, _, hx', hy', hpre⟩
      · exact hle
      · cases Sum.inl.inj (hx'.symm.trans hxmax); cases Sum.inl.inj (hy'.symm.trans hwy)
        have := hbound y wy hwy; have := hpre.length_le
        have hxy : xmax = y := a_injective α
          (by rw [hxmax, hwy, Subtype.ext (list_eq_of_prefix_of_length_eq hpre (by omega))])
        exact hxy ▸ le_refl hymax
    · push Not at hex
      obtain ⟨ps, hpsk, hpsn, hmem, hord⟩ := exists_path_enum_aux α htot n fun x w hw ↦ by
        have := hbound x w hw; have := hex x w hw; omega
      exact ⟨ps, hpsk, Nat.le_succ_of_le hpsn, hmem, hord⟩

private lemma exists_path_enum (α : (efComonad.{u, v, w} L k).Coalgebra) (hα : IsPath α) :
    ∃ (ps : List α.A) (hpsk : ps.length ≤ k), (∀ x : α.A, IsNonConst α x ↔ x ∈ ps) ∧
      (∀ (j : ℕ) (hj : j < ps.length), α.a ps[j] =
        Sum.inl ⟨ps.take (j + 1), list_take_succ_ne_nil hj, list_take_succ_length_le hpsk⟩) := by
  obtain ⟨ps, hpsk, _, hmem, hord⟩ := exists_path_enum_aux α hα.1 k (fun _ w _ ↦ w.2.2)
  exact ⟨ps, hpsk, hmem, hord⟩

section SubCoalgebra
variable (α : (efComonad.{u, v, w} L k).Coalgebra) (S : Set α.A)
  (hconst : ∀ c : L.Constants, Structure.funMap (L := L) c Fin.elim0 ∈ S)
  (hdown : ∀ x y : α.A, Le α x y → y ∈ S → x ∈ S)
private def subStruc : Struc.{max u w} L where
  carrier := {x : α.A // x ∈ S}
  str :=
    { funMap := fun {n} F _ ↦ match n, F with
        | 0, c => ⟨Structure.funMap (L := L) c Fin.elim0, hconst c⟩
        | n + 1, F => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
      RelMap := fun R s ↦ Structure.RelMap R (Subtype.val ∘ s) }
private def subIncl : subStruc α S hconst ⟶ α.A := Struc.ofHom
  { toFun := Subtype.val
    map_fun' := fun {n} F x ↦ match n, F with
      | 0, c => by
        change Structure.funMap (L := L) c Fin.elim0 =
          Structure.funMap (L := L) c (Subtype.val ∘ x)
        congr 1; exact funext fun i ↦ i.elim0
      | n + 1, F => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
    map_rel' := fun _ _ h ↦ h }
private lemma strongInjectiveHom_subIncl :
    strongInjectiveHom L (subIncl α S hconst) := ⟨Subtype.val_injective, fun _ _ _ h ↦ h⟩
private def subCoalgebraMapFun (x : {x : α.A // x ∈ S}) : EFCarr L k {x : α.A // x ∈ S} :=
  match hx : α.a x.1 with
  | Sum.inr c => Sum.inr c
  | Sum.inl w =>
    let l : List {x : α.A // x ∈ S} := List.ofFn fun i : Fin w.1.length ↦
      ⟨w.1[i.1], hdown w.1[i.1] x.1 ((mem_iff_le α hx).mp (List.getElem_mem i.2)) x.2⟩
    have hl : l.length = w.1.length := List.length_ofFn
    Sum.inl ⟨l, fun hnil ↦ w.2.1 (List.eq_nil_of_length_eq_zero (hl ▸ congrArg List.length hnil)),
      hl ▸ w.2.2⟩
private lemma map_subIncl_subCoalgebraMapFun (x : {x : α.A // x ∈ S}) :
    (efComonad L k).map (subIncl α S hconst) (subCoalgebraMapFun α S hdown x) = α.a x.1 := by
  unfold subCoalgebraMapFun; split
  next c hx => rcases c with ⟨c⟩; exact (efComonad_map_inr L k (subIncl α S hconst) c).trans hx.symm
  next w hx =>
    refine Eq.trans ?_ hx.symm
    refine Eq.trans (efComonad_map_inl L k (subIncl α S hconst) _) ?_
    apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
    · change (List.map Subtype.val (List.ofFn fun i : Fin w.1.length ↦
        (⟨w.1[i.1], hdown w.1[i.1] x.1 ((mem_iff_le α hx).mp (List.getElem_mem i.2)) x.2⟩ :
          {y : α.A // y ∈ S}))).length = w.1.length
      rw [List.length_map, List.length_ofFn]
    · intro i _ hi₂
      change (List.map Subtype.val (List.ofFn fun j : Fin w.1.length ↦
        (⟨w.1[j.1], hdown w.1[j.1] x.1 ((mem_iff_le α hx).mp (List.getElem_mem j.2)) x.2⟩ :
          {y : α.A // y ∈ S})))[i]'(by rw [List.length_map, List.length_ofFn]; exact hi₂) = w.1[i]
      rw [List.getElem_map, List.getElem_ofFn]
private def subCoalgebra : (efComonad.{u, v, w} L k).Coalgebra :=
  let incl := subIncl α S hconst
  let hincl : strongInjectiveHom L incl := strongInjectiveHom_subIncl α S hconst
  let hmapIncl := efComonad_preserves_strongInjective L k hincl
  let aHom : subStruc α S hconst ⟶ (efComonad L k).obj (subStruc α S hconst) := Struc.ofHom
    { toFun := subCoalgebraMapFun α S hdown
      map_fun' := fun {n} F _ ↦ match n, F with
        | 0, c => by
          apply hmapIncl.1
          let x₀ : {x : α.A // x ∈ S} := ⟨Structure.funMap (L := L) c Fin.elim0, hconst c⟩
          change (efComonad L k).map incl (subCoalgebraMapFun α S hdown x₀) =
            (efComonad L k).map incl (Sum.inr ⟨c⟩)
          rw [map_subIncl_subCoalgebraMapFun, a_const, efComonad_map_inr]
        | n + 1, F => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
      map_rel' := fun R s hs ↦ hmapIncl.2 R (subCoalgebraMapFun α S hdown ∘ s) <| by
        have hcomp : (efComonad L k).map incl ∘ subCoalgebraMapFun α S hdown ∘ s =
            α.a ∘ incl ∘ s := funext fun i ↦ map_subIncl_subCoalgebraMapFun α S hconst hdown (s i)
        rw [hcomp]; exact (Struc.toHom α.a).map_rel R (incl ∘ s) hs }
  have hcomm : aHom ≫ (efComonad L k).map incl = incl ≫ α.a :=
    Struc.hom_ext fun x ↦ map_subIncl_subCoalgebraMapFun α S hconst hdown x
  have : Mono incl := mono_of_strongInjectiveHom hincl
  have : Mono ((efComonad L k).map ((efComonad L k).map incl)) :=
    mono_of_strongInjectiveHom (efComonad_preserves_strongInjective L k hmapIncl)
  { A := subStruc α S hconst, a := aHom
    counit := (cancel_mono incl).mp <| by
      have hnat : (efComonad L k).map incl ≫ (efComonad L k).ε.app α.A =
          (efComonad L k).ε.app (subStruc α S hconst) ≫ incl := (efComonad L k).ε.naturality incl
      rw [Category.assoc, ← hnat, ← Category.assoc, hcomm,
        Category.assoc, α.counit, Category.comp_id, Category.id_comp]
    coassoc := (cancel_mono ((efComonad L k).map ((efComonad L k).map incl))).mp <| by
      have hnat : (efComonad L k).map incl ≫ (efComonad L k).δ.app α.A =
          (efComonad L k).δ.app (subStruc α S hconst) ≫
            (efComonad L k).map ((efComonad L k).map incl) := (efComonad L k).δ.naturality incl
      rw [Category.assoc, ← hnat, ← Category.assoc, hcomm,
        Category.assoc, α.coassoc, ← Category.assoc, ← hcomm, Category.assoc,
        ← (efComonad L k).map_comp, ← hcomm, (efComonad L k).map_comp, Category.assoc] }
private def subCoalgebraIncl : subCoalgebra α S hconst hdown ⟶ α where
  f := subIncl α S hconst
  h := Struc.hom_ext fun x ↦ map_subIncl_subCoalgebraMapFun α S hconst hdown x
private lemma efCoalgebraEmbedding_subCoalgebraIncl :
    efCoalgebraEmbedding L k (subCoalgebraIncl α S hconst hdown) :=
  strongInjectiveHom_subIncl α S hconst
private lemma range_subCoalgebraIncl : Set.range (subCoalgebraIncl α S hconst hdown).f = S := by
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
end SubCoalgebra
private lemma hom_le_iff_of_embedding {α β : (efComonad.{u, v, w} L k).Coalgebra}
    {m : α ⟶ β} (hm : efCoalgebraEmbedding L k m) (x y : α.A) :
    Le β (m.f x) (m.f y) ↔ Le α x y := by
  refine ⟨fun h ↦ ?_, hom_le_of_le m⟩
  obtain ⟨wx, hwx⟩ :=
    (isNonConst_iff α x).mp ((hom_isNonConst_iff m x).mp (isNonConst_left_of_le h))
  obtain ⟨wy, hwy⟩ :=
    (isNonConst_iff α y).mp ((hom_isNonConst_iff m y).mp (isNonConst_right_of_le h))
  rcases h with ⟨_, _, hmx, hmy, r, hr⟩
  cases Sum.inl.inj (hmx.symm.trans (hom_a_inl m hwx))
  cases Sum.inl.inj (hmy.symm.trans (hom_a_inl m hwy))
  dsimp only at hr
  have htake : (wy.1.take wx.1.length).map m.f = wx.1.map m.f := by
    rw [List.map_take, ← hr, List.take_left' (by simp)]
  exact ⟨wx, wy, hwx, hwy,
    (List.map_injective_iff.mpr hm.1 htake) ▸ List.take_prefix wx.1.length wy.1⟩
private lemma range_mem_const {α β : (efComonad.{u, v, w} L k).Coalgebra} (m : β ⟶ α)
    (c : L.Constants) : Structure.funMap (L := L) c Fin.elim0 ∈ Set.range m.f :=
  ⟨Structure.funMap (L := L) c Fin.elim0, hom_const m.f c⟩
private lemma range_downward_closed {α β : (efComonad.{u, v, w} L k).Coalgebra} (m : β ⟶ α)
    {x y : α.A} (hxy : Le α x y) (hy : y ∈ Set.range m.f) : x ∈ Set.range m.f := by
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨wb, hwb⟩ :=
    (isNonConst_iff β b).mp ((hom_isNonConst_iff m b).mp (isNonConst_right_of_le hxy))
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp ((mem_iff_le α (hom_a_inl m hwb)).mpr hxy)
  exact ⟨b', rfl⟩

private lemma mSubobjectLE_iff_range_subset {α : (efComonad.{u, v, w} L k).Coalgebra}
    (a b : Σ P : (efComonad.{u, v, w} L k).Coalgebra, {m : P ⟶ α // efCoalgebraEmbedding L k m}) :
    MorphismProperty.MSubobjectLE (efCoalgebraEmbedding L k) a b ↔
      Set.range a.2.1.f ⊆ Set.range b.2.1.f := by
  constructor
  · rintro ⟨h, hh⟩ _ ⟨x, rfl⟩
    exact ⟨h.f x, ConcreteCategory.congr_hom (congrArg Comonad.Coalgebra.Hom.f hh) x⟩
  · intro hsub; classical
    let fa := a.2.1; let fb := b.2.1
    let hFun : a.1.A → b.1.A := fun x ↦ (hsub ⟨x, rfl⟩).choose
    have hspec : ∀ x : a.1.A, fb.f (hFun x) = fa.f x := fun x ↦ (hsub ⟨x, rfl⟩).choose_spec
    have hmb : strongInjectiveHom L fb.f := b.2.2
    let hHom : a.1.A ⟶ b.1.A := Struc.ofHom
      { toFun := hFun
        map_fun' := fun F s ↦ hmb.1 <| by
          change fb.f (hFun (Structure.funMap F s)) = fb.f (Structure.funMap F (hFun ∘ s))
          rw [hspec, (Struc.toHom fa.f).map_fun, (Struc.toHom fb.f).map_fun]
          congr 1; exact funext fun i ↦ (hspec (s i)).symm
        map_rel' := fun R s hs ↦ hmb.2 R (hFun ∘ s) <| by
          rw [show fb.f ∘ hFun ∘ s = fa.f ∘ s from funext fun i ↦ hspec (s i)]
          exact (Struc.toHom fa.f).map_rel R s hs }
    have hfac : hHom ≫ fb.f = fa.f := Struc.hom_ext hspec
    have : Mono ((efComonad L k).map fb.f) :=
      mono_of_strongInjectiveHom (efComonad_preserves_strongInjective L k hmb)
    have hcoh : a.1.a ≫ (efComonad L k).map hHom = hHom ≫ b.1.a :=
      (cancel_mono ((efComonad L k).map fb.f)).mp <| by
        rw [Category.assoc, ← (efComonad L k).map_comp, hfac, fa.h, ← hfac, Category.assoc,
          ← fb.h, Category.assoc]
    exact ⟨{ f := hHom, h := hcoh }, Comonad.Coalgebra.Hom.ext' _ _ _ _ hfac⟩

/-- An `(efComonad L k)`-coalgebra is a path (`EFCoalgebra.IsPath`) if and only if it is an
abstract path (`MorphismProperty.IsAbstractPath`) relative to `efCoalgebraEmbedding L k`. -/
theorem isPath_iff_isAbstractPath (α : (efComonad.{u, v, w} L k).Coalgebra) :
    IsPath α ↔ MorphismProperty.IsAbstractPath (efCoalgebraEmbedding.{u, v, w} L k) α := by
  constructor
  · intro hα
    have hcomp : ∀ a b : Σ P : (efComonad.{u, v, w} L k).Coalgebra,
          {m : P ⟶ α // efCoalgebraEmbedding L k m},
        MorphismProperty.MSubobjectLE (efCoalgebraEmbedding L k) a b ∨
          MorphismProperty.MSubobjectLE (efCoalgebraEmbedding L k) b a := fun a b ↦ by
      rw [mSubobjectLE_iff_range_subset, mSubobjectLE_iff_range_subset]
      by_cases hsub : Set.range a.2.1.f ⊆ Set.range b.2.1.f
      · exact Or.inl hsub
      · right; obtain ⟨x, hxa, hxb⟩ := Set.not_subset.mp hsub
        have hxnc : IsNonConst α x := by
          by_contra hx; obtain ⟨c, rfl⟩ := (not_isNonConst_iff_exists_const α x).mp hx
          exact hxb (range_mem_const b.2.1 c)
        intro y hyb
        by_cases hync : IsNonConst α y
        · rcases hα.1 y x hync hxnc with hyx | hxy
          · exact range_downward_closed a.2.1 hyx hxa
          · exact False.elim (hxb (range_downward_closed b.2.1 hxy hyb))
        · obtain ⟨c, rfl⟩ := (not_isNonConst_iff_exists_const α y).mp hync
          exact range_mem_const a.2.1 c
    refine ⟨hcomp, ?_⟩; classical
    obtain ⟨ps, _, hmem, _⟩ := exists_path_enum α hα
    let charMap : (Σ P : (efComonad.{u, v, w} L k).Coalgebra,
        {m : P ⟶ α // efCoalgebraEmbedding L k m}) → (Fin ps.length → Bool) :=
      fun a i ↦ decide (ps[i.1] ∈ Set.range a.2.1.f)
    have hresp : ∀ a b, (MorphismProperty.MSubobjectSetoid (efCoalgebraEmbedding L k) α).r a b →
        charMap a = charMap b := fun a b hab ↦ funext fun i ↦ by
      have hreq := Set.Subset.antisymm ((mSubobjectLE_iff_range_subset a b).mp hab.1)
        ((mSubobjectLE_iff_range_subset b a).mp hab.2)
      simp only [charMap, hreq]
    refine Finite.of_injective (Quotient.lift charMap hresp) fun qa qb hq ↦ ?_
    refine Quotient.inductionOn₂ qa qb (fun a b hab ↦ Quotient.sound ?_) hq
    have hsub : ∀ (a₁ a₂ : Σ P : (efComonad.{u, v, w} L k).Coalgebra,
        {m : P ⟶ α // efCoalgebraEmbedding L k m}),
        charMap a₁ = charMap a₂ → Set.range a₁.2.1.f ⊆ Set.range a₂.2.1.f :=
          fun a₁ a₂ h12 z hz1 ↦ by
      by_cases hznc : IsNonConst α z
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem z).mp hznc)
        exact of_decide_eq_true ((congrFun h12 ⟨j, hj⟩).symm.trans (decide_eq_true hz1))
      · obtain ⟨c, rfl⟩ := (not_isNonConst_iff_exists_const α z).mp hznc
        exact range_mem_const a₂.2.1 c
    exact ⟨(mSubobjectLE_iff_range_subset a b).mpr (hsub a b hab),
      (mSubobjectLE_iff_range_subset b a).mpr (hsub b a hab.symm)⟩
  · intro habs; rw [isPath_iff_total]; intro x y hx hy
    let mkDown (t : α.A) : Σ P : (efComonad.{u, v, w} L k).Coalgebra,
        {m : P ⟶ α // efCoalgebraEmbedding L k m} :=
      let S : Set α.A := {z | ¬ IsNonConst α z ∨ Le α z t}
      have hc : ∀ c : L.Constants, Structure.funMap (L := L) c Fin.elim0 ∈ S :=
        fun c ↦ Or.inl ((not_isNonConst_iff_exists_const α _).mpr ⟨c, rfl⟩)
      have hd : ∀ z₁ z₂ : α.A, Le α z₁ z₂ → z₂ ∈ S → z₁ ∈ S := fun _ _ h12 h2 ↦
        h2.elim (fun hvn ↦ False.elim (hvn (isNonConst_right_of_le h12)))
          (fun hvt ↦ Or.inr (le_trans h12 hvt))
      ⟨subCoalgebra α S hc hd, ⟨subCoalgebraIncl α S hc hd,
        efCoalgebraEmbedding_subCoalgebraIncl α S hc hd⟩⟩
    rcases habs.1 (mkDown x) (mkDown y) with hle | hle
    · have hsub := (mSubobjectLE_iff_range_subset (mkDown x) (mkDown y)).mp hle
      rw [range_subCoalgebraIncl, range_subCoalgebraIncl] at hsub
      exact (hsub (Or.inr (le_refl hx))).elim (fun h ↦ False.elim (h hx)) Or.inl
    · have hsub := (mSubobjectLE_iff_range_subset (mkDown y) (mkDown x)).mp hle
      rw [range_subCoalgebraIncl, range_subCoalgebraIncl] at hsub
      exact (hsub (Or.inr (le_refl hy))).elim (fun h ↦ False.elim (h hy)) Or.inr

end Paths

/-! ### 2. Open Pathwise-Embedding Bisimulation (`EFCoalgebra.Bisim`) -/

/-- Two `L`-structures `A` and `B` are `E_k`-bisimilar (`EFCoalgebra.Bisim L k A B`) when their
cofree `(efComonad L k)`-coalgebras are connected by a span of open pathwise embeddings. -/
def Bisim (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A B : Struc.{max u w} L) : Prop :=
  Comonad.OpenPathwiseEmbeddingSpan (efComonad.{u, v, w} L k)
    (efCoalgebraEmbedding.{u, v, w} L k) IsPath A B

/-- Explicit formula for `EFCoalgebra.Bisim`. -/
theorem bisim_def (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A B : Struc.{max u w} L) :
    Bisim L k A B = Comonad.OpenPathwiseEmbeddingSpan (efComonad.{u, v, w} L k)
      (efCoalgebraEmbedding.{u, v, w} L k) IsPath A B := rfl

/-- Characterization of `EFCoalgebra.Bisim` via `Comonad.OpenPathwiseEmbeddingSpan`. -/
@[simp] theorem bisim_iff (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A B : Struc.{max u w} L) :
    Bisim L k A B ↔ Comonad.OpenPathwiseEmbeddingSpan (efComonad.{u, v, w} L k)
      (efCoalgebraEmbedding.{u, v, w} L k) IsPath A B := Iff.rfl

/-- `EFCoalgebra.Bisim` is reflexive. -/
theorem Bisim.refl (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) : Bisim L k A A :=
  Comonad.OpenPathwiseEmbeddingSpan.refl _ _ _ A

/-- `EFCoalgebra.Bisim` is symmetric. -/
theorem Bisim.symm {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}
    {A B : Struc.{max u w} L} (h : Bisim L k A B) : Bisim L k B A :=
  Comonad.OpenPathwiseEmbeddingSpan.symm h

/-- `EFCoalgebra.Bisim` agrees with the abstract-path open pathwise-embedding span. -/
theorem bisim_iff_isAbstractPath (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A B : Struc.{max u w} L) :
    Bisim L k A B ↔ Comonad.OpenPathwiseEmbeddingSpan (efComonad.{u, v, w} L k)
      (efCoalgebraEmbedding.{u, v, w} L k)
      (MorphismProperty.IsAbstractPath (efCoalgebraEmbedding.{u, v, w} L k)) A B := by
  have heq : IsPath (L := L) (k := k) =
      MorphismProperty.IsAbstractPath (efCoalgebraEmbedding.{u, v, w} L k) :=
    funext fun α ↦ propext (isPath_iff_isAbstractPath α)
  rw [bisim_iff, heq]

end EFCoalgebra

section BisimForwardHelpers
variable {L : Language.{u, v}} [L.IsRelationalWithConstants]

private def cofreeCounit {k : ℕ} (X : Struc.{max u w} L)
    (x : ((efComonad.{u, v, w} L k).cofree.obj X).A) : X := efCounit L k X x
private def cofreeCounitBase {k : ℕ} (A : Struc.{max u w} L)
    (x : ((efComonad.{u, v, w} L.withEqRel k).cofree.obj A.withEqRel).A) : A :=
  efCounit L.withEqRel k A.withEqRel x

private lemma cofree_hom_inl {k : ℕ} {P : (efComonad.{u, v, w} L k).Coalgebra}
    {X : Struc.{max u w} L} (h : P ⟶ (efComonad.{u, v, w} L k).cofree.obj X)
    {z : P.A} {u : EFWord k P.A.carrier} (hz : P.a z = Sum.inl u) :
    h.f z = Sum.inl ⟨u.1.map (fun y ↦ cofreeCounit X (h.f y)),
      mt List.map_eq_nil_iff.mp u.2.1, by simpa only [List.length_map] using u.2.2⟩ := by
  have hnc := (EFCoalgebra.hom_isNonConst_iff h z).mpr ((EFCoalgebra.isNonConst_iff P z).mpr ⟨u,
    hz⟩)
  cases hfz : h.f z with
  | inr _ => rw [EFCoalgebra.isNonConst_iff, hfz] at hnc; rcases hnc with ⟨_, hw⟩; cases hw
  | inl v =>
    have hha := EFCoalgebra.hom_a_inl h hz; rw [hfz] at hha
    have hlist : efCoextList (fun y : EFCarr L k X.carrier ↦ (𝟙 (efObj L k X)) y) v =
        u.1.map h.f := congrArg Subtype.val (Sum.inl.inj hha)
    have hlen : v.1.length = u.1.length :=
      (efCoextList_length _ v).symm.trans ((congrArg List.length hlist).trans (List.length_map _))
    apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
    · simp [hlen]
    · intro i hi₁ _
      have hi₁' : i < (efCoextList (fun y : EFCarr L k X.carrier ↦ (𝟙 (efObj L k X)) y) v).length :=
        by rw [efCoextList_length]; exact hi₁
      have hcou := congrArg (fun y ↦ efCounit L k X y) (List.getElem_of_eq hlist hi₁')
      simp only [efCoextList_getElem] at hcou
      change (v.1.take (i + 1)).getLast (list_take_succ_ne_nil hi₁) =
        cofreeCounit X ((u.1.map h.f)[i]'(by rw [List.length_map]; omega)) at hcou
      rw [list_take_succ_getLast hi₁, List.getElem_map] at hcou
      simpa only [List.getElem_map] using hcou

private lemma fin_snoc_eq_of_lt_eq {α : Type*} {m : ℕ} (a : Fin m → α) (x : α)
    (h : Fin (m + 1) → α)
    (hlt : ∀ (j : ℕ) (hj : j < m), h ⟨j, Nat.lt_succ_of_lt hj⟩ = a ⟨j, hj⟩)
    (hlast : h ⟨m, Nat.lt_succ_self m⟩ = x) :
    h = Fin.snoc (α := fun _ ↦ α) a x := by
  funext ⟨j, hj⟩
  by_cases hjm : j < m
  · have hsn : Fin.snoc (α := fun _ ↦ α) a x ⟨j, hj⟩ = a ⟨j, hjm⟩ := by simp [Fin.snoc, hjm]
    exact (hlt j hjm).trans hsn.symm
  · have hjeq : j = m := by omega
    subst j
    have hsn : Fin.snoc (α := fun _ ↦ α) a x ⟨m, hj⟩ = x := by simp [Fin.snoc]
    exact hlast.trans hsn.symm

private lemma path_relMap_cofree_iff {k : ℕ} {P : (efComonad.{u, v, w} L k).Coalgebra}
    (hP : EFCoalgebra.IsPath P) {X : Struc.{max u w} L}
    (h : P ⟶ (efComonad.{u, v, w} L k).cofree.obj X) (hh : efCoalgebraEmbedding L k h)
    {n : ℕ} (R : L.Relations n) (s : Fin n → P.A) :
    Structure.RelMap R s ↔ Structure.RelMap R (fun i ↦ cofreeCounit X (h.f (s i))) := by
  rw [((isStrongRelHom_iff (Struc.toHom h.f)).mp hh.2 R s).symm]
  refine ⟨fun hr ↦ hr.2, fun hr ↦ ⟨fun i j w₁ w₂ hi hj ↦ ?_, hr⟩⟩
  change h.f (s i) = Sum.inl w₁ at hi; change h.f (s j) = Sum.inl w₂ at hj
  have hsi := (EFCoalgebra.hom_isNonConst_iff h (s i)).mp
    ((EFCoalgebra.isNonConst_iff _ (h.f (s i))).mpr ⟨_, by rw [hi]; rfl⟩)
  have hsj := (EFCoalgebra.hom_isNonConst_iff h (s j)).mp
    ((EFCoalgebra.isNonConst_iff _ (h.f (s j))).mpr ⟨_, by rw [hj]; rfl⟩)
  rcases hP.1 (s i) (s j) hsi hsj with hle | hle
  · have h' := EFCoalgebra.hom_le_of_le h hle; rw [hi, hj,
    EFCoalgebra.cofree_le_iff] at h'; exact Or.inl h'
  · have h' := EFCoalgebra.hom_le_of_le h hle; rw [hi, hj,
    EFCoalgebra.cofree_le_iff] at h'; exact Or.inr h'

private lemma atomicEquiv_of_path_span {k m : ℕ} {A B : Struc.{max u w} L}
    {P : (efComonad.{u, v, w} L.withEqRel k).Coalgebra} (hP : EFCoalgebra.IsPath P)
    (hf : P ⟶ (efComonad.{u, v, w} L.withEqRel k).cofree.obj A.withEqRel)
    (hhf : efCoalgebraEmbedding L.withEqRel k hf)
    (hg : P ⟶ (efComonad.{u, v, w} L.withEqRel k).cofree.obj B.withEqRel)
    (hhg : efCoalgebraEmbedding L.withEqRel k hg)
    (ps : List P.A) (hlen : ps.length = m) :
    L.AtomicEquiv
      (fun j : Fin m ↦ cofreeCounitBase A (hf.f (ps[j.1]'(by omega))))
      (fun j : Fin m ↦ cofreeCounitBase B (hg.f (ps[j.1]'(by omega)))) := by
  let a : Fin m → A := fun j ↦ cofreeCounitBase A (hf.f (ps[j.1]'(by omega)))
  let b : Fin m → B := fun j ↦ cofreeCounitBase B (hg.f (ps[j.1]'(by omega)))
  let evalP : Fin m ⊕ L.Constants → P.A
    | Sum.inl j => ps[j.1]'(by omega)
    | Sum.inr c => Structure.funMap (L := L.withEqRel) c Fin.elim0
  have hev : ∀ (C : Struc.{max u w} L) (h : P ⟶ (efComonad L.withEqRel k).cofree.obj C.withEqRel)
      (z : Fin m ⊕ L.Constants), cofreeCounitBase C (h.f (evalP z)) =
        evalVarOrConst (L :=
          L) (fun j : Fin m ↦ cofreeCounitBase C (h.f (ps[j.1]'(by omega)))) z := by
    rintro C h (j | c)
    · rfl
    · change efCounit L.withEqRel k C.withEqRel (h.f (Structure.funMap (L :=
      L.withEqRel) c Fin.elim0)) =
        Structure.funMap (L := L) (M := C) c Fin.elim0
      rw [hom_const h.f c]; rfl
  refine ⟨fun {l} R_sym t ↦ ?_, fun u v ↦ ?_⟩
  · have hf_i := path_relMap_cofree_iff hP hf hhf ((withEqRel.ofRel L).onRelation R_sym) (evalP ∘ t)
    have hg_i := path_relMap_cofree_iff hP hg hhg ((withEqRel.ofRel L).onRelation R_sym) (evalP ∘ t)
    rw [show (fun i ↦ cofreeCounit A.withEqRel (hf.f ((evalP ∘ t) i))) = evalVarOrConst a ∘ t from
      funext fun i ↦ hev A hf (t i), A.withEqRel_relMap_ofRel] at hf_i
    rw [show (fun i ↦ cofreeCounit B.withEqRel (hg.f ((evalP ∘ t) i))) = evalVarOrConst b ∘ t from
      funext fun i ↦ hev B hg (t i), B.withEqRel_relMap_ofRel] at hg_i
    exact hf_i.symm.trans hg_i
  · let t : Fin 2 → Fin m ⊕ L.Constants := fun i ↦ if i = 0 then u else v
    have hf_i := path_relMap_cofree_iff hP hf hhf (withEqRel.eqRel L) (evalP ∘ t)
    have hg_i := path_relMap_cofree_iff hP hg hhg (withEqRel.eqRel L) (evalP ∘ t)
    rw [show (fun i ↦ cofreeCounit A.withEqRel (hf.f ((evalP ∘ t) i))) = evalVarOrConst a ∘ t from
      funext fun i ↦ hev A hf (t i), A.withEqRel_relMap_eqRel] at hf_i
    rw [show (fun i ↦ cofreeCounit B.withEqRel (hg.f ((evalP ∘ t) i))) = evalVarOrConst b ∘ t from
      funext fun i ↦ hev B hg (t i), B.withEqRel_relMap_eqRel] at hg_i
    exact hf_i.symm.trans hg_i

private lemma open_path_step {k : ℕ} {X Y : Struc.{max u w} L}
    {R : (efComonad.{u, v, w} L k).Coalgebra}
    {f : R ⟶ (efComonad.{u, v, w} L k).cofree.obj X}
    {g : R ⟶ (efComonad.{u, v, w} L k).cofree.obj Y}
    (hfe : MorphismProperty.IsPathwiseEmbedding (efCoalgebraEmbedding L k) EFCoalgebra.IsPath f)
    (hfo : MorphismProperty.IsOpenMorphism (efCoalgebraEmbedding L k) EFCoalgebra.IsPath f)
    {P : (efComonad.{u, v, w} L k).Coalgebra} (hP : EFCoalgebra.IsPath P)
    (e : P ⟶ R) (he : efCoalgebraEmbedding L k e)
    {m : ℕ} (hm : m < k) (ps : List P.A) (hlen : ps.length = m)
    (hmem : ∀ z : P.A, EFCoalgebra.IsNonConst P z ↔ z ∈ ps)
    (hord : ∀ (j : ℕ) (hj : j < ps.length),
      P.a ps[j] = Sum.inl ⟨ps.take (j + 1), list_take_succ_ne_nil hj,
        list_take_succ_length_le (by omega)⟩)
    (x : X) :
    ∃ (Q : (efComonad.{u, v, w} L k).Coalgebra) (_ : EFCoalgebra.IsPath Q)
      (d : Q ⟶ R) (_ : efCoalgebraEmbedding L k d)
      (qs : List Q.A) (hqlen : qs.length = m + 1) (y : Y),
      (∀ z : Q.A, EFCoalgebra.IsNonConst Q z ↔ z ∈ qs) ∧
      (∀ (j : ℕ) (hj : j < qs.length),
        Q.a qs[j] = Sum.inl ⟨qs.take (j + 1), list_take_succ_ne_nil hj,
          list_take_succ_length_le (by omega)⟩) ∧
      (fun j : Fin (m + 1) ↦ cofreeCounit X ((d ≫ f).f (qs[j.1]'(by omega)))) =
        Fin.snoc (fun j : Fin m ↦ cofreeCounit X ((e ≫ f).f (ps[j.1]'(by omega)))) x ∧
      (fun j : Fin (m + 1) ↦ cofreeCounit Y ((d ≫ g).f (qs[j.1]'(by omega)))) =
        Fin.snoc (fun j : Fin m ↦ cofreeCounit Y ((e ≫ g).f (ps[j.1]'(by omega)))) y := by
  let a : Fin m → X := fun j ↦ cofreeCounit X ((e ≫ f).f (ps[j.1]'(by omega)))
  let b : Fin m → Y := fun j ↦ cofreeCounit Y ((e ≫ g).f (ps[j.1]'(by omega)))
  let w : List X := List.ofFn a ++ [x]
  have hwlen : w.length = m + 1 := by simp [w]
  let wEF : EFWord k X.carrier := ⟨w, by simp [w], by omega⟩
  let FX := (efComonad.{u, v, w} L k).cofree.obj X
  let SQ : Set FX.A := {z | ¬ EFCoalgebra.IsNonConst FX z ∨ EFCoalgebra.Le FX z (Sum.inl wEF)}
  have hconstQ : ∀ c : L.Constants, Structure.funMap (L := L) c Fin.elim0 ∈ SQ := fun c ↦
    Or.inl ((EFCoalgebra.not_isNonConst_iff_exists_const FX _).mpr ⟨c, rfl⟩)
  have hdownQ : ∀ z₁ z₂ : FX.A, EFCoalgebra.Le FX z₁ z₂ → z₂ ∈ SQ → z₁ ∈ SQ := fun _ _ h12 hz₂ ↦
    hz₂.elim (fun hnc ↦ False.elim (hnc (EFCoalgebra.isNonConst_right_of_le h12)))
      (fun hle ↦ Or.inr (EFCoalgebra.le_trans h12 hle))
  let Q := EFCoalgebra.subCoalgebra FX SQ hconstQ hdownQ
  let e₁ : Q ⟶ FX := EFCoalgebra.subCoalgebraIncl FX SQ hconstQ hdownQ
  have he₁ : efCoalgebraEmbedding L k e₁ :=
    EFCoalgebra.efCoalgebraEmbedding_subCoalgebraIncl FX SQ hconstQ hdownQ
  have hQ : EFCoalgebra.IsPath Q := (EFCoalgebra.isPath_iff_total Q).mpr fun z₁ z₂ hz₁ hz₂ ↦
    (EFCoalgebra.le_total_of_le
      (z₁.2.resolve_left fun hnc ↦ hnc ((EFCoalgebra.hom_isNonConst_iff e₁ z₁).mpr hz₁))
      (z₂.2.resolve_left fun hnc ↦ hnc ((EFCoalgebra.hom_isNonConst_iff e₁ z₂).mpr hz₂))).imp
      (EFCoalgebra.hom_le_iff_of_embedding he₁ z₁ z₂).mp
      (EFCoalgebra.hom_le_iff_of_embedding he₁ z₂ z₁).mp
  have hef_emb : efCoalgebraEmbedding L k (e ≫ f) := hfe hP e he
  have hef_ps : ∀ (j : ℕ) (hj : j < m), (e ≫ f).f (ps[j]'(by omega)) =
      Sum.inl (efWordTake wEF (i := j) (by simp [wEF, hwlen]; omega)) := fun j hj ↦ by
    rw [cofree_hom_inl (e ≫ f) (hord j (by omega))]
    apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
    · simp [efWordTake_val, wEF, hwlen, hlen, Nat.min_eq_left (show j + 1 ≤ m by omega),
        Nat.min_eq_left (show j + 1 ≤ m + 1 by omega)]
    · intro t ht₁ _
      have ht : t < j + 1 := by simp only [List.length_map, List.length_take] at ht₁; omega
      simp only [List.getElem_map, List.getElem_take, efWordTake_val, wEF, w]
      rw [List.getElem_append_left (by simp; omega)]; simp only [List.getElem_ofFn, a]
  have hrange : Set.range (e ≫ f).f ⊆ Set.range e₁.f := by
    rw [EFCoalgebra.range_subCoalgebraIncl]; rintro _ ⟨z, rfl⟩
    by_cases hz : EFCoalgebra.IsNonConst P z
    · right; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem z).mp hz)
      rw [hef_ps j (by omega), EFCoalgebra.cofree_le_iff]; exact List.take_prefix (j + 1) wEF.1
    · exact Or.inl fun h ↦ hz ((EFCoalgebra.hom_isNonConst_iff (e ≫ f) z).mp h)
  obtain ⟨i, hi_fac⟩ :=
    (EFCoalgebra.mSubobjectLE_iff_range_subset ⟨P, e ≫ f, hef_emb⟩ ⟨Q, e₁, he₁⟩).mpr hrange
  change i ≫ e₁ = e ≫ f at hi_fac
  let E := (surjectiveHom.{u, v, max u w} L).inverseImage (efComonad.{u, v, w} L k).forget
  have : PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization
      E (efCoalgebraEmbedding.{u, v, w} L k) :=
    isProperFactorizationSystem_efCoalgebra.{u, v, w} L k
  have hi : efCoalgebraEmbedding L k i :=
    PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization.of_comp_right
      (W₁ := E) (hi_fac.symm ▸ hef_emb)
  obtain ⟨d, hdi, hdf⟩ := hfo hP hQ i e e₁ hi he he₁ hi_fac.symm
  have hd : efCoalgebraEmbedding L k d :=
    PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization.of_comp_right
      (W₁ := E) (hdf.symm ▸ he₁)
  let mkQ (j : Fin (m + 1)) : Q.A :=
    ⟨Sum.inl (efWordTake wEF (i := j.1) (by rw [show wEF.1.length = m + 1 from hwlen]; exact j.2)),
      Or.inr ((EFCoalgebra.cofree_le_iff X _ wEF).mpr (List.take_prefix (j.1 + 1) wEF.1))⟩
  let qs : List Q.A := List.ofFn mkQ
  have hqlen : qs.length = m + 1 := List.length_ofFn
  have hqs_val : ∀ (j : ℕ) (hj : j < qs.length),
      e₁.f qs[j] = Sum.inl (efWordTake wEF (i := j) (by simp [wEF, hwlen]; omega)) := fun j hj ↦ by
    have hq : qs[j] = mkQ ⟨j, by omega⟩ := by dsimp only [qs]; rw [List.getElem_ofFn]
    rw [hq]; rfl
  have hqmem : ∀ z : Q.A, EFCoalgebra.IsNonConst Q z ↔ z ∈ qs := fun z ↦ ⟨fun hz ↦ by
    have hle := z.2.resolve_left fun hnc ↦ hnc ((EFCoalgebra.hom_isNonConst_iff e₁ z).mpr hz)
    cases hzv : z.1 with
    | inr _ =>
      have hnc := EFCoalgebra.isNonConst_left_of_le hle
      rw [EFCoalgebra.isNonConst_iff, hzv] at hnc; rcases hnc with ⟨_, hw⟩; cases hw
    | inl u =>
      rw [hzv, EFCoalgebra.cofree_le_iff] at hle
      have hpos := List.length_pos_of_ne_nil u.2.1
      have hule : u.1.length ≤ m + 1 := by simpa only [wEF, hwlen] using hle.length_le
      have hidx : u.1.length - 1 < qs.length := by omega
      have heq : qs[u.1.length - 1]'hidx = z := he₁.1 <| by
        change e₁.f (qs[u.1.length - 1]'hidx) = e₁.f z
        rw [hqs_val (u.1.length - 1) hidx]; change Sum.inl (efWordTake wEF _) = z.1; rw [hzv]
        apply congrArg Sum.inl; apply Subtype.ext; rw [efWordTake_val]
        rw [Nat.sub_add_cancel hpos, list_take_eq_of_prefix hle le_rfl, List.take_length]
      exact heq ▸ List.getElem_mem hidx,
    fun hz ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      rw [← EFCoalgebra.hom_isNonConst_iff e₁, hqs_val j hj]
      exact (EFCoalgebra.isNonConst_iff FX _).mpr ⟨_, rfl⟩⟩
  have hqord : ∀ (j : ℕ) (hj : j < qs.length),
      Q.a qs[j] = Sum.inl ⟨qs.take (j + 1), list_take_succ_ne_nil hj,
        list_take_succ_length_le (by omega)⟩ := fun j hj ↦ by
    have hmapInj : Function.Injective ((efComonad L k).map e₁.f) :=
      (efComonad_preserves_strongInjective L k he₁).1
    apply hmapInj
    rw [← EFCoalgebra.hom_a_apply e₁, hqs_val j hj, efComonad_map_inl]
    apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
    · change (efCoextList (fun y : EFCarr L k X.carrier ↦ y)
          (efWordTake wEF (i := j) (by simp [wEF, hwlen]; omega))).length =
        ((qs.take (j + 1)).map e₁.f).length
      rw [efCoextList_length, List.length_map, List.length_take, efWordTake_val, List.length_take]
      simp only [wEF, hwlen, hqlen]
    · intro t _ ht₂
      change t < ((qs.take (j + 1)).map e₁.f).length at ht₂
      rw [List.length_map, List.length_take] at ht₂
      have ht : t < j + 1 := by omega
      change (efCoextList (fun y : EFCarr L k X.carrier ↦ y)
          (efWordTake wEF (i := j) (by simp [wEF, hwlen]; omega)))[t]'(by
            rw [efCoextList_length, efWordTake_val, List.length_take]; simp [wEF, hwlen]; omega) =
        ((qs.take (j + 1)).map e₁.f)[t]'(by rw [List.length_map, List.length_take]; omega)
      rw [efCoextList_getElem, List.getElem_map, List.getElem_take, hqs_val t (by omega)]
      apply congrArg Sum.inl; apply Subtype.ext
      simp only [efWordTake_val, List.take_take, Nat.min_eq_left (show t + 1 ≤ j + 1 by omega)]
  have hi_ps : ∀ (j : ℕ) (hj : j < m), i.f (ps[j]'(by omega)) = qs[j]'(by omega) := fun j hj ↦
    he₁.1 <| by change (i ≫ e₁).f _ = e₁.f _; rw [hi_fac, hef_ps j hj, hqs_val j (by omega)]
  let y : Y := cofreeCounit Y ((d ≫ g).f (qs[m]'(by omega)))
  have hxf : ∀ (j : ℕ) (hj : j < m + 1), cofreeCounit X ((d ≫ f).f (qs[j]'(by omega))) =
      w[j]'(by omega) := fun j hj ↦ by
    rw [hdf, hqs_val j (by omega)]
    exact list_take_succ_getLast (l := w) (i := j) (by omega)
  refine ⟨Q, hQ, d, hd, qs, hqlen, y, hqmem, hqord, ?_, ?_⟩
  · refine fin_snoc_eq_of_lt_eq a x _ (fun j hj ↦ ?_) ?_
    · rw [hxf j (Nat.lt_succ_of_lt hj)]
      simp only [w]; rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [hxf m (Nat.lt_succ_self m)]
      simp only [w]; rw [List.getElem_append_right (by simp)]; simp
  · refine fin_snoc_eq_of_lt_eq b y _ (fun j hj ↦ ?_) rfl
    dsimp only [b]; rw [← hi_ps j hj]
    change cofreeCounit Y (g.f ((i ≫ d).f (ps[j]'(by omega)))) = _; rw [hdi]; rfl

private lemma efRoundEquiv_of_bisim_aux {k : ℕ} {A B : Struc.{max u w} L}
    {R : (efComonad.{u, v, w} L.withEqRel k).Coalgebra}
    {f : R ⟶ (efComonad.{u, v, w} L.withEqRel k).cofree.obj A.withEqRel}
    {g : R ⟶ (efComonad.{u, v, w} L.withEqRel k).cofree.obj B.withEqRel}
    (hfe : MorphismProperty.IsPathwiseEmbedding
      (efCoalgebraEmbedding L.withEqRel k) EFCoalgebra.IsPath f)
    (hfo : MorphismProperty.IsOpenMorphism
      (efCoalgebraEmbedding L.withEqRel k) EFCoalgebra.IsPath f)
    (hge : MorphismProperty.IsPathwiseEmbedding
      (efCoalgebraEmbedding L.withEqRel k) EFCoalgebra.IsPath g)
    (hgo : MorphismProperty.IsOpenMorphism
      (efCoalgebraEmbedding L.withEqRel k) EFCoalgebra.IsPath g) :
    ∀ (r m : ℕ) (_ : m + r = k) (P : (efComonad.{u, v, w} L.withEqRel k).Coalgebra),
      EFCoalgebra.IsPath P → ∀ (e : P ⟶ R), efCoalgebraEmbedding L.withEqRel k e →
        ∀ (ps : List P.A) (_ : ps.length = m),
          (∀ z : P.A, EFCoalgebra.IsNonConst P z ↔ z ∈ ps) →
          (∀ (j : ℕ) (hj : j < ps.length),
            P.a ps[j] = Sum.inl ⟨ps.take (j + 1), list_take_succ_ne_nil hj,
              list_take_succ_length_le (by omega)⟩) →
          L.EFRoundEquiv r
            (fun j : Fin m ↦ cofreeCounitBase A ((e ≫ f).f (ps[j.1]'(by omega))))
            (fun j : Fin m ↦ cofreeCounitBase B ((e ≫ g).f (ps[j.1]'(by omega)))) := by
  intro r
  induction r with
  | zero =>
    intro m _ P hP e he ps hlen _ _
    exact atomicEquiv_of_path_span hP (e ≫ f) (hfe hP e he) (e ≫ g) (hge hP e he) ps hlen
  | succ r ih =>
    intro m hm P hP e he ps hlen hmem hord
    rw [efRoundEquiv_succ]
    refine ⟨atomicEquiv_of_path_span hP (e ≫ f) (hfe hP e he) (e ≫ g) (hge hP e he) ps hlen,
      fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨Q, hQ, d, hd, qs, hqlen, y, hqmem, hqord, hfx, hgy⟩ :=
        open_path_step (g := g) hfe hfo hP e he (by omega) ps hlen hmem hord (x : A.withEqRel)
      let yB : B := y
      have hres := ih (m + 1) (by omega) Q hQ d hd qs hqlen hqmem hqord
      exact ⟨yB, hfx ▸ hgy ▸ hres⟩
    · obtain ⟨Q, hQ, d, hd, qs, hqlen, x, hqmem, hqord, hgy, hfx⟩ :=
        open_path_step (g := f) hge hgo hP e he (by omega) ps hlen hmem hord (y : B.withEqRel)
      let xA : A := x
      have hres := ih (m + 1) (by omega) Q hQ d hd qs hqlen hqmem hqord
      exact ⟨xA, hfx ▸ hgy ▸ hres⟩

end BisimForwardHelpers

section BisimBackwardPlayHelpers
variable {L : Language.{u, v}}

private abbrev HereditaryPlay (k : ℕ) (A B : Struc.{max u w} L) : Type (max u w) :=
  {p : List (A × B) // p ≠ [] ∧ p.length ≤ k ∧
    ∀ (j : ℕ) (hj : j ≤ p.length), L.EFRoundEquiv (k - j)
      (fun i : Fin j ↦ (p[i.1]'(lt_of_lt_of_le i.2 hj)).1)
      (fun i : Fin j ↦ (p[i.1]'(lt_of_lt_of_le i.2 hj)).2)}
private abbrev RCarr (k : ℕ) (A B : Struc.{max u w} L) : Type (max u w) :=
  HereditaryPlay k A B ⊕ ULift.{max u w} L.withEqRel.Constants

section PlayOps
variable {k : ℕ} {A B : Struc.{max u w} L}
private def hpTake (p : HereditaryPlay k A B) {i : ℕ} (hi : i < p.1.length) :
    HereditaryPlay k A B :=
  ⟨p.1.take (i + 1), list_take_succ_ne_nil hi, list_take_succ_length_le p.2.2.1, fun j hj ↦ by
    have hlen : (p.1.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
    convert p.2.2.2 j (by omega) using 1 <;> exact funext fun t ↦ by simp [List.getElem_take]⟩
private def hpSwap (p : HereditaryPlay k A B) : HereditaryPlay k B A :=
  ⟨p.1.map Prod.swap, mt List.map_eq_nil_iff.mp p.2.1,
    by simpa only [List.length_map] using p.2.2.1, fun j hj ↦ by
      have hj' : j ≤ p.1.length := by simpa only [List.length_map] using hj
      convert (p.2.2.2 j hj').symm using 1 <;> exact funext fun t ↦ by simp⟩
private def rFstFun : RCarr k A B → EFCarr L.withEqRel k A.withEqRel.carrier
  | Sum.inl p => Sum.inl ⟨p.1.map Prod.fst, mt List.map_eq_nil_iff.mp p.2.1,
      by change (p.1.map Prod.fst).length ≤ k; rw [List.length_map]; exact p.2.2.1⟩
  | Sum.inr c => Sum.inr c
private def rSndFun : RCarr k A B → EFCarr L.withEqRel k B.withEqRel.carrier
  | Sum.inl p => Sum.inl ⟨p.1.map Prod.snd, mt List.map_eq_nil_iff.mp p.2.1,
      by change (p.1.map Prod.snd).length ≤ k; rw [List.length_map]; exact p.2.2.1⟩
  | Sum.inr c => Sum.inr c
private def rSwapFun : RCarr k A B → RCarr k B A
  | Sum.inl p => Sum.inl (hpSwap p)
  | Sum.inr c => Sum.inr c
private lemma rFstFun_rSwapFun (x : RCarr k A B) : rFstFun (rSwapFun x) = rSndFun x := by
  cases x with
  | inr _ => rfl
  | inl p =>
    apply congrArg Sum.inl; apply Subtype.ext
    change (p.1.map Prod.swap).map Prod.fst = p.1.map Prod.snd; rw [List.map_map]; rfl
private lemma rSwapFun_rSwapFun (x : RCarr k A B) : rSwapFun (rSwapFun x) = x := by
  cases x with
  | inr _ => rfl
  | inl p =>
    apply congrArg Sum.inl; apply Subtype.ext
    change (p.1.map Prod.swap).map Prod.swap = p.1; rw [List.map_map]; simp [Function.comp_def]
private def rCoalgList (p : HereditaryPlay k A B) : List (RCarr k A B) :=
  List.ofFn fun i : Fin p.1.length ↦ Sum.inl (hpTake p i.2)
private lemma rCoalgList_length (p : HereditaryPlay k A B) :
    (rCoalgList p).length = p.1.length := List.length_ofFn
private lemma rCoalgList_ne_nil (p : HereditaryPlay k A B) : rCoalgList p ≠ [] := fun h ↦
  p.2.1 (List.eq_nil_of_length_eq_zero (by simpa [rCoalgList_length] using congrArg List.length h))
private lemma rCoalgList_length_le (p : HereditaryPlay k A B) : (rCoalgList p).length ≤ k := by
  rw [rCoalgList_length]; exact p.2.2.1
private lemma rCoalgList_prefix {p₁ p₂ : HereditaryPlay k A B} (h : p₁.1 <+: p₂.1) :
    rCoalgList p₁ <+: rCoalgList p₂ := by
  have heq : rCoalgList p₁ = (rCoalgList p₂).take p₁.1.length := by
    apply List.ext_getElem
    · simp [rCoalgList, Nat.min_eq_left h.length_le]
    · intro i hi₁ _
      have hi : i < p₁.1.length := by simpa [rCoalgList] using hi₁
      simp only [rCoalgList, List.getElem_take, List.getElem_ofFn]
      exact congrArg Sum.inl (Subtype.ext (list_take_eq_of_prefix h (Nat.succ_le_of_lt hi)).symm)
  exact heq ▸ List.take_prefix _ _
private def rMapFun : RCarr k A B → EFCarr L.withEqRel k (RCarr k A B)
  | Sum.inl p => Sum.inl ⟨rCoalgList p, rCoalgList_ne_nil p, rCoalgList_length_le p⟩
  | Sum.inr c => Sum.inr c
end PlayOps

private lemma exists_max_hp_of_tuple {k : ℕ} {A B : Struc.{max u w} L} :
    ∀ {n : ℕ} (s : Fin n → RCarr k A B),
      (∀ i j p₁ p₂, s i = Sum.inl p₁ → s j = Sum.inl p₂ → p₁.1 <+: p₂.1 ∨ p₂.1 <+: p₁.1) →
      (∀ i, ∃ c : L.Constants, s i = Sum.inr ⟨c⟩) ∨
        ∃ (i₀ : Fin n) (pmax : HereditaryPlay k A B),
          s i₀ = Sum.inl pmax ∧ ∀ i p, s i = Sum.inl p → p.1 <+: pmax.1
  | 0, _, _ => Or.inl fun i ↦ i.elim0
  | n + 1, s, hcomp => by
    rcases exists_max_hp_of_tuple (s ∘ Fin.castSucc)
        (fun i j p₁ p₂ hi hj ↦ hcomp i.castSucc j.castSucc p₁ p₂ hi hj) with
      hall | ⟨i₀, pmax, hi₀, hpmax⟩
    · cases hlast : s (Fin.last n) with
      | inr c => rcases c with ⟨c⟩; exact Or.inl fun i ↦ Fin.lastCases ⟨c, hlast⟩ (fun j ↦ hall j) i
      | inl p =>
        refine Or.inr ⟨Fin.last n, p, hlast, fun i q hq ↦ Fin.lastCases (fun hq' ↦ ?_)
          (fun j hj ↦ ?_) i hq⟩
        · rw [hlast] at hq'; cases Sum.inl.inj hq'; exact List.prefix_refl _
        · obtain ⟨c, hc⟩ := hall j; dsimp only [Function.comp_apply] at hc; rw [hc] at hj; cases hj
    · cases hlast : s (Fin.last n) with
      | inr _ => exact Or.inr ⟨i₀.castSucc, pmax, hi₀, fun i q hq ↦ Fin.lastCases
          (fun hq' ↦ by rw [hlast] at hq'; cases hq') (fun j hj ↦ hpmax j q hj) i hq⟩
      | inl p =>
        rcases hcomp i₀.castSucc (Fin.last n) pmax p hi₀ hlast with hmp | hpm
        · exact Or.inr ⟨Fin.last n, p, hlast, fun i q hq ↦ Fin.lastCases
            (fun hq' ↦ by rw [hlast] at hq'; cases Sum.inl.inj hq'; exact List.prefix_refl _)
            (fun j hj ↦ (hpmax j q hj).trans hmp) i hq⟩
        · exact Or.inr ⟨i₀.castSucc, pmax, hi₀, fun i q hq ↦ Fin.lastCases
            (fun hq' ↦ by rw [hlast] at hq'; cases Sum.inl.inj hq'; exact hpm)
            (fun j hj ↦ hpmax j q hj) i hq⟩

private lemma relMap_fst_iff_snd_of_comp {k : ℕ} {A B : Struc.{max u w} L}
    (hEF : L.EFRoundEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))
    {n : ℕ} (R_sym : L.withEqRel.Relations n) (s : Fin n → RCarr k A B)
    (hcomp : ∀ i j p₁ p₂, s i = Sum.inl p₁ → s j = Sum.inl p₂ → p₁.1 <+: p₂.1 ∨ p₂.1 <+: p₁.1) :
    Structure.RelMap (L := L.withEqRel) (M := A.withEqRel) R_sym
      (efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘ rFstFun ∘ s) ↔
    Structure.RelMap (L := L.withEqRel) (M := B.withEqRel) R_sym
      (efCounitFun (L := L.withEqRel) (k := k) (A := B.withEqRel.carrier) ∘ rSndFun ∘ s) := by
  let evalF : RCarr k A B → A := fun x ↦
    efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) (rFstFun x)
  let evalG : RCarr k A B → B := fun x ↦
    efCounitFun (L := L.withEqRel) (k := k) (A := B.withEqRel.carrier) (rSndFun x)
  have hofAt : ∀ {m : ℕ} {a : Fin m → A} {b : Fin m → B} (_ : L.AtomicEquiv a b)
      (idx : Fin n → Fin m ⊕ L.Constants),
      (∀ i, evalF (s i) = evalVarOrConst (L := L) a (idx i)) →
      (∀ i, evalG (s i) = evalVarOrConst (L := L) b (idx i)) →
      (Structure.RelMap (L := L.withEqRel) (M := A.withEqRel) R_sym
        (efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘ rFstFun ∘ s) ↔
       Structure.RelMap (L := L.withEqRel) (M := B.withEqRel) R_sym
        (efCounitFun (L := L.withEqRel) (k := k) (A := B.withEqRel.carrier) ∘ rSndFun ∘ s)) := by
    intro m a b hAt idx h1 h2
    rw [show (efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘ rFstFun ∘ s) =
        evalVarOrConst (L := L) a ∘ idx from funext h1,
      show (efCounitFun (L := L.withEqRel) (k := k) (A := B.withEqRel.carrier) ∘ rSndFun ∘ s) =
        evalVarOrConst (L := L) b ∘ idx from funext h2]
    match n, R_sym with
    | 0, R_sym => exact hAt.1 R_sym idx
    | 1, R_sym => exact hAt.1 R_sym idx
    | 2, none => exact hAt.2 (idx 0) (idx 1)
    | 2, some R_sym => exact hAt.1 R_sym idx
    | _ + 3, R_sym => exact hAt.1 R_sym idx
  rcases exists_max_hp_of_tuple s hcomp with hall | ⟨_, pmax, _, hpmax⟩
  · choose c hc using hall
    exact hofAt hEF.atomicEquiv (fun i ↦ Sum.inr (c i))
      (fun i ↦ by rw [hc i]; rfl) (fun i ↦ by rw [hc i]; rfl)
  · let m := pmax.1.length
    let a : Fin m → A := fun t ↦ (pmax.1[t.1]'t.2).1
    let b : Fin m → B := fun t ↦ (pmax.1[t.1]'t.2).2
    let idx : Fin n → Fin m ⊕ L.Constants := fun i ↦
      match hi : s i with
      | Sum.inr ⟨c⟩ => Sum.inr c
      | Sum.inl p =>
        have hpre := hpmax i p hi; have hpos := List.length_pos_of_ne_nil p.2.1
        Sum.inl ⟨p.1.length - 1, by have := hpre.length_le; omega⟩
    refine hofAt (pmax.2.2.2 m le_rfl).atomicEquiv idx (fun i ↦ ?_) (fun i ↦ ?_)
    · dsimp only [idx]; split
      next c hi => rw [show evalF (s i) = evalF (Sum.inr ⟨c⟩) from congrArg evalF hi]; rfl
      next p hi =>
        rw [show evalF (s i) = evalF (Sum.inl p) from congrArg evalF hi]
        change (p.1.map Prod.fst).getLast (mt List.map_eq_nil_iff.mp p.2.1) =
          (pmax.1[p.1.length - 1]'_).1
        have hpos := List.length_pos_of_ne_nil p.2.1
        rw [List.getLast_eq_getElem]; simp only [List.length_map, List.getElem_map]
        exact congrArg Prod.fst (list_getElem_of_prefix (hpmax i p hi) (by omega))
    · dsimp only [idx]; split
      next c hi => rw [show evalG (s i) = evalG (Sum.inr ⟨c⟩) from congrArg evalG hi]; rfl
      next p hi =>
        rw [show evalG (s i) = evalG (Sum.inl p) from congrArg evalG hi]
        change (p.1.map Prod.snd).getLast (mt List.map_eq_nil_iff.mp p.2.1) =
          (pmax.1[p.1.length - 1]'_).2
        have hpos := List.length_pos_of_ne_nil p.2.1
        rw [List.getLast_eq_getElem]; simp only [List.length_map, List.getElem_map]
        exact congrArg Prod.snd (list_getElem_of_prefix (hpmax i p hi) (by omega))

private lemma extend_hereditary_list {k : ℕ} {A B : Struc.{max u w} L}
    (w : List A) (hwk : w.length ≤ k) :
    ∀ (d : ℕ) (p : List (A × B)),
      p.length + d = w.length → p.map Prod.fst = w.take p.length →
      (∀ (j : ℕ) (hj : j ≤ p.length),
        L.EFRoundEquiv (k - j)
          (fun i : Fin j ↦ (p[i.1]'(lt_of_lt_of_le i.2 hj)).1)
          (fun i : Fin j ↦ (p[i.1]'(lt_of_lt_of_le i.2 hj)).2)) →
      ∃ q : List (A × B),
        q.length = w.length ∧ q.take p.length = p ∧ q.map Prod.fst = w ∧
        (∀ (j : ℕ) (hj : j ≤ q.length),
          L.EFRoundEquiv (k - j)
            (fun i : Fin j ↦ (q[i.1]'(lt_of_lt_of_le i.2 hj)).1)
            (fun i : Fin j ↦ (q[i.1]'(lt_of_lt_of_le i.2 hj)).2))
  | 0, p, hlen, hfst, hher => by
    have hp : p.length = w.length := by omega
    exact ⟨p, hp, List.take_length, by rw [hfst, hp, List.take_length], hher⟩
  | d + 1, p, hlen, hfst, hher => by
    let n := p.length
    have hnw : n < w.length := by omega
    have hcur := hher n le_rfl
    rw [show k - n = (k - (n + 1)) + 1 by omega, efRoundEquiv_succ] at hcur
    obtain ⟨y, hy⟩ := hcur.2.1 (w[n]'hnw)
    let p' : List (A × B) := p ++ [(w[n]'hnw, y)]
    have hp'len : p'.length = n + 1 := by simp [p', n]
    have hp'fst : p'.map Prod.fst = w.take p'.length := by
      rw [hp'len]; simp only [p', List.map_append, List.map_cons, List.map_nil, hfst]
      exact (List.take_succ_eq_append_getElem hnw).symm
    have hp'her : ∀ (j : ℕ) (hj : j ≤ p'.length),
        L.EFRoundEquiv (k - j)
          (fun i : Fin j ↦ (p'[i.1]'(lt_of_lt_of_le i.2 hj)).1)
          (fun i : Fin j ↦ (p'[i.1]'(lt_of_lt_of_le i.2 hj)).2) := fun j hj ↦ by
      by_cases hjn : j ≤ n
      · convert hher j hjn using 1 <;>
          exact funext fun i ↦ by
            dsimp only [p']; rw [List.getElem_append_left (lt_of_lt_of_le i.2 hjn)]
      · have hjeq : j = n + 1 := by omega
        subst j
        have h1 : (fun i : Fin (n + 1) ↦ (p'[i.1]'(by omega)).1) =
            Fin.snoc (α := fun _ ↦ A.carrier) (fun t : Fin n ↦ (p[t.1]'t.2).1) (w[n]'hnw) :=
          fin_snoc_eq_of_lt_eq _ _ _
            (fun i hi ↦ by dsimp only [p']; rw [List.getElem_append_left hi])
            (by dsimp only [p']; rw [List.getElem_append_right le_rfl]; simp [n])
        have h2 : (fun i : Fin (n + 1) ↦ (p'[i.1]'(by omega)).2) =
            Fin.snoc (α := fun _ ↦ B.carrier) (fun t : Fin n ↦ (p[t.1]'t.2).2) y :=
          fin_snoc_eq_of_lt_eq _ _ _
            (fun i hi ↦ by dsimp only [p']; rw [List.getElem_append_left hi])
            (by dsimp only [p']; rw [List.getElem_append_right le_rfl]; simp [n])
        exact h1 ▸ h2 ▸ hy
    obtain ⟨q, hqlen, hqtake, hqfst, hqher⟩ :=
      extend_hereditary_list w hwk d p' (by omega) hp'fst hp'her
    refine ⟨q, hqlen, ?_, hqfst, hqher⟩
    rw [show p.length = n from rfl, show q.take n = (q.take (n + 1)).take n by
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ n)],
      show n + 1 = p'.length from hp'len.symm, hqtake]
    simp [p', n]

end BisimBackwardPlayHelpers

section BisimBackwardCoalgebraHelpers

variable {L : Language.{u, v}} [L.IsRelationalWithConstants]

private def rStruc {k : ℕ} (A B : Struc.{max u w} L) : Struc.{max u w} L.withEqRel where
  carrier := RCarr k A B
  str :=
    { funMap := fun {n} F _ ↦ match n, F with
        | 0, c => Sum.inr ⟨c⟩
        | n + 1, F => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
      RelMap := fun R_sym s ↦
        (∀ i j p₁ p₂, s i = Sum.inl p₁ → s j = Sum.inl p₂ → p₁.1 <+: p₂.1 ∨ p₂.1 <+: p₁.1) ∧
        Structure.RelMap (L := L.withEqRel) (M := A.withEqRel) R_sym
          (efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘ rFstFun ∘ s) }
private lemma efCounitFun_rMapFun {k : ℕ} {A B : Struc.{max u w} L} (x : RCarr k A B) :
    efCounitFun (L := L.withEqRel) (k := k) (A := (rStruc (k := k) A B).carrier) (rMapFun x) =
      x := by
  cases x with
  | inr c => rcases c with ⟨c⟩; rfl
  | inl p =>
    change (rCoalgList p).getLast (rCoalgList_ne_nil p) = Sum.inl p
    rw [List.getLast_eq_getElem]; have hpos := List.length_pos_of_ne_nil p.2.1
    simp only [rCoalgList, List.length_ofFn, List.getElem_ofFn]
    exact congrArg Sum.inl (Subtype.ext (by simp [hpTake, Nat.sub_add_cancel hpos]))
omit [L.IsRelationalWithConstants] in
private lemma r_comp_map {α β : Type*} {k : ℕ} {A B : Struc.{max u w} L} {n : ℕ}
    {s : Fin n → RCarr k A B} {φ : RCarr k A B → α ⊕ β}
    {ψ : HereditaryPlay k A B → α} (hφl : ∀ p, φ (Sum.inl p) = Sum.inl (ψ p))
    (hφr : ∀ c, ∃ b, φ (Sum.inr c) = Sum.inr b) {R : α → α → Prop}
    (hpres : ∀ p₁ p₂, p₁.1 <+: p₂.1 → R (ψ p₁) (ψ p₂))
    (hs : ∀ i j p₁ p₂, s i = Sum.inl p₁ → s j = Sum.inl p₂ → p₁.1 <+: p₂.1 ∨ p₂.1 <+: p₁.1) :
    ∀ i j w₁ w₂, φ (s i) = Sum.inl w₁ → φ (s j) = Sum.inl w₂ → R w₁ w₂ ∨ R w₂ w₁ := by
  intro i j w₁ w₂ hi hj
  cases hsi : s i with
  | inr c => obtain ⟨_, hb⟩ := hφr c; rw [hsi, hb] at hi; cases hi
  | inl p₁ => cases hsj : s j with
    | inr c => obtain ⟨_, hb⟩ := hφr c; rw [hsj, hb] at hj; cases hj
    | inl p₂ =>
      rw [hsi, hφl] at hi; rw [hsj, hφl] at hj; cases Sum.inl.inj hi; cases Sum.inl.inj hj
      exact (hs i j p₁ p₂ hsi hsj).imp (hpres p₁ p₂) (hpres p₂ p₁)
private def rCoalgHom {k : ℕ} (A B : Struc.{max u w} L) :
    rStruc (k := k) A B ⟶ (efComonad.{u, v, w} L.withEqRel k).obj (rStruc (k := k) A B) :=
  Struc.ofHom
    { toFun := rMapFun
      map_fun' := fun {n} F _ ↦ match n, F with
        | 0, _ => rfl
        | n + 1, F => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
      map_rel' := fun _ s hs ↦
        ⟨r_comp_map (φ := rMapFun) (R := fun w₁ w₂ ↦ w₁.1 <+: w₂.1)
            (fun _ ↦ rfl) (fun c ↦ ⟨c, rfl⟩) (fun _ _ h ↦ rCoalgList_prefix h) hs.1,
          by convert hs using 1; exact funext fun i ↦ efCounitFun_rMapFun (s i)⟩ }
private def rCoalgebra {k : ℕ} (A B : Struc.{max u w} L) :
    (efComonad.{u, v, w} L.withEqRel k).Coalgebra where
  A := rStruc (k := k) A B; a := rCoalgHom A B; counit := Struc.hom_ext efCounitFun_rMapFun
  coassoc := Struc.hom_ext fun x ↦ by
    cases x with
    | inr c => rcases c with ⟨c⟩; rfl
    | inl p =>
      let w : EFWord k (rStruc (k := k) A B).carrier :=
        ⟨rCoalgList p, rCoalgList_ne_nil p, rCoalgList_length_le p⟩
      change (efComonad L.withEqRel k).δ.app (rStruc (k := k) A B) (Sum.inl w) =
        (efComonad L.withEqRel k).map (rCoalgHom A B) (Sum.inl w)
      rw [efComonad_δ_inl, efComonad_map_inl]
      apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
      · change (efCoextList (fun y : EFCarr L.withEqRel k (rStruc (k := k) A B).carrier ↦ y)
            w).length = (w.1.map (rCoalgHom A B)).length
        rw [efCoextList_length, List.length_map]
      · intro i hi₁ _
        change i < (efCoextList
          (fun y : EFCarr L.withEqRel k (rStruc (k := k) A B).carrier ↦ y) w).length at hi₁
        rw [efCoextList_length] at hi₁
        have hi : i < p.1.length := by
          change i < (rCoalgList p).length at hi₁; rwa [rCoalgList_length] at hi₁
        change (efCoextList (fun y : EFCarr L.withEqRel k (rStruc (k := k) A B).carrier ↦ y) w)[i]'(
            by rw [efCoextList_length]; exact hi₁) =
          (w.1.map (rCoalgHom A B))[i]'(by rw [List.length_map]; exact hi₁)
        rw [efCoextList_getElem, List.getElem_map]
        have hget : w.1[i]'hi₁ = Sum.inl (hpTake p hi) := by
          change (rCoalgList p)[i]'(by rw [rCoalgList_length]; exact hi) = _
          simp only [rCoalgList, List.getElem_ofFn]
        change Sum.inl (efWordTake w _) = rMapFun (w.1[i]'hi₁)
        rw [hget, rMapFun]; apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
        · change (List.take (i + 1) (rCoalgList p)).length = (rCoalgList (hpTake p hi)).length
          simp [rCoalgList_length, hpTake, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
        · intro j hj₁ _
          change j < (List.take (i + 1) (rCoalgList p)).length at hj₁
          have hj : j < i + 1 := by simp only [List.length_take] at hj₁; omega
          change (List.take (i + 1) (rCoalgList p))[j]'hj₁ = (rCoalgList (hpTake p hi))[j]'_
          simp only [List.getElem_take, rCoalgList, List.getElem_ofFn]
          exact congrArg Sum.inl (Subtype.ext (by
            simp [hpTake, List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hj)]))
private lemma rCoalgebra_le_iff {k : ℕ} {A B : Struc.{max u w} L}
    (p₁ p₂ : HereditaryPlay k A B) :
    EFCoalgebra.Le (rCoalgebra (k := k) A B) (Sum.inl p₁) (Sum.inl p₂) ↔ p₁.1 <+: p₂.1 := by
  refine ⟨?_, fun hpre ↦ ⟨⟨rCoalgList p₁, rCoalgList_ne_nil p₁, rCoalgList_length_le p₁⟩,
    ⟨rCoalgList p₂, rCoalgList_ne_nil p₂, rCoalgList_length_le p₂⟩, rfl, rfl,
    rCoalgList_prefix hpre⟩⟩
  rintro ⟨w₁, w₂, h1, h2, hpre⟩
  have hw1 : w₁.1 = rCoalgList p₁ := congrArg Subtype.val (Sum.inl.inj h1.symm)
  have hw2 : w₂.1 = rCoalgList p₂ := congrArg Subtype.val (Sum.inl.inj h2.symm)
  have hpre' : rCoalgList p₁ <+: rCoalgList p₂ := hw1 ▸ hw2 ▸ hpre
  have hpos := List.length_pos_of_ne_nil p₁.2.1
  have hget := list_getElem_of_prefix hpre' (i := p₁.1.length - 1)
    (by rw [rCoalgList_length]; omega)
  simp only [rCoalgList, List.getElem_ofFn] at hget
  have hval := congrArg Subtype.val (Sum.inl.inj hget)
  simp only [hpTake, Nat.sub_add_cancel hpos, List.take_length] at hval
  exact hval ▸ List.take_prefix _ _
private def rProjFstHom {k : ℕ} (A B : Struc.{max u w} L) :
    rStruc (k := k) A B ⟶ (efComonad.{u, v, w} L.withEqRel k).obj A.withEqRel :=
  Struc.ofHom
    { toFun := rFstFun
      map_fun' := fun {n} F _ ↦ match n, F with
        | 0, _ => rfl
        | n + 1, F => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
      map_rel' := fun _ _ hs ↦
        ⟨r_comp_map (φ := rFstFun) (R := fun w₁ w₂ ↦ w₁.1 <+: w₂.1)
          (fun _ ↦ rfl) (fun c ↦ ⟨c, rfl⟩) (fun _ _ h ↦ h.map Prod.fst) hs.1, hs.2⟩ }
private def rProjFst {k : ℕ} (A B : Struc.{max u w} L) :
    rCoalgebra (k := k) A B ⟶ (efComonad.{u, v, w} L.withEqRel k).cofree.obj A.withEqRel where
  f := rProjFstHom A B
  h := Struc.hom_ext fun x ↦ by
    cases x with
    | inr c => rcases c with ⟨c⟩; rfl
    | inl p =>
      let w : EFWord k (rStruc (k := k) A B).carrier :=
        ⟨rCoalgList p, rCoalgList_ne_nil p, rCoalgList_length_le p⟩
      let wf : EFWord k A.withEqRel.carrier :=
        ⟨p.1.map Prod.fst, mt List.map_eq_nil_iff.mp p.2.1,
          by change (p.1.map Prod.fst).length ≤ k; rw [List.length_map]; exact p.2.2.1⟩
      change (efComonad L.withEqRel k).map (rProjFstHom A B) (Sum.inl w) =
        (efComonad L.withEqRel k).δ.app A.withEqRel (Sum.inl wf)
      rw [efComonad_map_inl, efComonad_δ_inl]
      apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
      · change (w.1.map (rProjFstHom A B)).length =
          (efCoextList (fun y : EFCarr L.withEqRel k A.withEqRel.carrier ↦ y) wf).length
        rw [List.length_map, efCoextList_length]
        change (rCoalgList p).length = (p.1.map Prod.fst).length
        rw [rCoalgList_length, List.length_map]
      · intro i hi₁ _
        dsimp only at hi₁; rw [List.length_map] at hi₁
        have hi : i < p.1.length := by
          change i < (rCoalgList p).length at hi₁; rwa [rCoalgList_length] at hi₁
        change (w.1.map (rProjFstHom A B))[i]'(by rw [List.length_map]; exact hi₁) =
          (efCoextList (fun y : EFCarr L.withEqRel k A.withEqRel.carrier ↦ y) wf)[i]'(by
            rw [efCoextList_length]; change i < (p.1.map Prod.fst).length
            rw [List.length_map]; exact hi)
        rw [List.getElem_map, efCoextList_getElem]
        have hget : w.1[i]'hi₁ = Sum.inl (hpTake p hi) := by
          change (rCoalgList p)[i]'(by rw [rCoalgList_length]; exact hi) = _
          simp only [rCoalgList, List.getElem_ofFn]
        change rFstFun (w.1[i]'hi₁) = Sum.inl (efWordTake wf _)
        rw [hget]; apply congrArg Sum.inl; apply Subtype.ext
        change (p.1.take (i + 1)).map Prod.fst = (p.1.map Prod.fst).take (i + 1)
        exact List.map_take
private def rSwapStrucHom {k : ℕ} {A B : Struc.{max u w} L}
    (hEF : L.EFRoundEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) :
    rStruc (k := k) A B ⟶ rStruc (k := k) B A :=
  Struc.ofHom
    { toFun := rSwapFun
      map_fun' := fun {n} F _ ↦ match n, F with
        | 0, _ => rfl
        | n + 1, F => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
      map_rel' := fun R_sym s hs ↦
        ⟨r_comp_map (φ := rSwapFun) (R := fun q₁ q₂ ↦ q₁.1 <+: q₂.1)
            (fun _ ↦ rfl) (fun c ↦ ⟨c, rfl⟩) (fun _ _ h ↦ h.map Prod.swap) hs.1, by
          have hcompEq : efCounitFun (L := L.withEqRel) (k := k) (A := B.withEqRel.carrier) ∘
              rFstFun ∘ rSwapFun ∘ s =
            efCounitFun (L := L.withEqRel) (k := k) (A := B.withEqRel.carrier) ∘ rSndFun ∘ s :=
              funext fun i ↦ congrArg _ (rFstFun_rSwapFun (s i))
          exact hcompEq ▸ (relMap_fst_iff_snd_of_comp hEF R_sym s hs.1).mp hs.2⟩ }
private def rSwapHom {k : ℕ} {A B : Struc.{max u w} L}
    (hEF : L.EFRoundEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) :
    rCoalgebra (k := k) A B ⟶ rCoalgebra (k := k) B A where
  f := rSwapStrucHom hEF
  h := Struc.hom_ext fun x ↦ by
    cases x with
    | inr c => rcases c with ⟨c⟩; rfl
    | inl p =>
      let w : EFWord k (rStruc (k := k) A B).carrier :=
        ⟨rCoalgList p, rCoalgList_ne_nil p, rCoalgList_length_le p⟩
      change (efComonad L.withEqRel k).map (rSwapStrucHom hEF) (Sum.inl w) =
        rMapFun (rSwapFun (Sum.inl p))
      rw [rSwapFun, rMapFun, efComonad_map_inl]
      apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
      · rw [List.length_map]
        change (rCoalgList p).length = (rCoalgList (hpSwap p)).length
        simp [rCoalgList_length, hpSwap]
      · intro i hi₁ _
        rw [List.length_map] at hi₁
        have hi : i < p.1.length := by
          change i < (rCoalgList p).length at hi₁; rwa [rCoalgList_length] at hi₁
        rw [List.getElem_map]
        have hget : w.1[i]'hi₁ = Sum.inl (hpTake p hi) := by
          change (rCoalgList p)[i]'(by rw [rCoalgList_length]; exact hi) = _
          simp only [rCoalgList, List.getElem_ofFn]
        change rSwapFun (w.1[i]'hi₁) = (rCoalgList (hpSwap p))[i]'_
        rw [hget]; simp only [rCoalgList, List.getElem_ofFn]
        exact congrArg Sum.inl (Subtype.ext (by simp [hpSwap, hpTake, List.map_take]))
private def rSwapIso {k : ℕ} {A B : Struc.{max u w} L}
    (hEF : L.EFRoundEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) :
    rCoalgebra (k := k) A B ≅ rCoalgebra (k := k) B A where
  hom := rSwapHom hEF; inv := rSwapHom hEF.symm
  hom_inv_id := Comonad.Coalgebra.Hom.ext' _ _ _ _ (Struc.hom_ext rSwapFun_rSwapFun)
  inv_hom_id := Comonad.Coalgebra.Hom.ext' _ _ _ _ (Struc.hom_ext rSwapFun_rSwapFun)

private lemma rProjFst_pathwiseEmbedding {k : ℕ} (A B : Struc.{max u w} L) :
    MorphismProperty.IsPathwiseEmbedding (efCoalgebraEmbedding L.withEqRel k)
      EFCoalgebra.IsPath (rProjFst (k := k) A B) := by
  intro P hP e he
  have hcomp : ∀ (x₁ x₂ : P.A) (p₁ p₂ : HereditaryPlay k A B),
      e.f x₁ = Sum.inl p₁ → e.f x₂ = Sum.inl p₂ → p₁.1 <+: p₂.1 ∨ p₂.1 <+: p₁.1 :=
        fun x₁ x₂ p₁ p₂ h₁ h₂ ↦ by
    have hnc₁ := (EFCoalgebra.hom_isNonConst_iff e x₁).mp
      ((EFCoalgebra.isNonConst_iff (rCoalgebra A B) (e.f x₁)).mpr ⟨_, by rw [h₁]; rfl⟩)
    have hnc₂ := (EFCoalgebra.hom_isNonConst_iff e x₂).mp
      ((EFCoalgebra.isNonConst_iff (rCoalgebra A B) (e.f x₂)).mpr ⟨_, by rw [h₂]; rfl⟩)
    rcases hP.1 x₁ x₂ hnc₁ hnc₂ with h12 | h21
    · have hle := EFCoalgebra.hom_le_of_le e h12; rw [h₁, h₂,
      rCoalgebra_le_iff] at hle; exact Or.inl hle
    · have hle := EFCoalgebra.hom_le_of_le e h21; rw [h₁, h₂,
      rCoalgebra_le_iff] at hle; exact Or.inr hle
  refine ⟨fun x₁ x₂ h ↦ he.1 ?_, fun _ R_sym s hs ↦ he.2 R_sym s ⟨fun i j p₁ p₂ hi hj ↦
    hcomp (s i) (s j) p₁ p₂ hi hj, hs.2⟩⟩
  change rFstFun (e.f x₁) = rFstFun (e.f x₂) at h; change e.f x₁ = e.f x₂
  cases hx₁ : e.f x₁ with
  | inr c₁ => cases hx₂ : e.f x₂ with
    | inr c₂ => rw [hx₁, hx₂] at h; cases Sum.inr.inj h; rfl
    | inl _ => rw [hx₁, hx₂] at h; cases h
  | inl p₁ => cases hx₂ : e.f x₂ with
    | inr _ => rw [hx₁, hx₂] at h; cases h
    | inl p₂ =>
      rw [hx₁, hx₂] at h
      have hlen : p₁.1.length = p₂.1.length := by
        have hv : (p₁.1.map Prod.fst).length = (p₂.1.map Prod.fst).length :=
          congrArg List.length (congrArg Subtype.val (Sum.inl.inj h))
        rwa [List.length_map, List.length_map] at hv
      rcases hcomp x₁ x₂ p₁ p₂ hx₁ hx₂ with h12 | h21
      · exact congrArg Sum.inl (Subtype.ext (list_eq_of_prefix_of_length_eq h12 hlen))
      · exact congrArg Sum.inl (Subtype.ext (list_eq_of_prefix_of_length_eq h21 hlen.symm).symm)

private lemma path_enum_word_spec {k : ℕ} {X : (efComonad.{u, v, w} L k).Coalgebra}
    {xs : List X.A} (hxsk : xs.length ≤ k)
    (hxmem : ∀ x : X.A, EFCoalgebra.IsNonConst X x ↔ x ∈ xs)
    (hxord : ∀ (j : ℕ) (hj : j < xs.length),
      X.a xs[j] = Sum.inl ⟨xs.take (j + 1), list_take_succ_ne_nil hj,
        list_take_succ_length_le hxsk⟩)
    {x : X.A} {u : EFWord k X.A.carrier} (hu : X.a x = Sum.inl u) :
    ∃ hlt : u.1.length - 1 < xs.length, u.1.length ≤ xs.length ∧ xs[u.1.length - 1]'hlt = x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem
    ((hxmem x).mp ((EFCoalgebra.isNonConst_iff X x).mpr ⟨u, hu⟩))
  have hval := congrArg Subtype.val (Sum.inl.inj (hu.symm.trans (hxord j hj)))
  have hlen := congrArg List.length hval
  simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hj)] at hlen
  exact ⟨by omega, by omega, by simp [hlen]⟩

private lemma rProjFst_open {k : ℕ} {A B : Struc.{max u w} L}
    (hEF : L.EFRoundEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) :
    MorphismProperty.IsOpenMorphism (efCoalgebraEmbedding L.withEqRel k)
      EFCoalgebra.IsPath (rProjFst (k := k) A B) := by
  intro P Q hP hQ i e₀ e₁ _ _ _ hsq
  obtain ⟨ps, hpsk, hpmem, hpord⟩ := EFCoalgebra.exists_path_enum P hP
  obtain ⟨qs, hqsk, hqmem, hqord⟩ := EFCoalgebra.exists_path_enum Q hQ
  have hi_ps : ∀ (j : ℕ) (hj : j < ps.length), ∃ hq : j < qs.length, i.f ps[j] = qs[j]'hq := by
    intro j hj
    obtain ⟨_, hle, hget⟩ :=
      path_enum_word_spec hqsk hqmem hqord (EFCoalgebra.hom_a_inl i (hpord j hj))
    have hmin : min (j + 1) ps.length = j + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hj)
    dsimp only at hle; simp only [List.length_map, List.length_take, hmin] at hle hget
    exact ⟨by omega, hget.symm⟩
  have hmr : ps.length ≤ qs.length := by
    by_cases h0 : ps.length = 0
    · omega
    · obtain ⟨hq, _⟩ := hi_ps (ps.length - 1) (by omega); omega
  let w : List A := qs.map fun y ↦ cofreeCounitBase A (e₁.f y)
  have hwlen : w.length = qs.length := List.length_map _
  have hwk : w.length ≤ k := hwlen ▸ hqsk
  have he₁_qs : ∀ (j : ℕ) (hj : j < qs.length),
      e₁.f qs[j] = Sum.inl ⟨w.take (j + 1), list_take_succ_ne_nil (hwlen.symm ▸ hj),
        list_take_succ_length_le hwk⟩ := fun j hj ↦ by
    rw [cofree_hom_inl e₁ (hqord j hj)]; apply congrArg Sum.inl; apply Subtype.ext
    change (qs.take (j + 1)).map (fun y ↦ cofreeCounitBase A (e₁.f y)) = w.take (j + 1)
    exact List.map_take
  have hp₀_ex : ∃ p₀ : List (A × B), p₀.length = ps.length ∧ p₀.map Prod.fst = w.take p₀.length ∧
      (∀ (j : ℕ) (hj : j ≤ p₀.length), L.EFRoundEquiv (k - j)
        (fun t : Fin j ↦ (p₀[t.1]'(lt_of_lt_of_le t.2 hj)).1)
        (fun t : Fin j ↦ (p₀[t.1]'(lt_of_lt_of_le t.2 hj)).2)) ∧
      (∀ (j : ℕ) (hj : j < ps.length),
        ∃ hpj : HereditaryPlay k A B, hpj.1 = p₀.take (j + 1) ∧ e₀.f ps[j] = Sum.inl hpj) := by
    by_cases h0 : ps.length = 0
    · refine ⟨[], h0.symm, rfl, fun j hj ↦ ?_, fun _ hj ↦ by omega⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j; convert hEF using 1
    · let m := ps.length - 1
      have hm : m < ps.length := by omega
      have hnc := (EFCoalgebra.hom_isNonConst_iff e₀ ps[m]).mpr
        ((EFCoalgebra.isNonConst_iff P ps[m]).mpr ⟨_, hpord m hm⟩)
      cases he0m : e₀.f ps[m] with
      | inr _ => rw [EFCoalgebra.isNonConst_iff, he0m] at hnc; rcases hnc with ⟨_, hw⟩; cases hw
      | inl hp =>
        have hha := EFCoalgebra.hom_a_inl e₀ (hpord m hm); rw [he0m] at hha
        have hlist : rCoalgList hp = (ps.take (m + 1)).map e₀.f :=
          congrArg Subtype.val (Sum.inl.inj hha)
        have hplen : hp.1.length = ps.length := by
          have h1 := (rCoalgList_length hp).symm.trans (congrArg List.length hlist)
          have h2 : ((ps.take (m + 1)).map e₀.f).length = ps.length := by
            rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hm)]; omega
          exact h1.trans h2
        have hfst : hp.1.map Prod.fst = w.take hp.1.length := by
          have hcomm := ConcreteCategory.congr_hom (congrArg Comonad.Coalgebra.Hom.f hsq) ps[m]
          obtain ⟨hqm, him⟩ := hi_ps m hm
          change rFstFun (e₀.f ps[m]) = e₁.f (i.f ps[m]) at hcomm
          rw [he0m, him, he₁_qs m hqm, rFstFun] at hcomm
          have hval : hp.1.map Prod.fst = w.take (m + 1) := congrArg Subtype.val (Sum.inl.inj hcomm)
          rw [show m + 1 = hp.1.length by omega] at hval; exact hval
        refine ⟨hp.1, hplen, hfst, hp.2.2.2, fun j hj ↦ ?_⟩
        have hjhp : j < hp.1.length := hplen.symm ▸ hj
        refine ⟨hpTake hp hjhp, rfl, ?_⟩
        have hget := List.getElem_of_eq hlist (i := j) (by rw [rCoalgList_length]; exact hjhp)
        have hl : (rCoalgList hp)[j]'(by rw [rCoalgList_length]; exact hjhp) =
            Sum.inl (hpTake hp hjhp) := by simp only [rCoalgList, List.getElem_ofFn]
        have hr : ((ps.take (m + 1)).map e₀.f)[j]'(by
            rw [List.length_map, List.length_take]; omega) = e₀.f ps[j] := by
          rw [List.getElem_map, List.getElem_take]
        exact hr.symm.trans (hget.symm.trans hl)
  obtain ⟨p₀, hp₀len, hp₀fst, hp₀her, he₀_ps⟩ := hp₀_ex
  obtain ⟨q, hqlen, hqtake, hqfst, hqher⟩ :=
    extend_hereditary_list.{u, v, w} w hwk (w.length - p₀.length) p₀ (by omega) hp₀fst hp₀her
  let qTake : ∀ (l : ℕ), 0 < l → l ≤ qs.length → HereditaryPlay k A B := fun l hpos hle ↦
    ⟨q.take l, fun hnil ↦ by
        have h := congrArg List.length hnil; simp only [List.length_take,
          List.length_nil] at h; omega,
      by rw [List.length_take]; omega, fun j hj ↦ by
        have := List.length_take_le l q
        convert hqher j (by omega) using 1 <;> exact funext fun t ↦ by simp [List.getElem_take]⟩
  let dFun : Q.A → (rCoalgebra (k := k) A B).A := fun x ↦ match hx : Q.a x with
    | Sum.inr c => Sum.inr c
    | Sum.inl u => Sum.inl (qTake u.1.length (List.length_pos_of_ne_nil u.2.1)
        (path_enum_word_spec hqsk hqmem hqord hx).2.1)
  have hd_qs : ∀ (j : ℕ) (hj : j < qs.length),
      dFun qs[j] = Sum.inl (qTake (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj)) := fun j hj ↦ by
    dsimp only [dFun]; split
    next _ hx => rw [hqord j hj] at hx; cases hx
    next u hx =>
      rw [hqord j hj] at hx; cases Sum.inl.inj hx
      exact congrArg Sum.inl (Subtype.ext (by simp [qTake, Nat.min_eq_left (Nat.succ_le_of_lt hj)]))
  have hd_inr : ∀ {x : Q.A} {c : L.withEqRel.Constants},
      Q.a x = Sum.inr ⟨c⟩ → dFun x = Sum.inr ⟨c⟩ := fun hx ↦ by
    dsimp only [dFun]; split
    next _ hx' => exact congrArg Sum.inr (Sum.inr.inj (hx'.symm.trans hx))
    next _ hx' => cases hx'.symm.trans hx
  have hdf_pt : ∀ x : Q.A, rFstFun (dFun x) = e₁.f x := fun x ↦ by
    cases hx : Q.a x with
    | inr c =>
      rcases c with ⟨c⟩; rw [hd_inr hx, EFCoalgebra.eq_const_of_a_inr Q hx, hom_const e₁.f c]; rfl
    | inl u =>
      obtain ⟨hlt, _, hget⟩ := path_enum_word_spec hqsk hqmem hqord hx
      rw [← hget, hd_qs (u.1.length - 1) hlt, he₁_qs (u.1.length - 1) hlt]
      exact congrArg Sum.inl (Subtype.ext (by
        change (q.take (u.1.length - 1 + 1)).map Prod.fst = w.take (u.1.length - 1 + 1)
        rw [List.map_take, hqfst]))
  let dHom : Q.A ⟶ (rCoalgebra (k := k) A B).A := Struc.ofHom
    { toFun := dFun
      map_fun' := fun {n} F x ↦ match n, F with
        | 0, c => by
          have hx0 : x = Fin.elim0 := funext fun i ↦ i.elim0
          subst hx0; exact hd_inr (EFCoalgebra.a_const Q c)
        | n + 1, F => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
      map_rel' := fun R_sym s hs ↦ ⟨fun i₁ i₂ p₁ p₂ hi₁ hi₂ ↦ by
        have hpre : ∀ (idx : Fin _) (p : HereditaryPlay k A B), dFun (s idx) = Sum.inl p →
            p.1 <+: q := fun idx p hp ↦ by
          dsimp only [dFun] at hp; split at hp
          · cases hp
          · cases Sum.inl.inj hp; exact List.take_prefix _ q
        exact list_prefix_or_prefix_of_prefixes (hpre i₁ p₁ hi₁) (hpre i₂ p₂ hi₂), by
          have hcomp : efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘
              rFstFun ∘ (dFun : Q.A → RCarr k A B) ∘ s =
            efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘ e₁.f ∘ s :=
              funext fun idx ↦ congrArg _ (hdf_pt (s idx))
          exact hcomp ▸ ((Struc.toHom e₁.f).map_rel R_sym s hs).2⟩ }
  have hd_coh : Q.a ≫ (efComonad L.withEqRel k).map dHom = dHom ≫ (rCoalgebra A B).a :=
    Struc.hom_ext fun x ↦ by
      cases hx : Q.a x with
      | inr c =>
        rcases c with ⟨c⟩
        change (efComonad L.withEqRel k).map dHom (Q.a x) = rMapFun (dFun x)
        rw [hx, hd_inr hx, efComonad_map_inr, rMapFun]; rfl
      | inl u =>
        obtain ⟨hidx, _, hget⟩ := path_enum_word_spec hqsk hqmem hqord hx; rw [← hget]
        change (efComonad L.withEqRel k).map dHom (Q.a qs[u.1.length - 1]) =
          rMapFun (dFun qs[u.1.length - 1])
        rw [hqord (u.1.length - 1) hidx, hd_qs (u.1.length - 1) hidx, efComonad_map_inl, rMapFun]
        apply congrArg Sum.inl; apply Subtype.ext; apply List.ext_getElem
        · have h1 : ((qs.take (u.1.length - 1 + 1)).map dHom).length = u.1.length - 1 + 1 := by
            simp [Nat.min_eq_left (show u.1.length - 1 + 1 ≤ qs.length by omega)]
          have h2 : (rCoalgList (qTake (u.1.length - 1 + 1) (Nat.succ_pos _)
              (Nat.succ_le_of_lt hidx))).length = u.1.length - 1 + 1 := by
            rw [rCoalgList_length]
            simp [qTake, Nat.min_eq_left (show u.1.length - 1 + 1 ≤ q.length by omega)]
          exact h1.trans h2.symm
        · intro t ht₁ _
          have ht : t < u.1.length - 1 + 1 := by
            simp only [List.length_map, List.length_take] at ht₁; omega
          simp only [List.getElem_map, List.getElem_take]
          change dFun (qs[t]'(by omega)) = (rCoalgList (qTake (u.1.length - 1 + 1) (Nat.succ_pos _)
            (Nat.succ_le_of_lt hidx)))[t]'(by rw [rCoalgList_length]; simp [qTake]; omega)
          rw [hd_qs t (by omega)]; simp only [rCoalgList, List.getElem_ofFn]
          exact congrArg Sum.inl (Subtype.ext (by
            simp [qTake, hpTake, List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt ht)]))
  refine ⟨{ f := dHom, h := hd_coh }, ?_, Comonad.Coalgebra.Hom.ext' _ _ _ _ (Struc.hom_ext hdf_pt)⟩
  apply Comonad.Coalgebra.Hom.ext'; apply Struc.hom_ext; intro x
  cases hx : P.a x with
  | inr c =>
    rcases c with ⟨c⟩; rw [EFCoalgebra.eq_const_of_a_inr P hx]
    change dHom (i.f (Structure.funMap (L := L.withEqRel) c Fin.elim0)) =
      e₀.f (Structure.funMap (L := L.withEqRel) c Fin.elim0)
    rw [hom_const i.f c, hom_const dHom c, hom_const e₀.f c]
  | inl u =>
    obtain ⟨hj, _, hget⟩ := path_enum_word_spec hpsk hpmem hpord hx; rw [← hget]
    obtain ⟨hqj, hi_eq⟩ := hi_ps (u.1.length - 1) hj
    obtain ⟨hpj, hpj_val, he0_eq⟩ := he₀_ps (u.1.length - 1) hj
    change dFun (i.f ps[u.1.length - 1]) = e₀.f ps[u.1.length - 1]
    rw [hi_eq, hd_qs (u.1.length - 1) hqj, he0_eq]
    apply congrArg Sum.inl; apply Subtype.ext; rw [hpj_val]
    change q.take (u.1.length - 1 + 1) = p₀.take (u.1.length - 1 + 1)
    rw [← hqtake, List.take_take, Nat.min_eq_left (by omega)]

end BisimBackwardCoalgebraHelpers

/-! ### 3. Main Characterization Theorems -/

/-- **Comonadic bisimulation characterization of `k`-round EF games**: over any relational
language with constants `L` and arbitrary `L`-structures `A, B` (finite or infinite),
`E_k`-bisimulation on the equality-relation expansions `A.withEqRel` and `B.withEqRel` is
equivalent to `k`-round Ehrenfeucht–Fraïssé equivalence `L.EFRoundEquiv k`. -/
theorem efComonad_withEqRel_bisim_iff_efRoundEquiv
    {L : Language.{u, v}} [L.IsRelationalWithConstants] (k : ℕ) (A B : Struc.{max u w} L) :
    EFCoalgebra.Bisim L.withEqRel k A.withEqRel B.withEqRel ↔
      L.EFRoundEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) := by
  constructor
  · rintro ⟨R, f, g, hfe, hfo, hge, hgo⟩
    let S0 : Set R.A := {x | ¬ EFCoalgebra.IsNonConst R x}
    have hconst0 : ∀ c : L.withEqRel.Constants,
        Structure.funMap (L := L.withEqRel) c Fin.elim0 ∈ S0 :=
      fun c ↦ (EFCoalgebra.not_isNonConst_iff_exists_const R _).mpr ⟨c, rfl⟩
    have hdown0 : ∀ x y : R.A, EFCoalgebra.Le R x y → y ∈ S0 → x ∈ S0 := fun _ _ hxy hy ↦
      False.elim (hy (EFCoalgebra.isNonConst_right_of_le hxy))
    let P0 := EFCoalgebra.subCoalgebra R S0 hconst0 hdown0
    let e0 : P0 ⟶ R := EFCoalgebra.subCoalgebraIncl R S0 hconst0 hdown0
    have he0 := EFCoalgebra.efCoalgebraEmbedding_subCoalgebraIncl R S0 hconst0 hdown0
    have hnoNC : ∀ z : P0.A, ¬ EFCoalgebra.IsNonConst P0 z := fun z hz ↦
      z.2 ((EFCoalgebra.hom_isNonConst_iff e0 z).mpr hz)
    have hP0 : EFCoalgebra.IsPath P0 :=
      (EFCoalgebra.isPath_iff_total P0).mpr fun x _ hx ↦ False.elim (hnoNC x hx)
    have hres := efRoundEquiv_of_bisim_aux hfe hfo hge hgo k 0 (Nat.zero_add k) P0 hP0 e0 he0
      [] rfl (fun z ↦ ⟨fun h ↦ False.elim (hnoNC z h), fun h ↦ by cases h⟩)
      (fun _ hj ↦ by simp at hj)
    rwa [show (fun j : Fin 0 ↦ cofreeCounitBase A ((e0 ≫ f).f ([][j.1]'(by omega)))) = Fin.elim0
        from funext fun i ↦ i.elim0,
      show (fun j : Fin 0 ↦ cofreeCounitBase B ((e0 ≫ g).f ([][j.1]'(by omega)))) = Fin.elim0
        from funext fun i ↦ i.elim0] at hres
  · intro hEF
    let R := rCoalgebra (k := k) A B; let iso := rSwapIso hEF
    let E := (surjectiveHom.{u, v, max u w} L.withEqRel).inverseImage
      (efComonad.{u, v, w} L.withEqRel k).forget
    let M := efCoalgebraEmbedding.{u, v, w} L.withEqRel k
    have : PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization E M :=
      isProperFactorizationSystem_efCoalgebra.{u, v, w} L.withEqRel k
    have := MorphismProperty.IsOrthogonalFactorization.respectsIso_right E M
    exact ⟨R, rProjFst A B, iso.hom ≫ rProjFst B A, rProjFst_pathwiseEmbedding A B,
      rProjFst_open hEF,
      (MorphismProperty.IsPathwiseEmbedding.of_isIso iso.hom).comp (rProjFst_pathwiseEmbedding B A),
      (MorphismProperty.IsOpenMorphism.of_isIso _ _ iso.hom).comp (E := E) (rProjFst_open hEF.symm)⟩

/-- **Finite-signature `FO_k` characterization via `E_k`-bisimulation**: over any finite
relational signature with constants and arbitrary structures `A, B`, quantifier-rank-`k`
first-order equivalence coincides with `EFCoalgebra.Bisim L.withEqRel k A.withEqRel B.withEqRel`. -/
theorem boundedRankEquiv_iff_efComonad_withEqRel_bisim_of_finite_signature
    {L : Language.{u, v}} [L.IsRelationalWithConstants] [Finite (Σ l, L.Relations l)]
    [Finite L.Constants] (k : ℕ) (A B : Struc.{max u w} L) :
    L.BoundedRankEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      EFCoalgebra.Bisim L.withEqRel k A.withEqRel B.withEqRel :=
  (boundedRankEquiv_iff_efRoundEquiv_of_finite_signature
    (IsRelationalWithConstants.isEmpty_functions_succ (L := L))).trans
    (efComonad_withEqRel_bisim_iff_efRoundEquiv k A B).symm

/-- **Finite-structure `FO_k` characterization via `E_k`-bisimulation**: over any relational
language with constants (possibly infinite) and finite structures `A, B`, quantifier-rank-`k`
first-order equivalence coincides with `EFCoalgebra.Bisim L.withEqRel k A.withEqRel B.withEqRel`. -/
theorem boundedRankEquiv_iff_efComonad_withEqRel_bisim_of_finite
    {L : Language.{u, v}} [L.IsRelationalWithConstants] (k : ℕ) (A B : Struc.{max u w} L)
    [Finite A.carrier] [Finite B.carrier] :
    L.BoundedRankEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      EFCoalgebra.Bisim L.withEqRel k A.withEqRel B.withEqRel :=
  (boundedRankEquiv_iff_efRoundEquiv_of_finite
    (IsRelationalWithConstants.isEmpty_functions_succ (L := L))).trans
    (efComonad_withEqRel_bisim_iff_efRoundEquiv k A B).symm

/-! ### 4. Concrete Non-Degenerate Witnesses -/

/-- Positive witness: over `Language.empty.withEqRel`, `Fin 2` and `Fin 3` are `E_1`-bisimilar. -/
theorem finTwo_finThree_efComonad_bisim_one :
    EFCoalgebra.Bisim Language.empty.withEqRel 1
      (@Struc.of Language.empty (Fin 2) Language.emptyStructure).withEqRel
      (@Struc.of Language.empty (Fin 3) Language.emptyStructure).withEqRel :=
  (efComonad_withEqRel_bisim_iff_efRoundEquiv 1
    (@Struc.of Language.empty (Fin 2) Language.emptyStructure)
    (@Struc.of Language.empty (Fin 3) Language.emptyStructure)).mpr finTwo_efRoundEquiv_one_finThree

/-- Negative witness: over `Language.empty.withEqRel`, `Fin 1` and `Fin 2` are not `E_2`-bisim. -/
theorem not_finOne_finTwo_efComonad_bisim_two :
    ¬ EFCoalgebra.Bisim Language.empty.withEqRel 2
      (@Struc.of Language.empty (Fin 1) Language.emptyStructure).withEqRel
      (@Struc.of Language.empty (Fin 2) Language.emptyStructure).withEqRel := by
  intro h
  have hEF := (efComonad_withEqRel_bisim_iff_efRoundEquiv 2
    (@Struc.of Language.empty (Fin 1) Language.emptyStructure)
    (@Struc.of Language.empty (Fin 2) Language.emptyStructure)).mp h
  rw [efRoundEquiv_succ] at hEF; obtain ⟨_, h1⟩ := hEF.2.2 (0 : Fin 2)
  rw [efRoundEquiv_succ] at h1; obtain ⟨_, h2⟩ := h1.2.2 (1 : Fin 2); rw [efRoundEquiv_zero] at h2
  have h01 := (h2.2 (Sum.inl 0) (Sum.inl 1)).mp (Subsingleton.elim (α := Fin 1) _ _)
  let s : Fin 2 → Fin 2 := Fin.snoc (α := fun _ ↦ Fin 2)
    (Fin.snoc (α := fun _ ↦ Fin 2) (Fin.elim0 : Fin 0 → Fin 2) 0) 1
  exact absurd (show s 0 = s 1 from h01) (by decide)
end FirstOrder.Language
