module

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import Mathlib.Logic.Relation
public import Mathlib.Order.Extension.Linear

import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import PaperLib.Order.Dimension.SchnyderShelling.RotationLift
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Linear-Order Pullbacks, Acyclicity Lifting, and Near-Triangulation Shelling Geometry

Provides order-theoretic and planar-map shelling geometry helpers in
`namespace PaperLib.Order.Dimension` under standard Lean axioms:

* `isLinearOrder_comap`, `isLinearOrder_of_lt_map`: linear-order pullbacks along injections.
* `irrefl_transGen_no_in`, `irrefl_transGen_no_out`: acyclicity lifting across a sink/source
  vertex.
* `card_three_geom`: outer-cycle structure of a `2`-connected planar map on `3` vertices.
* `DeleteVertexShellGeom`, `exists_deleteVertexShellGeom`: full outer-cycle and fan-neighborhood
  geometry around the predecessor outer vertex `v₂ = (M.facePerm⁻¹ d_out).fst`.
-/

public section

namespace PaperLib.Order.Dimension

open SimpleGraph Equiv Equiv.Perm

/-- Pulls back a linear order `R` along an injective function `f : α → β`. -/
theorem isLinearOrder_comap {α β : Type*} {R : β → β → Prop} (hR : IsLinearOrder β R)
    (f : α → β) (hf : Function.Injective f) :
    IsLinearOrder α (fun x y ↦ R (f x) (f y)) where
  refl _ := hR.refl _
  trans _ _ _ h1 h2 := hR.trans _ _ _ h1 h2
  antisymm _ _ h1 h2 := hf (hR.antisymm _ _ h1 h2)
  total x y := hR.total (f x) (f y)

/-- Pulls back `(· ≤ ·)` on `ℕ` along an injective map `f : V → ℕ`. -/
theorem isLinearOrder_of_lt_map {V : Type*} (f : V → ℕ) (hf : Function.Injective f) :
    IsLinearOrder V (fun u v ↦ f u ≤ f v) :=
  isLinearOrder_comap
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ le_trans
      antisymm := fun _ _ ↦ le_antisymm
      total := le_total }
    f hf

/-- Lifts acyclicity of `Relation.TransGen` from `{x // x ≠ v₀}` to `V` when `v₀` has no incoming
edges. -/
theorem irrefl_transGen_no_in {V : Type*} {r : V → V → Prop} {v₀ : V}
    {r₀ : ({x : V // x ≠ v₀}) → ({x : V // x ≠ v₀}) → Prop}
    (hno : ∀ a, ¬ r a v₀)
    (hsub : ∀ a b (ha : a ≠ v₀) (hb : b ≠ v₀), r a b → r₀ ⟨a, ha⟩ ⟨b, hb⟩)
    (hirr : Std.Irrefl (Relation.TransGen r₀)) : Std.Irrefl (Relation.TransGen r) := by
  refine ⟨fun x h ↦ ?_⟩
  have hne_end : ∀ {a b}, Relation.TransGen r a b → b ≠ v₀ := fun ht ↦ by
    obtain ⟨c, _, hcb⟩ := Relation.TransGen.tail'_iff.mp ht
    exact fun heq ↦ hno c (heq ▸ hcb)
  have hx : x ≠ v₀ := hne_end h
  have hmap : ∀ {a b}, Relation.TransGen r a b → ∀ (ha : a ≠ v₀) (hb : b ≠ v₀),
      Relation.TransGen r₀ ⟨a, ha⟩ ⟨b, hb⟩ := fun ht ↦ by
    induction ht with
    | single hab => intro ha hb; exact .single (hsub _ _ ha hb hab)
    | tail _ hbc ih =>
      intro ha hc; have hb := hne_end ‹_›
      exact .tail (ih ha hb) (hsub _ _ hb hc hbc)
  exact hirr.irrefl ⟨x, hx⟩ (hmap h hx hx)

private lemma transGen_flip {V : Type*} {r : V → V → Prop} {a b : V}
    (h : Relation.TransGen r a b) : Relation.TransGen (fun x y ↦ r y x) b a := by
  induction h with
  | single hab => exact .single hab
  | tail _ hbc ih => exact Relation.TransGen.head hbc ih

/-- Lifts acyclicity of `Relation.TransGen` from `{x // x ≠ v₀}` to `V` when `v₀` has no outgoing
edges. -/
theorem irrefl_transGen_no_out {V : Type*} {r : V → V → Prop} {v₀ : V}
    {r₀ : ({x : V // x ≠ v₀}) → ({x : V // x ≠ v₀}) → Prop}
    (hno : ∀ b, ¬ r v₀ b)
    (hsub : ∀ a b (ha : a ≠ v₀) (hb : b ≠ v₀), r a b → r₀ ⟨a, ha⟩ ⟨b, hb⟩)
    (hirr : Std.Irrefl (Relation.TransGen r₀)) : Std.Irrefl (Relation.TransGen r) := by
  have hirr_flip : Std.Irrefl (Relation.TransGen (fun x y ↦ r₀ y x)) :=
    ⟨fun x h ↦ hirr.irrefl x (transGen_flip h)⟩
  have hmain := irrefl_transGen_no_in (r := fun x y ↦ r y x) (v₀ := v₀) hno
    (fun a b ha hb hab ↦ hsub b a hb ha hab) hirr_flip
  exact ⟨fun x h ↦ hmain.irrefl x (transGen_flip h)⟩

/-- Outer-face and adjacency geometry of a `2`-connected planar map on `3` vertices. -/
theorem card_three_geom {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : Nat.card V = 3) (M : PlanarMap G) (d_out : G.Dart) :
    let d₁ := M.facePerm d_out
    let d₂ := (M.facePerm ^ 2) d_out
    let v₀ := d_out.fst
    let v₁ := d_out.snd
    let v₂ := d₂.fst
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
    (∀ z : V, z = v₀ ∨ z = v₁ ∨ z = v₂) ∧
    G.Adj v₂ v₀ ∧ G.Adj v₂ v₁ ∧
    (∀ z : V, onOuter M d_out z) ∧
    (d₁.fst = v₁ ∧ d₁.snd = v₂) ∧
    (d₂.fst = v₂ ∧ d₂.snd = v₀) ∧
    (∀ d : G.Dart, M.SameFace d_out d → d = d_out ∨ d = d₁ ∨ d = d₂) := by
  classical
  let _ := Fintype.ofFinite V
  have hfc : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨m, _, hper, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d_out
  have hm_eq : m = 3 := by
    have := Fintype.card_le_of_injective _ hc_inj; rw [Fintype.card_fin, hfc] at this; omega
  subst hm_eq
  let d₁ := M.facePerm d_out
  let d₂ := (M.facePerm ^ 2) d_out
  let v₀ := d_out.fst
  let v₁ := d_out.snd
  have hv₀₁ : v₀ ≠ v₁ := d_out.adj.ne
  have hv₁_eq : d₁.fst = v₁ := M.facePerm_fst d_out
  let v₂ := d₂.fst
  have hv₀₂ : v₀ ≠ v₂ := fun h ↦
    absurd (hc_inj (by simpa [v₀, v₂, d₂] using h) : (0 : Fin 3) = 2) (by decide)
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦
    absurd (hc_inj (by
      change ((M.facePerm ^ 1) d_out).fst = ((M.facePerm ^ 2) d_out).fst
      simpa [d₁, d₂, v₂, hv₁_eq] using hv₁_eq.trans h) : (1 : Fin 3) = 2) (by decide)
  have hall3 : ∀ z : V, z = v₀ ∨ z = v₁ ∨ z = v₂ := fun z ↦ by
    have hu : ({v₀, v₁, v₂} : Finset V) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hfc]
      · simp [hv₁₂]
      · simp [hv₀₁, hv₀₂])
    have hz : z ∈ ({v₀, v₁, v₂} : Finset V) := by rw [hu]; exact Finset.mem_univ z
    simpa using hz
  have hfp2 : M.facePerm d₂ = d_out := by
    simpa [d₂, show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Perm.mul_apply] using hper
  have hfp1 : M.facePerm d₁ = d₂ := by
    change M.facePerm (M.facePerm d_out) = (M.facePerm ^ 2) d_out; rw [pow_two, Perm.mul_apply]
  have hd2_snd : d₂.snd = v₀ := by rw [← M.facePerm_fst d₂, hfp2]
  have hd1_snd : d₁.snd = v₂ := by rw [← M.facePerm_fst d₁, hfp1]
  have hadj20 : G.Adj v₂ v₀ := hd2_snd ▸ d₂.adj
  have hadj21 : G.Adj v₂ v₁ := (hv₁_eq ▸ hd1_snd ▸ d₁.adj).symm
  refine ⟨hv₀₁, hv₀₂, hv₁₂, hall3, hadj20, hadj21, fun z ↦ ?_, ⟨hv₁_eq, hd1_snd⟩,
      ⟨rfl, hd2_snd⟩, fun d hd ↦ ?_⟩
  · rcases hall3 z with rfl | rfl | rfl
    · exact onOuter_fst M d_out
    · exact onOuter_snd M d_out
    · exact ⟨d₂, ⟨2, rfl⟩, rfl⟩
  · obtain ⟨⟨j, hj⟩, rfl⟩ := (hsame d).mp hd
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by simp))

/-- Bundled outer-face and fan-neighborhood geometry around the predecessor outer vertex
`v₂ = (M.facePerm⁻¹ d_out).fst` for a `2`-connected planar near-triangulation with chordless
outer face. -/
structure DeleteVertexShellGeom {V : Type*} {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) where
  /-- Length of the outer face cycle containing `d_out`. -/
  m : ℕ
  /-- Degree (rotation cycle length) of `v₂ = (M.facePerm⁻¹ d_out).fst`. -/
  deg : ℕ
  hm3 : 3 ≤ m
  hdeg_pos : 0 < deg
  hdeg_ge2 : 2 ≤ deg
  hper : (M.facePerm ^ m) d_out = d_out
  hc_inj : Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.1) d_out).fst)
  hsame : ∀ d : G.Dart, M.SameFace d_out d ↔ ∃ i : Fin m, (M.facePerm ^ i.1) d_out = d
  hd_prev_eq : (M.facePerm ^ (m - 1)) d_out = M.facePerm⁻¹ d_out
  hfp_prev2 : M.facePerm ((M.facePerm ^ (m - 2)) d_out) = M.facePerm⁻¹ d_out
  hfp_prev : M.facePerm (M.facePerm⁻¹ d_out) = d_out
  hv₀₁ : d_out.fst ≠ d_out.snd
  hv₀₂ : d_out.fst ≠ (M.facePerm⁻¹ d_out).fst
  hv₁₂ : d_out.snd ≠ (M.facePerm⁻¹ d_out).fst
  hv₃₂ : ((M.facePerm ^ (m - 2)) d_out).fst ≠ (M.facePerm⁻¹ d_out).fst
  hv₃₀ : ((M.facePerm ^ (m - 2)) d_out).fst ≠ d_out.fst
  hadj20 : G.Adj (M.facePerm⁻¹ d_out).fst d_out.fst
  hadj23 : G.Adj (M.facePerm⁻¹ d_out).fst ((M.facePerm ^ (m - 2)) d_out).fst
  hrot_per : (M.rot ^ deg) (M.facePerm⁻¹ d_out) = M.facePerm⁻¹ d_out
  hrot_min : ∀ k : ℕ, 0 < k → k < deg → (M.rot ^ k) (M.facePerm⁻¹ d_out) ≠ M.facePerm⁻¹ d_out
  hrot_inj : ∀ i j : ℕ, i < deg → j < deg →
    (M.rot ^ i) (M.facePerm⁻¹ d_out) = (M.rot ^ j) (M.facePerm⁻¹ d_out) → i = j
  hrot_surj : ∀ e : G.Dart, e.fst = (M.facePerm⁻¹ d_out).fst →
    ∃ i < deg, (M.rot ^ i) (M.facePerm⁻¹ d_out) = e
  hrot_last : (M.rot ^ (deg - 1)) (M.facePerm⁻¹ d_out) = ((M.facePerm ^ (m - 2)) d_out).symm
  hrot_fst : ∀ k : ℕ, ((M.rot ^ k) (M.facePerm⁻¹ d_out)).fst = (M.facePerm⁻¹ d_out).fst
  hw_adj : ∀ i : ℕ, G.Adj (M.facePerm⁻¹ d_out).fst ((M.rot ^ i) (M.facePerm⁻¹ d_out)).snd
  hw_ne2 : ∀ i : ℕ, ((M.rot ^ i) (M.facePerm⁻¹ d_out)).snd ≠ (M.facePerm⁻¹ d_out).fst
  hw0 : ((M.rot ^ 0) (M.facePerm⁻¹ d_out)).snd = d_out.fst
  hw_last : ((M.rot ^ (deg - 1)) (M.facePerm⁻¹ d_out)).snd = ((M.facePerm ^ (m - 2)) d_out).fst
  hw_inj : ∀ i j : ℕ, i < deg → j < deg →
    ((M.rot ^ i) (M.facePerm⁻¹ d_out)).snd = ((M.rot ^ j) (M.facePerm⁻¹ d_out)).snd → i = j
  hw_not_outer : ∀ i : ℕ, 0 < i → i + 1 < deg →
    ¬ onOuter M d_out ((M.rot ^ i) (M.facePerm⁻¹ d_out)).snd
  hstep_adj2 : ∀ x, x ≠ (M.facePerm⁻¹ d_out).fst → G.Adj (M.facePerm⁻¹ d_out).fst x →
    x = d_out.fst ∨ x = ((M.facePerm ^ (m - 2)) d_out).fst ∨ ¬ onOuter M d_out x
  hg_dart : ∀ i : ℕ, i + 1 < deg →
    let g := M.facePerm ((M.rot ^ (i + 1)) (M.facePerm⁻¹ d_out))
    g.fst = ((M.rot ^ (i + 1)) (M.facePerm⁻¹ d_out)).snd ∧
    g.snd = ((M.rot ^ i) (M.facePerm⁻¹ d_out)).snd
  hrot_ei_symm_succ : ∀ i : ℕ, 0 < i → i < deg →
    let g := M.facePerm ((M.rot ^ i) (M.facePerm⁻¹ d_out))
    M.rot ((M.rot ^ i) (M.facePerm⁻¹ d_out)).symm = g ∧
    g.fst = ((M.rot ^ i) (M.facePerm⁻¹ d_out)).snd ∧
    g.snd = ((M.rot ^ (i - 1)) (M.facePerm⁻¹ d_out)).snd

/-- Constructs `DeleteVertexShellGeom` for a `2`-connected planar near-triangulation with chordless
outer face. -/
theorem exists_deleteVertexShellGeom {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d)
    (hnochord : ∀ a b : G.Dart, M.SameFace d_out a → M.SameFace d_out b →
      ∀ e : G.Dart, e.fst = a.fst → e.snd = b.fst →
        M.SameFace d_out e ∨ M.SameFace d_out e.symm) :
    Nonempty (DeleteVertexShellGeom M d_out) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let d_prev := M.facePerm⁻¹ d_out
  let v₂ := d_prev.fst
  obtain ⟨m, hm3, hper, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d_out
  have hd_prev_eq : (M.facePerm ^ (m - 1)) d_out = d_prev := by
    apply M.facePerm.injective
    rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega, hper]
    exact (Equiv.apply_symm_apply M.facePerm d_out).symm
  let d_prev2 := (M.facePerm ^ (m - 2)) d_out
  have hfp_prev2 : M.facePerm d_prev2 = d_prev := by
    dsimp only [d_prev2]
    rw [← hd_prev_eq, ← Perm.mul_apply, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hfp_prev : M.facePerm d_prev = d_out := Equiv.apply_symm_apply M.facePerm d_out
  let v₀ := d_out.fst; let v₁ := d_out.snd; let v₃ := d_prev2.fst
  have hv₀₁ : v₀ ≠ v₁ := d_out.adj.ne
  have hv₀₂ : v₀ ≠ v₂ := fun h ↦ by
    have hEq : (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      hc_inj (by simpa [v₀, v₂, ← hd_prev_eq] using h)
    have : (0 : ℕ) = m - 1 := congrArg Fin.val hEq
    omega
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ by
    have h1 : (M.facePerm d_out).fst = v₁ := M.facePerm_fst d_out
    have : (1 : ℕ) = m - 1 := congrArg Fin.val
      (hc_inj (by simpa [v₂, ← hd_prev_eq, h1] using h1.trans h) :
        (⟨1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩)
    omega
  have hv₃₂ : v₃ ≠ v₂ := by
    have hEq : d_prev2.snd = v₂ := by rw [← M.facePerm_fst d_prev2, hfp_prev2]
    exact hEq ▸ d_prev2.adj.ne
  have hv₃₀ : v₃ ≠ v₀ := fun h ↦ by
    have : m - 2 = 0 := congrArg Fin.val
      (hc_inj (by simpa [v₃, v₀] using h) : (⟨m - 2, by omega⟩ : Fin m) = ⟨0, by omega⟩)
    omega
  have hd_prev_snd : d_prev.snd = v₀ := by rw [← M.facePerm_fst d_prev, hfp_prev]
  have hd_prev2_snd : d_prev2.snd = v₂ := by rw [← M.facePerm_fst d_prev2, hfp_prev2]
  have hadj20 : G.Adj v₂ v₀ := hd_prev_snd ▸ d_prev.adj
  have hadj23 : G.Adj v₂ v₃ := (hd_prev2_snd ▸ d_prev2.adj).symm
  have hrot_dprev2 : M.rot d_prev2.symm = d_prev := by
    have hf : M.facePerm d_prev2 = M.rot d_prev2.symm := by
      rw [PlanarMap.facePerm_def, Perm.mul_apply]; rfl
    rw [← hf, hfp_prev2]
  obtain ⟨deg, hdeg_pos, hrot_per, hrot_min, hrot_surj⟩ := exists_minimalPeriod_rot M d_prev
  have hrot_inj : ∀ i j : ℕ, i < deg → j < deg →
      (M.rot ^ i) d_prev = (M.rot ^ j) d_prev → i = j := fun i j hi hj heq ↦
    pow_inj_of_minimalPeriod hi hj hrot_min heq
  have hdeg_ge2 : 2 ≤ deg := by
    by_contra hlt; have hd1 : deg = 1 := by omega
    have hfix : M.rot d_prev = d_prev := by simpa [hd1] using hrot_per
    have hEq : d_prev2.symm = d_prev := M.rot.injective (hrot_dprev2.trans hfix.symm)
    have : v₃ = v₀ := (congrArg (fun d : G.Dart ↦ d.snd) hEq).trans hd_prev_snd
    exact hv₃₀ this
  have hrot_last : (M.rot ^ (deg - 1)) d_prev = d_prev2.symm := by
    apply M.rot.injective
    rw [← Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hrot_per, hrot_dprev2]
  have hrot_fst : ∀ k : ℕ, ((M.rot ^ k) d_prev).fst = v₂ := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  let w : ℕ → V := fun i ↦ ((M.rot ^ i) d_prev).snd
  have hw_adj : ∀ i : ℕ, G.Adj v₂ (w i) := fun i ↦ hrot_fst i ▸ ((M.rot ^ i) d_prev).adj
  have hw0 : w 0 = v₀ := by
    dsimp only [w]; rw [pow_zero, Perm.one_apply, hd_prev_snd]
  have hw_last : w (deg - 1) = v₃ := by dsimp only [w]; rw [hrot_last]; rfl
  have hw_inj : ∀ i j : ℕ, i < deg → j < deg → w i = w j → i = j := fun i j hi hj h ↦
    hrot_inj i j hi hj
      (SimpleGraph.Dart.ext _ _ (Prod.ext ((hrot_fst i).trans (hrot_fst j).symm) h))
  have hstep_adj2 : ∀ x, x ≠ v₂ → G.Adj v₂ x → x = v₀ ∨ x = v₃ ∨ ¬ onOuter M d_out x := by
    intro x _ hadjx
    by_cases hx0 : x = v₀; · exact Or.inl hx0
    by_cases hx3 : x = v₃; · exact Or.inr (Or.inl hx3)
    exact Or.inr (Or.inr fun ⟨b, hb_sf, hb_fst⟩ ↦ by
      have hdprev_sf : M.SameFace d_out d_prev :=
        ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast, hd_prev_eq]⟩
      let e : G.Dart := ⟨(v₂, x), hadjx⟩
      rcases hnochord d_prev b hdprev_sf hb_sf e rfl hb_fst.symm with hs1 | hs2
      · have hEq := M.eq_of_sameFace_of_fst_eq h2 (hdprev_sf.symm.trans hs1) rfl
        exact hx0 ((congrArg (fun d : G.Dart ↦ d.snd) hEq.symm).trans hd_prev_snd)
      · have hfp_sf : M.SameFace d_out (M.facePerm e.symm) := hs2.trans ⟨1, by simp⟩
        have hEq := M.eq_of_sameFace_of_fst_eq h2 (hfp_sf.symm.trans hdprev_sf)
          (by rw [M.facePerm_fst]; rfl)
        exact hx3 (congrArg (fun d : G.Dart ↦ d.fst)
          (M.facePerm.injective (hEq.trans hfp_prev2.symm))))
  have hw_not_outer : ∀ i : ℕ, 0 < i → i + 1 < deg → ¬ onOuter M d_out (w i) := by
    intro i hi0 hi1 hout
    rcases hstep_adj2 (w i) (hw_adj i).ne' (hw_adj i) with h0 | h3 | hno
    · exact absurd (hw_inj i 0 (by omega) hdeg_pos (h0.trans hw0.symm)) (by omega)
    · exact absurd (hw_inj i (deg - 1) (by omega) (by omega) (h3.trans hw_last.symm)) (by omega)
    · exact hno hout
  have hg_dart : ∀ i : ℕ, i + 1 < deg →
      let g := M.facePerm ((M.rot ^ (i + 1)) d_prev)
      g.fst = w (i + 1) ∧ g.snd = w i := fun i hi ↦ by
    intro g
    set ei := (M.rot ^ i) d_prev
    have hnot_out : ¬ M.SameFace ei.symm d_out := fun hsf ↦ by
      have hfp_sf : M.SameFace d_out (M.facePerm ei.symm) := hsf.symm.trans ⟨1, by simp⟩
      have hfp_eq : M.facePerm ei.symm = d_prev := M.eq_of_sameFace_of_fst_eq h2
        (hfp_sf.symm.trans ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast, hd_prev_eq]⟩)
        (by rw [M.facePerm_fst]; exact hrot_fst i)
      have hei : ei = d_prev2.symm := by
        have hs : ei.symm = d_prev2 := M.facePerm.injective (hfp_eq.trans hfp_prev2.symm)
        rw [← hs]; rfl
      have hEq := hrot_inj i (deg - 1) (by omega) (by omega) (hei.trans hrot_last.symm)
      omega
    have hfp1 : M.facePerm ei.symm = (M.rot ^ (i + 1)) d_prev := by
      rw [PlanarMap.facePerm_def, Perm.mul_apply, pow_succ', Perm.mul_apply]; rfl
    refine ⟨M.facePerm_fst _, ?_⟩
    rw [← M.facePerm_fst g]
    have h3 : M.facePerm g = (M.facePerm ^ 3) ei.symm := by
      dsimp only [g]; rw [← hfp1, show (M.facePerm ^ 3) ei.symm =
        M.facePerm (M.facePerm (M.facePerm ei.symm)) by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply]]
    rw [h3, htri ei.symm hnot_out]; rfl
  exact ⟨{
    m := m, deg := deg, hm3 := hm3, hdeg_pos := hdeg_pos, hdeg_ge2 := hdeg_ge2,
    hper := hper, hc_inj := hc_inj, hsame := hsame, hd_prev_eq := hd_prev_eq,
    hfp_prev2 := hfp_prev2, hfp_prev := hfp_prev, hv₀₁ := hv₀₁, hv₀₂ := hv₀₂,
    hv₁₂ := hv₁₂, hv₃₂ := hv₃₂, hv₃₀ := hv₃₀, hadj20 := hadj20, hadj23 := hadj23,
    hrot_per := hrot_per, hrot_min := hrot_min, hrot_inj := hrot_inj,
    hrot_surj := hrot_surj, hrot_last := hrot_last, hrot_fst := hrot_fst,
    hw_adj := hw_adj, hw_ne2 := fun i ↦ (hw_adj i).ne', hw0 := hw0,
    hw_last := hw_last, hw_inj := hw_inj, hw_not_outer := hw_not_outer,
    hstep_adj2 := hstep_adj2, hg_dart := hg_dart,
    hrot_ei_symm_succ := fun i hi0 hi ↦ by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      subst hj
      exact ⟨rfl, hg_dart j hi⟩ }⟩

end PaperLib.Order.Dimension
