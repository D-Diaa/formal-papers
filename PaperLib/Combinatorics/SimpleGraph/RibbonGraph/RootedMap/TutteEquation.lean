module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Field

/-!
# Multi-Marked-Face Maps, Edge-Deletion Splicing, and Cycle-Splice Lemmas

This module develops combinatorial infrastructure for root-edge deletion on canonical labeled
dart rotations `σ : Perm (Fin (2 * n))`: labeled orientable maps with additional marked faces,
their normalized rational counts, the permutation-splicing bijection for deleting edge `0`, and
cycle-splitting/merging lemmas for multiplying a permutation by a transposition.

## Main definitions

* `PaperLib.RootedMap.LabeledMarkedMap`: labeled cellular genus-`g` dart rotations on
  `Fin (2 * n)` (`n > 0`) equipped with marked darts on `S : Finset ℕ` pairwise distinct faces
  distinct from the root face `faceOf 0`, with prescribed face degrees `d₀` and `ds`.
* `PaperLib.RootedMap.markedMapCount`: the normalized rational count
  `T_g^{(1 + |S|)}(n; d₀, ds) = |LabeledMarkedMap| / (2^(n - 1) (n - 1)!)` (with the edgeless
  base case `T_0^{(1)}(0; 0) = 1`).
* `PaperLib.RootedMap.psiSpliceEquiv`: the splice bijection factoring every
  `ψ : Perm (Fin (2 * (n + 1)))` uniquely as `swap 0 w * swap 1 v * extendPerm n ρ`.

## Main results

* `PaperLib.RootedMap.sum_markedMapCount_empty`: summing `markedMapCount g n ∅ d₀ ds` over
  `d₀ ≤ 2 * n` recovers `(rootedOrientableMapCount g n : ℚ)`.
* `PaperLib.RootedMap.deleteEdgeIsoDartRibbonGraph`: deleting edge `0` from the spliced ribbon
  graph `dartRibbonGraph (n + 1) (sigmaOfPsi n (psiSpliceEquiv n (w, v, dartFacePerm n τ)))`
  yields a ribbon graph isomorphic to `dartRibbonGraph n τ`.
* `PaperLib.RootedMap.sameCycle_swap_mul_of_fix`,
  `PaperLib.RootedMap.sameCycle_mul_swap_of_not_sameCycle`, and
  `PaperLib.RootedMap.sameCycle_mul_swap_of_sameCycle`: exact cycle-insertion, cycle-merging,
  and cycle-splitting characterizations for multiplying a permutation by a transposition.
-/

public section

namespace PaperLib.RootedMap

open Equiv TauCeti
open scoped Nat

/-! ### 1. Labeled Multi-Marked-Face Maps and Normalized Counts -/

section MarkedMaps

/-- A labeled cellular genus-`g` map on `n ≥ 1` edges with root face of degree `d₀` and additional
marked darts on `S : Finset ℕ` pairwise distinct faces (all distinct from the root face) with
prescribed degrees `ds i`. -/
@[ext]
structure LabeledMarkedMap (g n : ℕ) (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) : Type where
  /-- Dart rotation permutation on `Fin (2 * n)`. -/
  rot : Perm (Fin (2 * n))
  /-- Marked darts for the additional distinguished faces indexed by `S`. -/
  marks : S → Fin (2 * n)
  /-- Cellular genus-`g` condition on `rot`. -/
  isCellular : IsCellularDartRotation g n rot
  /-- Root face degree equals `d₀`. -/
  rootFaceDegree :
    (dartRibbonGraph n rot).faceDegree ((dartRibbonGraph n rot).faceOf ⟨0, by omega⟩) = d₀
  /-- Marked faces are distinct from the root face. -/
  marks_ne_root : ∀ i : S,
    (dartRibbonGraph n rot).faceOf (marks i) ≠ (dartRibbonGraph n rot).faceOf ⟨0, by omega⟩
  /-- Marked faces are pairwise distinct. -/
  marks_inj : ∀ i j : S,
    (dartRibbonGraph n rot).faceOf (marks i) = (dartRibbonGraph n rot).faceOf (marks j) → i = j
  /-- Marked face degrees match `ds`. -/
  marks_degree : ∀ i : S,
    (dartRibbonGraph n rot).faceDegree ((dartRibbonGraph n rot).faceOf (marks i)) = ds i.1

noncomputable instance instFiniteLabeledMarkedMap (g n : ℕ) (hn : 0 < n) (S : Finset ℕ)
    (d₀ : ℕ) (ds : ℕ → ℕ) : Finite (LabeledMarkedMap g n hn S d₀ ds) :=
  Finite.of_injective (fun x ↦ (x.rot, x.marks)) (fun a b h ↦ by
    simp only [Prod.mk.injEq] at h
    exact LabeledMarkedMap.ext h.1 h.2)

/-- Normalized rational count `T_g^{(1 + |S|)}(n; d₀, ds)` of rooted orientable maps of genus `g`
with `n` edges, root face degree `d₀`, and `S`-indexed additional marked faces of degrees `ds`. -/
noncomputable def markedMapCount (g n : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) : ℚ :=
  if h : n = 0 then
    if g = 0 ∧ S = ∅ ∧ d₀ = 0 then 1 else 0
  else
    (Nat.card (LabeledMarkedMap g n (Nat.pos_of_ne_zero h) S d₀ ds) : ℚ) /
      ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ)

theorem markedMapCount_zero (g : ℕ) (S : Finset ℕ) (d₀ : ℕ) (ds : ℕ → ℕ) :
    markedMapCount g 0 S d₀ ds = if g = 0 ∧ S = ∅ ∧ d₀ = 0 then 1 else 0 := by
  simp [markedMapCount]

theorem markedMapCount_of_pos (g : ℕ) {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (d₀ : ℕ)
    (ds : ℕ → ℕ) :
    markedMapCount g n S d₀ ds =
      (Nat.card (LabeledMarkedMap g n hn S d₀ ds) : ℚ) /
        ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ) := by
  simp [markedMapCount, hn.ne']

theorem markedMapCount_congr {g n : ℕ} {S : Finset ℕ} {d₀ : ℕ} {ds₁ ds₂ : ℕ → ℕ}
    (h : ∀ i ∈ S, ds₁ i = ds₂ i) :
    markedMapCount g n S d₀ ds₁ = markedMapCount g n S d₀ ds₂ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [markedMapCount_zero]
  · have hpos := Nat.pos_of_ne_zero hn
    rw [markedMapCount_of_pos g hpos, markedMapCount_of_pos g hpos]
    congr 2
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.rot, x.marks, x.isCellular, x.rootFaceDegree, x.marks_ne_root,
          x.marks_inj, fun i ↦ (x.marks_degree i).trans (h i.1 i.2)⟩
        invFun := fun x ↦ ⟨x.rot, x.marks, x.isCellular, x.rootFaceDegree, x.marks_ne_root,
          x.marks_inj, fun i ↦ (x.marks_degree i).trans (h i.1 i.2).symm⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

lemma faceDegree_pos_dartRibbonGraph {n : ℕ} (σ : Perm (Fin (2 * n)))
    (d : Fin (2 * n)) : 0 < (dartRibbonGraph n σ).faceDegree ((dartRibbonGraph n σ).faceOf d) := by
  have heq := (dartRibbonGraph n σ).faceDegree_faceOf_eq_minimalPeriod (d := d)
  rw [heq]
  exact Function.minimalPeriod_pos_of_mem_periodicPts
    ((dartRibbonGraph n σ).facePerm.injective.mem_periodicPts d)

lemma faceDegree_le_two_mul_dartRibbonGraph {n : ℕ} (σ : Perm (Fin (2 * n)))
    (d : Fin (2 * n)) :
    (dartRibbonGraph n σ).faceDegree ((dartRibbonGraph n σ).faceOf d) ≤ 2 * n := by
  have hcard := Fintype.card_congr ((dartRibbonGraph n σ).faceCycleEquiv d)
  rw [Fintype.card_fin] at hcard
  rw [hcard]
  have hle : Fintype.card {x : (dartRibbonGraph n σ).D //
      (dartRibbonGraph n σ).faceOf x = (dartRibbonGraph n σ).faceOf d} ≤
      Fintype.card (dartRibbonGraph n σ).D := Fintype.card_subtype_le _
  exact hle.trans (by rw [show Fintype.card (dartRibbonGraph n σ).D = Fintype.card (Fin (2 * n))
    from rfl, Fintype.card_fin])

theorem markedMapCount_eq_zero_of_gt (g n : ℕ) (S : Finset ℕ) {d₀ : ℕ} (hd : 2 * n < d₀)
    (ds : ℕ → ℕ) : markedMapCount g n S d₀ ds = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [markedMapCount_zero]
    split_ifs with h
    · omega
    · rfl
  · have hpos := Nat.pos_of_ne_zero hn
    rw [markedMapCount_of_pos g hpos]
    have _ : IsEmpty (LabeledMarkedMap g n hpos S d₀ ds) := ⟨fun x ↦ by
      have hle := faceDegree_le_two_mul_dartRibbonGraph x.rot ⟨0, by omega⟩
      have hd₀ := x.rootFaceDegree
      omega⟩
    simp

theorem markedMapCount_eq_zero_of_zero (g : ℕ) {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (ds : ℕ → ℕ) :
    markedMapCount g n S 0 ds = 0 := by
  rw [markedMapCount_of_pos g hn]
  have _ : IsEmpty (LabeledMarkedMap g n hn S 0 ds) := ⟨fun x ↦ by
    have hpos := faceDegree_pos_dartRibbonGraph x.rot ⟨0, by omega⟩
    have hd₀ := x.rootFaceDegree
    omega⟩
  simp

theorem markedMapCount_eq_zero_of_mem_gt (g n : ℕ) {S : Finset ℕ} {j : ℕ} (hj : j ∈ S)
    (d₀ : ℕ) {ds : ℕ → ℕ} (hd : 2 * n < ds j) : markedMapCount g n S d₀ ds = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [markedMapCount_zero]
    have hne : S ≠ ∅ := Finset.ne_empty_of_mem hj
    simp [hne]
  · have hpos := Nat.pos_of_ne_zero hn
    rw [markedMapCount_of_pos g hpos]
    have _ : IsEmpty (LabeledMarkedMap g n hpos S d₀ ds) := ⟨fun x ↦ by
      have hle := faceDegree_le_two_mul_dartRibbonGraph x.rot (x.marks ⟨j, hj⟩)
      have heq : (dartRibbonGraph n x.rot).faceDegree
          ((dartRibbonGraph n x.rot).faceOf (x.marks ⟨j, hj⟩)) = ds j := x.marks_degree ⟨j, hj⟩
      omega⟩
    simp

theorem markedMapCount_eq_zero_of_mem_zero (g : ℕ) {n : ℕ} (hn : 0 < n) {S : Finset ℕ}
    {j : ℕ} (hj : j ∈ S) (d₀ : ℕ) {ds : ℕ → ℕ} (hd : ds j = 0) :
    markedMapCount g n S d₀ ds = 0 := by
  rw [markedMapCount_of_pos g hn]
  have _ : IsEmpty (LabeledMarkedMap g n hn S d₀ ds) := ⟨fun x ↦ by
    have hpos := faceDegree_pos_dartRibbonGraph x.rot (x.marks ⟨j, hj⟩)
    have heq : (dartRibbonGraph n x.rot).faceDegree
        ((dartRibbonGraph n x.rot).faceOf (x.marks ⟨j, hj⟩)) = ds j := x.marks_degree ⟨j, hj⟩
    omega⟩
  simp

private lemma rootedOrientableMapCount_zero_eq (g : ℕ) :
    rootedOrientableMapCount g 0 = if g = 0 then 1 else 0 := by
  have h := rootedOrientableMapCount_mul_autCard_eq g 0
  simp only [Nat.zero_sub, pow_zero, Nat.factorial_zero, mul_one,
    isCellularDartRotation_zero_iff] at h
  rw [h]
  split_ifs with hg
  · subst hg
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)⟩, ⟨⟨1, rfl⟩⟩⟩
  · have _ : IsEmpty {σ : Perm (Fin (2 * 0)) // g = 0} := ⟨fun ⟨_, h'⟩ ↦ hg h'⟩
    simp

/-- Summing `markedMapCount g n ∅ d₀ ds` over all root face degrees `d₀ ≤ 2 * n` recovers the
ordinary rooted orientable map count `rootedOrientableMapCount g n`. -/
theorem sum_markedMapCount_empty (g n : ℕ) (ds : ℕ → ℕ) :
    ∑ d₀ ∈ Finset.range (2 * n + 1), markedMapCount g n ∅ d₀ ds =
      (rootedOrientableMapCount g n : ℚ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, markedMapCount_zero,
      and_true, rootedOrientableMapCount_zero_eq]
    split_ifs <;> simp
  · have hpos := Nat.pos_of_ne_zero hn
    have hden_pos : (0 : ℚ) < ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ) := by positivity
    simp_rw [markedMapCount_of_pos g hpos]
    rw [← Finset.sum_div, div_eq_iff hden_pos.ne', ← Nat.cast_sum, ← Nat.cast_mul,
      rootedOrientableMapCount_mul_autCard_eq g n]
    congr 1
    classical
    let _ : ∀ d₀ : ℕ, Fintype (LabeledMarkedMap g n hpos ∅ d₀ ds) := fun _ ↦ Fintype.ofFinite _
    let e : (Σ d₀ : Fin (2 * n + 1), LabeledMarkedMap g n hpos ∅ d₀.1 ds) ≃
        {σ : Perm (Fin (2 * n)) // IsCellularDartRotation g n σ} :=
      { toFun := fun ⟨_, x⟩ ↦ ⟨x.rot, x.isCellular⟩
        invFun := fun ⟨σ, hcell⟩ ↦
          let d₀ : Fin (2 * n + 1) :=
            ⟨(dartRibbonGraph n σ).faceDegree ((dartRibbonGraph n σ).faceOf ⟨0, by omega⟩),
              Nat.lt_succ_of_le (faceDegree_le_two_mul_dartRibbonGraph σ ⟨0, by omega⟩)⟩
          ⟨d₀, ⟨σ, fun i ↦ False.elim (Finset.notMem_empty i.1 i.2),
            hcell, rfl, fun i ↦ False.elim (Finset.notMem_empty i.1 i.2),
            fun i ↦ False.elim (Finset.notMem_empty i.1 i.2),
            fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩⟩
        left_inv := fun ⟨⟨d₀, hd₀⟩, ⟨σ, f, hcell, hdeg, h3, h4, h5⟩⟩ ↦ by
          refine Sigma.ext (Fin.ext hdeg) ?_
          have hfeq : (fun i : (∅ : Finset ℕ) ↦ False.elim (Finset.notMem_empty i.1 i.2)) = f :=
            funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
          cases hfeq
          cases hdeg
          rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcard := Nat.card_congr e
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
    rw [← Fin.sum_univ_eq_sum_range (fun d₀ ↦ Nat.card (LabeledMarkedMap g n hpos ∅ d₀ ds))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Nat.card_eq_fintype_card

end MarkedMaps

/-! ### 2. Edge-Preserving Dart Shifts and Permutation Splicing -/

section EdgeAutAndSplicing

lemma dartEdgeInvolution_val {n : ℕ} (x : Fin (2 * n)) :
    (dartEdgeInvolution n x).1 = if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1 := by
  simp [dartEdgeInvolution_def]

/-- Equivalence between `Fin (2 * n)` and `Fin n × Bool` via `x ↦ (x / 2, x % 2 = 1)`. -/
private def dartPairEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool where
  toFun i := (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
  invFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by cases p.2 <;> dsimp <;> omega⟩
  left_inv i := by
    ext
    by_cases h : i.1 % 2 = 1 <;> simp [h] <;> omega
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, b⟩
    cases b <;> ext <;> simp; omega

private lemma dartPairEquiv_edgeRev (n : ℕ) (i : Fin (2 * n)) :
    dartPairEquiv n (dartEdgeInvolution n i) =
      ((dartPairEquiv n i).1, !(dartPairEquiv n i).2) := by
  simp only [dartPairEquiv, Equiv.coe_fn_mk, dartEdgeInvolution_val]
  ext
  · simp only; split_ifs <;> omega
  · simp only
    split_ifs with h1
    · have h2 : (i.1 + 1) % 2 = 1 := by omega
      simp [h1, h2]
    · have h2 : (i.1 - 1) % 2 = 0 := by omega
      have h3 : i.1 % 2 = 1 := by omega
      simp [h2, h3]

/-- Canonical involution in `EdgeAut n` sending `0 ↦ u`. -/
def edgeSwapPerm (n : ℕ) (u : Fin (2 * n)) : Perm (Fin (2 * n)) :=
  have hn : 0 < n := by have := u.2; omega
  let e : Fin n := ⟨u.1 / 2, by have := u.2; omega⟩
  let b : Bool := decide (u.1 % 2 = 1)
  let p : Perm (Fin n × Bool) :=
    { toFun := fun q ↦ (Equiv.swap ⟨0, hn⟩ e q.1, xor b q.2)
      invFun := fun q ↦ (Equiv.swap ⟨0, hn⟩ e q.1, xor b q.2)
      left_inv := fun ⟨k, c⟩ ↦ by cases b <;> cases c <;> simp
      right_inv := fun ⟨k, c⟩ ↦ by cases b <;> cases c <;> simp }
  (dartPairEquiv n).symm.permCongr p

lemma edgeSwapPerm_apply_zero {n : ℕ} (u : Fin (2 * n)) :
    edgeSwapPerm n u ⟨0, by have := u.2; omega⟩ = u := by
  apply (dartPairEquiv n).injective
  dsimp only [edgeSwapPerm]
  rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  have h0 : dartPairEquiv n ⟨0, by have := u.2; omega⟩ =
      (⟨0, by have := u.2; omega⟩, false) := by
    ext <;> simp [dartPairEquiv]
  rw [h0]
  ext <;> simp [dartPairEquiv]

lemma edgeSwapPerm_comm {n : ℕ} (u : Fin (2 * n)) :
    edgeSwapPerm n u * dartEdgeInvolution n = dartEdgeInvolution n * edgeSwapPerm n u := by
  ext x
  apply congrArg Fin.val
  apply (dartPairEquiv n).injective
  rw [Perm.mul_apply, Perm.mul_apply, dartPairEquiv_edgeRev]
  dsimp only [edgeSwapPerm]
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, dartPairEquiv_edgeRev]
  ext
  · rfl
  · change xor (decide (u.1 % 2 = 1)) (!(dartPairEquiv n x).2) =
      !(xor (decide (u.1 % 2 = 1)) (dartPairEquiv n x).2)
    cases decide (u.1 % 2 = 1) <;> cases (dartPairEquiv n x).2 <;> rfl

/-- Any edge-involution-preserving permutation `π` induces a ribbon-graph isomorphism from
`dartRibbonGraph n σ` to `dartRibbonGraph n (π * σ * π⁻¹)`. -/
@[expose] def dartRibbonGraphIsoOfEdgeAut {n : ℕ} (σ π : Perm (Fin (2 * n)))
    (hπ : π * dartEdgeInvolution n = dartEdgeInvolution n * π) :
    (dartRibbonGraph n σ).Iso (dartRibbonGraph n (π * σ * π⁻¹)) where
  dart := π
  map_rot d := by
    change π (σ d) = (π * σ * π⁻¹) (π d)
    simp only [Perm.coe_mul, Perm.coe_inv, Function.comp_apply]
    exact congrArg (fun x ↦ π (σ x)) (π.symm_apply_apply (d : Fin (2 * n))).symm
  map_edgeRev d := by
    change π (dartEdgeInvolution n d) = dartEdgeInvolution n (π d)
    exact congrArg (fun τ : Perm _ ↦ τ d) hπ

lemma isConnected_iff_of_iso {M N : RibbonGraph.{0}} (e : M.Iso N) :
    M.IsConnected ↔ N.IsConnected := by
  rw [M.isConnected_iff_componentCount_eq_one, N.isConnected_iff_componentCount_eq_one]
  have hcard : M.componentCount = N.componentCount := by
    rw [M.componentCount_def, N.componentCount_def]
    have hmono : ∀ (g : M.monodromyGroup),
        e.dart.permCongr g.1 ∈ N.monodromyGroup := by
      intro g
      have hsub : Subgroup.map e.dart.permCongrHom.toMonoidHom M.monodromyGroup ≤
          N.monodromyGroup := by
        rw [Subgroup.map_le_iff_le_comap, M.monodromyGroup_def, Subgroup.closure_le]
        intro ρ hρ
        change e.dart.permCongr ρ ∈ N.monodromyGroup
        rcases hρ with rfl | rfl
        · have heq : e.dart.permCongr M.rot = N.rot := by
            ext d
            rw [Equiv.permCongr_apply, e.map_rot, e.dart.apply_symm_apply]
          rw [heq]; exact N.rot_mem_monodromyGroup
        · have heq : e.dart.permCongr M.edgeRev = N.edgeRev := by
            ext d
            rw [Equiv.permCongr_apply, e.map_edgeRev, e.dart.apply_symm_apply]
          rw [heq]; exact N.edgeRev_mem_monodromyGroup
      exact hsub ⟨g.1, g.2, rfl⟩
    have hmono_symm : ∀ (g : N.monodromyGroup),
        e.dart.symm.permCongr g.1 ∈ M.monodromyGroup := by
      intro g
      have hsub : Subgroup.map e.dart.symm.permCongrHom.toMonoidHom N.monodromyGroup ≤
          M.monodromyGroup := by
        rw [Subgroup.map_le_iff_le_comap, N.monodromyGroup_def, Subgroup.closure_le]
        intro ρ hρ
        change e.dart.symm.permCongr ρ ∈ M.monodromyGroup
        rcases hρ with rfl | rfl
        · have heq : e.dart.symm.permCongr N.rot = M.rot := by
            ext d
            rw [Equiv.permCongr_apply, Equiv.symm_symm, ← e.map_rot, e.dart.symm_apply_apply]
          rw [heq]; exact M.rot_mem_monodromyGroup
        · have heq : e.dart.symm.permCongr N.edgeRev = M.edgeRev := by
            ext d
            rw [Equiv.permCongr_apply, Equiv.symm_symm, ← e.map_edgeRev, e.dart.symm_apply_apply]
          rw [heq]; exact M.edgeRev_mem_monodromyGroup
      exact hsub ⟨g.1, g.2, rfl⟩
    refine Fintype.card_congr (Equiv.ofBijective
      (Quotient.lift (fun d ↦ N.componentOf (e.dart d)) fun a b h ↦ ?_) ⟨?_, ?_⟩)
    · obtain ⟨g, hg⟩ := h
      exact N.componentOf_eq_componentOf_iff.mpr
        ⟨⟨e.dart.permCongr g.1, hmono g⟩, by
          change e.dart (g.1 (e.dart.symm (e.dart b))) = e.dart a
          rw [e.dart.symm_apply_apply]; exact congrArg e.dart hg⟩
    · intro c₁ c₂ heq
      obtain ⟨a, rfl⟩ := M.componentOf_surjective c₁
      obtain ⟨b, rfl⟩ := M.componentOf_surjective c₂
      obtain ⟨g, hg⟩ := N.componentOf_eq_componentOf_iff.mp heq
      exact M.componentOf_eq_componentOf_iff.mpr
        ⟨⟨e.dart.symm.permCongr g.1, hmono_symm g⟩, by
          change e.dart.symm (g.1 (e.dart b)) = a
          exact e.dart.symm_apply_eq.mpr hg⟩
    · intro c
      obtain ⟨b, rfl⟩ := N.componentOf_surjective c
      exact ⟨M.componentOf (e.dart.symm b), by
        change N.componentOf (e.dart (e.dart.symm b)) = N.componentOf b
        rw [e.dart.apply_symm_apply]⟩
  rw [hcard]

lemma isCellularDartRotation_conj {g n : ℕ} {σ π : Perm (Fin (2 * n))}
    (hπ : π * dartEdgeInvolution n = dartEdgeInvolution n * π) :
    IsCellularDartRotation g n (π * σ * π⁻¹) ↔ IsCellularDartRotation g n σ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [isCellularDartRotation_iff_isConnected_and_genus_eq hn,
      isCellularDartRotation_iff_isConnected_and_genus_eq hn]
    let e := dartRibbonGraphIsoOfEdgeAut σ π hπ
    exact and_congr (isConnected_iff_of_iso e).symm (by rw [e.genus_eq])

lemma iso_facePerm {M N : RibbonGraph.{0}} (e : M.Iso N) (d : M.D) :
    e.dart (M.facePerm d) = N.facePerm (e.dart d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, N.facePerm_eq_rot_inv_mul_edgeRev,
    Perm.mul_apply, Perm.mul_apply, ← e.map_edgeRev]
  apply N.rot.injective
  rw [← e.map_rot]
  change e.dart (M.rot (M.rot.symm (M.edgeRev d))) = N.rot (N.rot.symm (e.dart (M.edgeRev d)))
  rw [M.rot.apply_symm_apply, N.rot.apply_symm_apply]

lemma iso_faceOf_eq_iff {M N : RibbonGraph.{0}} (e : M.Iso N) (x y : M.D) :
    N.faceOf (e.dart x) = N.faceOf (e.dart y) ↔ M.faceOf x = M.faceOf y := by
  rw [N.faceOf_eq_faceOf_iff, M.faceOf_eq_faceOf_iff]
  have hz : ∀ (k : ℤ) (z : M.D), e.dart ((M.facePerm ^ k) z) = (N.facePerm ^ k) (e.dart z) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
        Perm.mul_apply, Perm.mul_apply, iso_facePerm, ih]
    | pred k ih =>
      intro z
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply]
      apply N.facePerm.injective
      rw [← iso_facePerm]
      change e.dart (M.facePerm (M.facePerm.symm ((M.facePerm ^ (-k : ℤ)) z))) =
        N.facePerm (N.facePerm.symm ((N.facePerm ^ (-k : ℤ)) (e.dart z)))
      rw [M.facePerm.apply_symm_apply, N.facePerm.apply_symm_apply, ih]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, e.dart.injective ?_⟩
    rw [hz, hk]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hz, hk]⟩

lemma iso_faceDegree_eq {M N : RibbonGraph.{0}} (e : M.Iso N) (d : M.D) :
    N.faceDegree (N.faceOf (e.dart d)) = M.faceDegree (M.faceOf d) := by
  have h1 := Fintype.card_congr (N.faceCycleEquiv (e.dart d))
  have h2 := Fintype.card_congr (M.faceCycleEquiv d)
  rw [Fintype.card_fin] at h1 h2
  rw [h1, h2]
  exact Fintype.card_congr (Equiv.subtypeEquiv e.dart.symm fun x ↦ by
    have := iso_faceOf_eq_iff e (e.dart.symm x) d
    simpa using this)

/-- Shifting a dart `x : Fin (2 * n)` by `+ 2` into `Fin (2 * (n + 1))`. -/
@[expose] def shiftDart (n : ℕ) (x : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  ⟨x.1 + 2, by omega⟩

@[simp] lemma shiftDart_val (n : ℕ) (x : Fin (2 * n)) :
    (shiftDart n x).1 = x.1 + 2 := rfl

lemma shiftDart_injective (n : ℕ) : Function.Injective (shiftDart n) := by
  intro x y h
  ext
  have := congrArg Fin.val h
  simp only [shiftDart_val] at this
  omega

lemma shiftDart_ne_zero (n : ℕ) (x : Fin (2 * n)) :
    shiftDart n x ≠ (0 : Fin (2 * (n + 1))) := by
  intro h; have := congrArg Fin.val h; simp [shiftDart_val] at this

private lemma fin_one_val (n : ℕ) : (1 : Fin (2 * (n + 1))).1 = 1 :=
  Nat.mod_eq_of_lt (show 1 < 2 * (n + 1) by omega)

lemma shiftDart_ne_one (n : ℕ) (x : Fin (2 * n)) :
    shiftDart n x ≠ (1 : Fin (2 * (n + 1))) := by
  intro h
  have := congrArg Fin.val h
  rw [fin_one_val] at this
  simp only [shiftDart] at this
  omega

lemma dartEdgeInvolution_shiftDart (n : ℕ) (x : Fin (2 * n)) :
    dartEdgeInvolution (n + 1) (shiftDart n x) = shiftDart n (dartEdgeInvolution n x) := by
  ext
  simp only [shiftDart, dartEdgeInvolution_val]
  have hmod : (x.1 + 2) % 2 = x.1 % 2 := by omega
  rw [hmod]
  split_ifs <;> omega

/-- Equivalence between `Fin (2 * n)` and surviving darts
`{z : Fin (2 * (n + 1)) // z ≠ 0 ∧ z ≠ 1}`. -/
@[expose] def shiftDartEquiv (n : ℕ) :
    Fin (2 * n) ≃
      {z : Fin (2 * (n + 1)) // z ≠ (0 : Fin (2 * (n + 1))) ∧ z ≠ (1 : Fin (2 * (n + 1)))} where
  toFun x := ⟨shiftDart n x, shiftDart_ne_zero n x, shiftDart_ne_one n x⟩
  invFun z := ⟨z.1.1 - 2, by
    have h0 : z.1.1 ≠ 0 := fun h ↦ z.2.1 (Fin.ext h)
    have h1 : z.1.1 ≠ 1 := fun h ↦ z.2.2 (Fin.ext (h.trans (fin_one_val n).symm))
    omega⟩
  left_inv x := by ext; simp [shiftDart]
  right_inv z := by
    apply Subtype.ext; ext
    have h0 : z.1.1 ≠ 0 := fun h ↦ z.2.1 (Fin.ext h)
    have h1 : z.1.1 ≠ 1 := fun h ↦ z.2.2 (Fin.ext (h.trans (fin_one_val n).symm))
    simp [shiftDart]; omega

/-- Extending `ρ : Perm (Fin (2 * n))` to `Perm (Fin (2 * (n + 1)))` by fixing `0` and `1`. -/
@[expose] def extendPerm (n : ℕ) (ρ : Perm (Fin (2 * n))) : Perm (Fin (2 * (n + 1))) where
  toFun z :=
    if hz : z.1 < 2 then z
    else shiftDart n (ρ ⟨z.1 - 2, by omega⟩)
  invFun z :=
    if hz : z.1 < 2 then z
    else shiftDart n (ρ⁻¹ ⟨z.1 - 2, by omega⟩)
  left_inv z := by
    dsimp only
    split_ifs with h1 h2
    · rfl
    · simp only [shiftDart] at h2; omega
    · ext
      have harg : (⟨(shiftDart n (ρ ⟨z.1 - 2, by omega⟩)).1 - 2, by
          simp only [shiftDart]; omega⟩ : Fin (2 * n)) = ρ ⟨z.1 - 2, by omega⟩ := by
        ext; simp [shiftDart]
      rw [harg]
      simp only [shiftDart]
      change (ρ.symm (ρ ⟨z.1 - 2, by omega⟩)).1 + 2 = z.1
      rw [ρ.symm_apply_apply]; dsimp; omega
  right_inv z := by
    dsimp only
    split_ifs with h1 h2
    · rfl
    · simp only [shiftDart] at h2; omega
    · ext
      have harg : (⟨(shiftDart n (ρ⁻¹ ⟨z.1 - 2, by omega⟩)).1 - 2, by
          simp only [shiftDart]; omega⟩ : Fin (2 * n)) = ρ⁻¹ ⟨z.1 - 2, by omega⟩ := by
        ext; simp [shiftDart]
      rw [harg]
      simp only [shiftDart]
      change (ρ (ρ.symm ⟨z.1 - 2, by omega⟩)).1 + 2 = z.1
      rw [ρ.apply_symm_apply]; dsimp; omega

@[simp]
lemma extendPerm_zero (n : ℕ) (ρ : Perm (Fin (2 * n))) :
    extendPerm n ρ (0 : Fin (2 * (n + 1))) = 0 := by
  simp [extendPerm]

@[simp]
lemma extendPerm_one (n : ℕ) (ρ : Perm (Fin (2 * n))) :
    extendPerm n ρ (1 : Fin (2 * (n + 1))) = 1 := by
  simp only [extendPerm, Equiv.coe_fn_mk, fin_one_val]
  split_ifs <;> omega

@[simp]
lemma extendPerm_shiftDart (n : ℕ) (ρ : Perm (Fin (2 * n))) (x : Fin (2 * n)) :
    extendPerm n ρ (shiftDart n x) = shiftDart n (ρ x) := by
  simp [extendPerm, shiftDart]

/-- The face permutation `σ⁻¹ * dartEdgeInvolution n` as a `Perm (Fin (2 * n))`. -/
@[expose] def dartFacePerm (n : ℕ) (σ : Perm (Fin (2 * n))) : Perm (Fin (2 * n)) :=
  σ⁻¹ * dartEdgeInvolution n

lemma dartFacePerm_eq_facePerm (n : ℕ) (σ : Perm (Fin (2 * n))) :
    (dartRibbonGraph n σ).facePerm = dartFacePerm n σ :=
  (dartRibbonGraph n σ).facePerm_eq_rot_inv_mul_edgeRev

/-- The spliced face permutation `ψ = dartFacePerm (n + 1) σ * swap 0 1`. -/
@[expose] def psiOfSigma (n : ℕ) (σ : Perm (Fin (2 * (n + 1)))) : Perm (Fin (2 * (n + 1))) :=
  dartFacePerm (n + 1) σ * Equiv.swap (0 : Fin (2 * (n + 1))) 1

/-- Recovering the vertex rotation `σ` from `ψ = dartFacePerm (n + 1) σ * swap 0 1`. -/
@[expose] def sigmaOfPsi (n : ℕ) (ψ : Perm (Fin (2 * (n + 1)))) : Perm (Fin (2 * (n + 1))) :=
  dartEdgeInvolution (n + 1) * (ψ * Equiv.swap (0 : Fin (2 * (n + 1))) 1)⁻¹

lemma psiOfSigma_sigmaOfPsi (n : ℕ) (ψ : Perm (Fin (2 * (n + 1)))) :
    psiOfSigma n (sigmaOfPsi n ψ) = ψ := by
  unfold psiOfSigma sigmaOfPsi dartFacePerm
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_assoc,
    ← mul_assoc (dartEdgeInvolution (n + 1))⁻¹ (dartEdgeInvolution (n + 1)),
    inv_mul_cancel, one_mul, mul_assoc, Equiv.swap_mul_self, mul_one]

lemma sigmaOfPsi_psiOfSigma (n : ℕ) (σ : Perm (Fin (2 * (n + 1)))) :
    sigmaOfPsi n (psiOfSigma n σ) = σ := by
  unfold psiOfSigma sigmaOfPsi dartFacePerm
  rw [mul_assoc, Equiv.swap_mul_self, mul_one, mul_inv_rev, inv_inv, ← mul_assoc]
  have hinv : (dartEdgeInvolution (n + 1))⁻¹ = dartEdgeInvolution (n + 1) := by
    apply Equiv.ext; intro x
    exact (Equiv.symm_apply_eq _).mpr (dartEdgeInvolution_apply_apply (n + 1) x).symm
  rw [hinv]
  have hsq : dartEdgeInvolution (n + 1) * dartEdgeInvolution (n + 1) = 1 := by
    apply Equiv.ext; intro x
    exact dartEdgeInvolution_apply_apply (n + 1) x
  rw [hsq, one_mul]

lemma dartFacePerm_sigmaOfPsi (n : ℕ) (ψ : Perm (Fin (2 * (n + 1)))) :
    dartFacePerm (n + 1) (sigmaOfPsi n ψ) = ψ * Equiv.swap (0 : Fin (2 * (n + 1))) 1 := by
  have h := psiOfSigma_sigmaOfPsi n ψ
  unfold psiOfSigma at h
  calc dartFacePerm (n + 1) (sigmaOfPsi n ψ)
      = (dartFacePerm (n + 1) (sigmaOfPsi n ψ) * Equiv.swap (0 : Fin (2 * (n + 1))) 1) *
          Equiv.swap (0 : Fin (2 * (n + 1))) 1 := by
            rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    _ = ψ * Equiv.swap (0 : Fin (2 * (n + 1))) 1 := by rw [h]

lemma zero_ne_one_fin (n : ℕ) : (0 : Fin (2 * (n + 1))) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  rw [fin_one_val] at this
  simp at this

lemma skipPerm_splice_eq (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (ρ : Perm (Fin (2 * n))) :
    let ψ := Equiv.swap (0 : Fin (2 * (n + 1))) w * Equiv.swap 1 v.1 * extendPerm n ρ
    ψ 0 = w ∧
      (Equiv.swap (0 : Fin (2 * (n + 1))) w * ψ) 1 = v.1 ∧
      ∀ x : Fin (2 * n),
        (skipPerm ψ 0 1 (shiftDartEquiv n x)).1 = shiftDart n (ρ x) := by
  intro ψ
  have h01 : (0 : Fin (2 * (n + 1))) ≠ 1 := zero_ne_one_fin n
  have hψ1 : Equiv.swap (0 : Fin (2 * (n + 1))) w * ψ = Equiv.swap 1 v.1 * extendPerm n ρ := by
    dsimp only [ψ]
    rw [← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hw : ψ 0 = w := by
    dsimp only [ψ]
    rw [Perm.mul_apply, Perm.mul_apply, extendPerm_zero,
      Equiv.swap_apply_of_ne_of_ne h01 v.2.symm, Equiv.swap_apply_left]
  have hv : (Equiv.swap (0 : Fin (2 * (n + 1))) w * ψ) 1 = v.1 := by
    rw [hψ1, Perm.mul_apply, extendPerm_one, Equiv.swap_apply_left]
  refine ⟨hw, hv, fun x ↦ ?_⟩
  rw [skipPerm_apply_val, skipStep_def]
  set y : Fin (2 * (n + 1)) := shiftDart n (ρ x)
  have hy0 : y ≠ 0 := shiftDart_ne_zero n (ρ x)
  have hy1 : y ≠ 1 := shiftDart_ne_one n (ρ x)
  have hψx : ψ (shiftDart n x) = Equiv.swap 0 w (Equiv.swap 1 v.1 y) := by
    dsimp only [ψ]
    rw [Perm.mul_apply, Perm.mul_apply, extendPerm_shiftDart]
  change (if ψ (shiftDart n x) ≠ 0 ∧ ψ (shiftDart n x) ≠ 1 then ψ (shiftDart n x)
    else if ψ (ψ (shiftDart n x)) ≠ 0 ∧ ψ (ψ (shiftDart n x)) ≠ 1 then ψ (ψ (shiftDart n x))
    else ψ (ψ (ψ (shiftDart n x)))) = y
  have hψ_at_1 : ψ 1 = Equiv.swap 0 w v.1 := by
    dsimp only [ψ]
    rw [Perm.mul_apply, Perm.mul_apply, extendPerm_one, Equiv.swap_apply_left]
  by_cases hyv : y = v.1
  · have h1 : Equiv.swap 1 v.1 y = 1 := by rw [hyv, Equiv.swap_apply_right]
    rw [hψx, h1]
    by_cases hw1 : w = 1
    · have h2 : Equiv.swap 0 w 1 = 0 := by rw [hw1, Equiv.swap_apply_right]
      rw [h2, hw, hw1, hψ_at_1, hw1]
      have hv1 : v.1 ≠ 1 := by rw [← hyv]; exact hy1
      rw [Equiv.swap_apply_of_ne_of_ne v.2 hv1, ← hyv]
      simp
    · have h2 : Equiv.swap 0 w 1 = 1 := Equiv.swap_apply_of_ne_of_ne h01.symm (Ne.symm hw1)
      rw [h2, hψ_at_1]
      by_cases hvw : v.1 = w
      · rw [hvw, Equiv.swap_apply_right, hw]
        have hwy : w = y := hvw.symm.trans hyv.symm
        rw [hwy]
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne v.2 hvw, ← hyv]
        simp [hy0, hy1]
  · have h1 : Equiv.swap 1 v.1 y = y := Equiv.swap_apply_of_ne_of_ne hy1 hyv
    rw [hψx, h1]
    by_cases hyw : y = w
    · rw [hyw, Equiv.swap_apply_right, hw, ← hyw]
      simp [hy0, hy1]
    · rw [Equiv.swap_apply_of_ne_of_ne hy0 hyw]
      simp [hy0, hy1]

/-- Canonical splice bijection: every `ψ : Perm (Fin (2 * (n + 1)))` factors uniquely as
`Equiv.swap 0 w * Equiv.swap 1 v * extendPerm n ρ`. -/
noncomputable def psiSpliceEquiv (n : ℕ) :
    (Fin (2 * (n + 1)) × {v : Fin (2 * (n + 1)) // v ≠ 0} × Perm (Fin (2 * n))) ≃
      Perm (Fin (2 * (n + 1))) :=
  Equiv.ofBijective
    (fun ⟨w, v, ρ⟩ ↦ Equiv.swap (0 : Fin (2 * (n + 1))) w * Equiv.swap 1 v.1 * extendPerm n ρ)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨w₁, v₁, ρ₁⟩ ⟨w₂, v₂, ρ₂⟩ h
      have h1 := skipPerm_splice_eq n w₁ v₁ ρ₁
      have h2 := skipPerm_splice_eq n w₂ v₂ ρ₂
      have hw : w₁ = w₂ := h1.1.symm.trans ((congrArg (fun τ : Perm _ ↦ τ 0) h).trans h2.1)
      subst hw
      have hv : v₁ = v₂ := Subtype.ext (h1.2.1.symm.trans
        ((congrArg (fun τ : Perm _ ↦ (Equiv.swap (0 : Fin (2 * (n + 1))) w₁ * τ) 1) h).trans
          h2.2.1))
      subst hv
      have hρ : ρ₁ = ρ₂ := by
        ext x
        have hx := (h1.2.2 x).symm.trans
          ((congrArg (fun τ : Perm _ ↦ (skipPerm τ 0 1 (shiftDartEquiv n x)).1) h).trans
            (h2.2.2 x))
        exact congrArg Fin.val (shiftDart_injective n hx)
      subst hρ; rfl, by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm]
      have hcard_v : Fintype.card {v : Fin (2 * (n + 1)) // v ≠ 0} = 2 * n + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        omega
      rw [hcard_v]
      have hfac : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [hfac]; ring⟩)

@[simp]
lemma psiSpliceEquiv_apply (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (ρ : Perm (Fin (2 * n))) :
    psiSpliceEquiv n (w, v, ρ) =
      Equiv.swap (0 : Fin (2 * (n + 1))) w * Equiv.swap 1 v.1 * extendPerm n ρ := by
  simp [psiSpliceEquiv]

/-- General edge-`0` deletion isomorphism: whenever `skipPerm (psiOfSigma n σ) 0 1` agrees with
`dartFacePerm n τ` on shifted darts, `dartRibbonGraph n τ` is isomorphic to
`(dartRibbonGraph (n + 1) σ).deleteEdge 0`. -/
private noncomputable def deleteEdgeIsoOfSplice (n : ℕ) (σ : Perm (Fin (2 * (n + 1))))
    (τ : Perm (Fin (2 * n)))
    (hskip : ∀ x : Fin (2 * n),
      (skipPerm (psiOfSigma n σ) 0 1 (shiftDartEquiv n x)).1 =
        shiftDart n (dartFacePerm n τ x)) :
    (dartRibbonGraph n τ).Iso
      ((dartRibbonGraph (n + 1) σ).deleteEdge (0 : Fin (2 * (n + 1)))) := by
  let d0 : (dartRibbonGraph (n + 1) σ).D := (0 : Fin (2 * (n + 1)))
  let d1 : (dartRibbonGraph (n + 1) σ).D := (1 : Fin (2 * (n + 1)))
  have hrev0 : (dartRibbonGraph (n + 1) σ).edgeRev d0 = d1 := by
    change dartEdgeInvolution (n + 1) (0 : Fin (2 * (n + 1))) = (1 : Fin (2 * (n + 1)))
    apply Fin.ext
    rw [dartEdgeInvolution_val, fin_one_val]
    simp
  let e : (dartRibbonGraph n τ).D ≃ ((dartRibbonGraph (n + 1) σ).deleteEdge d0).D :=
    (shiftDartEquiv n).trans (Equiv.subtypeEquivRight fun z ↦ by rw [hrev0]; exact Iff.rfl)
  have hface : ∀ x : (dartRibbonGraph n τ).D,
      e ((dartRibbonGraph n τ).facePerm x) =
        ((dartRibbonGraph (n + 1) σ).deleteEdge d0).facePerm (e x) := by
    intro x
    apply Subtype.ext
    rw [(dartRibbonGraph (n + 1) σ).facePerm_deleteEdge d0]
    have hMfp :
        (dartRibbonGraph (n + 1) σ).facePerm *
            Equiv.swap d0 ((dartRibbonGraph (n + 1) σ).edgeRev d0) =
          psiOfSigma n σ := by
      rw [hrev0]
      exact congrArg (· * Equiv.swap (0 : Fin (2 * (n + 1))) 1)
        (dartFacePerm_eq_facePerm (n + 1) σ)
    have hτ : (dartRibbonGraph n τ).facePerm x = dartFacePerm n τ x :=
      congrArg (fun ρ : Perm (Fin (2 * n)) ↦ ρ x) (dartFacePerm_eq_facePerm n τ)
    have hr :
        ((skipPerm ((dartRibbonGraph (n + 1) σ).facePerm *
            Equiv.swap d0 ((dartRibbonGraph (n + 1) σ).edgeRev d0))
            d0 ((dartRibbonGraph (n + 1) σ).edgeRev d0)) (e x)).1 =
          (skipPerm (psiOfSigma n σ) 0 1 (shiftDartEquiv n x)).1 := by
      change skipStep ((dartRibbonGraph (n + 1) σ).facePerm *
          Equiv.swap d0 ((dartRibbonGraph (n + 1) σ).edgeRev d0))
          d0 ((dartRibbonGraph (n + 1) σ).edgeRev d0) (shiftDart n x) =
        skipStep (psiOfSigma n σ) (0 : Fin (2 * (n + 1))) 1 (shiftDart n x)
      rw [hMfp, hrev0]
      rfl
    exact (congrArg (shiftDart n) hτ).trans ((hskip x).symm.trans hr.symm)
  have hedge : ∀ x : (dartRibbonGraph n τ).D,
      e ((dartRibbonGraph n τ).edgeRev x) =
        ((dartRibbonGraph (n + 1) σ).deleteEdge d0).edgeRev (e x) := by
    intro x
    apply Subtype.ext
    exact (dartEdgeInvolution_shiftDart n x).symm
  refine { dart := e, map_rot := fun x ↦ ?_, map_edgeRev := hedge }
  have hrot_eq : ∀ (G : RibbonGraph.{0}) (d : G.D),
      G.rot d = G.edgeRev (G.facePerm⁻¹ d) := fun G d ↦ by
    have hinv : G.edgeRev⁻¹ = G.edgeRev := by
      ext z
      exact (Equiv.symm_apply_eq _).mpr (G.edgeRev_apply_apply z).symm
    rw [G.facePerm_eq_rot_inv_mul_edgeRev, mul_inv_rev, inv_inv, hinv, Perm.mul_apply,
      G.edgeRev_apply_apply]
  rw [hrot_eq (dartRibbonGraph n τ) x,
    hrot_eq ((dartRibbonGraph (n + 1) σ).deleteEdge d0) (e x), hedge]
  congr 1
  apply ((dartRibbonGraph (n + 1) σ).deleteEdge d0).facePerm.injective
  rw [← hface]
  change e ((dartRibbonGraph n τ).facePerm ((dartRibbonGraph n τ).facePerm.symm x)) =
    ((dartRibbonGraph (n + 1) σ).deleteEdge d0).facePerm
      (((dartRibbonGraph (n + 1) σ).deleteEdge d0).facePerm.symm (e x))
  rw [(dartRibbonGraph n τ).facePerm.apply_symm_apply,
    ((dartRibbonGraph (n + 1) σ).deleteEdge d0).facePerm.apply_symm_apply]

/-- For `ψ = psiSpliceEquiv n (w, v, dartFacePerm n τ)`, deleting edge `0` from
`dartRibbonGraph (n + 1) (sigmaOfPsi n ψ)` is isomorphic via `shiftDartEquiv n` to
`dartRibbonGraph n τ`. -/
noncomputable def deleteEdgeIsoDartRibbonGraph (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) :
    (dartRibbonGraph n τ).Iso
      ((dartRibbonGraph (n + 1)
        (sigmaOfPsi n (psiSpliceEquiv n (w, v, dartFacePerm n τ)))).deleteEdge
          (0 : Fin (2 * (n + 1)))) :=
  deleteEdgeIsoOfSplice n (sigmaOfPsi n (psiSpliceEquiv n (w, v, dartFacePerm n τ))) τ fun x ↦ by
    rw [psiOfSigma_sigmaOfPsi, psiSpliceEquiv_apply]
    exact (skipPerm_splice_eq n w v (dartFacePerm n τ)).2.2 x

@[simp]
lemma deleteEdgeIsoDartRibbonGraph_dart_apply_val (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) (x : Fin (2 * n)) :
    ((deleteEdgeIsoDartRibbonGraph n w v τ).dart x).1 = shiftDart n x := by
  unfold deleteEdgeIsoDartRibbonGraph deleteEdgeIsoOfSplice
  rfl

end EdgeAutAndSplicing

/-! ### 3. Cycle-Splice Lemmas for Multiplying by a Transposition -/

section CycleSplice

lemma perm_zpow_eq_pow_mod {α : Type*} [Finite α] (π : Perm α) (x : α) (k : ℤ) :
    ∃ r < Function.minimalPeriod π x, (π ^ r) x = (π ^ k) x := by
  set m := Function.minimalPeriod π x
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts x)
  have hpm : (π ^ (m : ℤ)) x = x := by
    rw [zpow_natCast, Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hmul : ∀ q : ℤ, (π ^ ((m : ℤ) * q)) x = x := fun q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      rw [mul_add, mul_one, zpow_add, Perm.mul_apply, hpm, ih]
    | pred q ih =>
      rw [mul_sub, mul_one, zpow_sub, Perm.mul_apply]
      have hneg : (π ^ (m : ℤ))⁻¹ x = x := by
        apply (π ^ (m : ℤ)).injective
        change (π ^ (m : ℤ)) ((π ^ (m : ℤ)).symm x) = (π ^ (m : ℤ)) x
        rw [(π ^ (m : ℤ)).apply_symm_apply, hpm]
      rw [hneg, ih]
  set r := (k % (m : ℤ)).toNat
  have hr_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by omega)
  have hr_lt : r < m := by
    have hlt : k % (m : ℤ) < m := Int.emod_lt_of_pos k (by omega)
    omega
  refine ⟨r, hr_lt, ?_⟩
  have hdecomp : k = (m : ℤ) * (k / (m : ℤ)) + (r : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv k (m : ℤ)
    have hcast : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hr_nonneg
    omega
  rw [hdecomp, add_comm, zpow_add, Perm.mul_apply, hmul, zpow_natCast]

/-- Multiplying `π` on the left by `Equiv.swap a b` when `π a = a` inserts `a` immediately before
`b` in `b`'s cycle, leaving all other cycles intact. -/
lemma sameCycle_swap_mul_of_fix {α : Type*} [Finite α] [DecidableEq α]
    (π : Perm α) {a b : α} (ha : π a = a) (hab : a ≠ b) :
    let π' := Equiv.swap a b * π
    (∀ x, x ≠ a → ¬ π.SameCycle x b → ∀ k : ℤ, (π' ^ k) x = (π ^ k) x) ∧
    (∀ x, π'.SameCycle x a ↔ x = a ∨ π.SameCycle x b) ∧
    Function.minimalPeriod π' a = Function.minimalPeriod π b + 1 := by
  intro π'
  have hstep_out : ∀ z, z ≠ a → ¬ π.SameCycle z b → π' z = π z := fun z hza hnc ↦ by
    have hπz_a : π z ≠ a := fun h ↦ hza (π.injective (h.trans ha.symm))
    have hπz_b : π z ≠ b := fun h ↦ hnc ⟨1, by simpa using h⟩
    dsimp only [π']
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hπz_a hπz_b]
  have hstep_out_inv : ∀ z, z ≠ a → ¬ π.SameCycle z b → π'⁻¹ z = π⁻¹ z := fun z hza hnc ↦ by
    apply π'.injective
    change π' (π'.symm z) = π' (π⁻¹ z)
    rw [π'.apply_symm_apply]
    have h1 : π⁻¹ z ≠ a := fun h ↦ hza (by
      have := congrArg π h
      change π (π.symm z) = π a at this
      rwa [π.apply_symm_apply, ha] at this)
    have h2 : ¬ π.SameCycle (π⁻¹ z) b := fun h ↦
      hnc (Perm.SameCycle.trans ⟨-1, by simp⟩ h)
    rw [hstep_out _ h1 h2]
    exact (π.apply_symm_apply z).symm
  have hfix : ∀ m : ℤ, (π ^ m) a = a := fun m ↦ by
    induction m using Int.induction_on with
    | zero => rfl
    | succ m ihm =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ihm, ha]
    | pred m ihm =>
      rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, ihm]
      exact π.injective (by change π (π.symm a) = π a; rw [π.apply_symm_apply, ha])
  have hout : ∀ x, x ≠ a → ¬ π.SameCycle x b → ∀ k : ℤ, (π' ^ k) x = (π ^ k) x := by
    intro x hxa hnc k
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      have h1 : (π ^ (k : ℤ)) x ≠ a := fun h ↦ hxa (by
        have := congrArg (⇑(π ^ (-k : ℤ))) h
        rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply, hfix] at this
        exact this)
      have h2 : ¬ π.SameCycle ((π ^ (k : ℤ)) x) b := fun h ↦
        hnc (Perm.SameCycle.trans ⟨k, rfl⟩ h)
      exact hstep_out _ h1 h2
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      have h1 : (π ^ (-k : ℤ)) x ≠ a := fun h ↦ hxa (by
        have := congrArg (⇑(π ^ (k : ℤ))) h
        rw [← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply, hfix] at this
        exact this)
      have h2 : ¬ π.SameCycle ((π ^ (-k : ℤ)) x) b := fun h ↦
        hnc (Perm.SameCycle.trans ⟨-k, rfl⟩ h)
      exact hstep_out_inv _ h1 h2
  set m := Function.minimalPeriod π b
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts b)
  have hπ'_a : π' a = b := by
    dsimp only [π']
    rw [Perm.mul_apply, ha, Equiv.swap_apply_left]
  have hpow : ∀ i : ℕ, i < m → (π' ^ (i + 1)) a = (π ^ i) b := by
    intro i
    induction i with
    | zero => intro _; simp [hπ'_a]
    | succ i ih =>
      intro hi
      rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ', Perm.mul_apply]
      have hne_a : π ((π ^ i) b) ≠ a := fun h ↦ by
        have hb : (π ^ (i + 1)) b = a := by simpa [pow_succ', Perm.mul_apply] using h
        have hsc : π.SameCycle b a := ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hb⟩
        exact hab (hsc.symm.eq_of_left ha)
      have hne_b : π ((π ^ i) b) ≠ b := fun h ↦ by
        have h1 : (π^[i + 1]) b = (π^[0]) b := by
          rw [Function.iterate_succ_apply', Function.iterate_zero_apply]
          simpa [Perm.coe_pow] using h
        have := Function.iterate_injOn_Iio_minimalPeriod hi hm_pos h1
        omega
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
  have hret : (π' ^ (m + 1)) a = a := by
    have hpred : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    rw [hpred, pow_succ', Perm.mul_apply, hpow (m - 1) (by omega)]
    have hfull : π ((π ^ (m - 1)) b) = b := by
      have : (π ^ m) b = b := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      rw [hpred, pow_succ', Perm.mul_apply] at this
      exact this
    rw [Perm.mul_apply, hfull, Equiv.swap_apply_right]
  have hmin : Function.minimalPeriod π' a = m + 1 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_dvd (by omega)
        (Function.IsPeriodicPt.minimalPeriod_dvd (by simpa [Function.IsPeriodicPt,
          Function.IsFixedPt, Perm.coe_pow] using hret))
    · apply Nat.le_of_not_lt
      intro hlt
      set p := Function.minimalPeriod π' a
      have hp_pos : 0 < p :=
        Function.minimalPeriod_pos_of_mem_periodicPts (π'.injective.mem_periodicPts a)
      have hp_eq : (π' ^ p) a = a := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      have hp_sub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
      rw [hp_sub, hpow (p - 1) (by omega)] at hp_eq
      have hsc : π.SameCycle b a := ⟨((p - 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hp_eq⟩
      exact hab (hsc.symm.eq_of_left ha)
  have hsc_a : ∀ x, π'.SameCycle x a ↔ x = a ∨ π.SameCycle x b := by
    intro x
    constructor
    · intro h
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : π.SameCycle x b
        · exact Or.inr hxb
        · obtain ⟨k, hk⟩ := h
          rw [hout x hxa hxb k] at hk
          have hsc : π.SameCycle x a := ⟨k, hk⟩
          exact Or.inl (hsc.symm.eq_of_left ha).symm
    · rintro (rfl | hxb)
      · exact Perm.SameCycle.refl _ _
      · obtain ⟨k, hk⟩ := hxb.symm
        obtain ⟨i, hi, hmod⟩ := perm_zpow_eq_pow_mod π b k
        have hix : (π ^ i) b = x := hmod.trans hk
        have hsc' : π'.SameCycle a x :=
          ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast, hpow i hi, hix]⟩
        exact hsc'.symm
  exact ⟨hout, hsc_a, hmin⟩

/-- Multiplying `π` on the right by `Equiv.swap a b` (`a ≠ b`) when `¬ π.SameCycle a b` merges
the two cycles of `a` and `b` into a single cycle of length `m_a + m_b`, leaving all other cycles
intact. -/
lemma sameCycle_mul_swap_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (π : Perm α) {a b : α} (hnc : ¬ π.SameCycle a b) :
    let π' := π * Equiv.swap a b
    (∀ x, ¬ π.SameCycle x a → ¬ π.SameCycle x b → ∀ k : ℤ, (π' ^ k) x = (π ^ k) x) ∧
    (∀ x, π'.SameCycle x a ↔ π.SameCycle x a ∨ π.SameCycle x b) ∧
    Function.minimalPeriod π' a = Function.minimalPeriod π a + Function.minimalPeriod π b := by
  intro π'
  have hstep_out : ∀ z, ¬ π.SameCycle z a → ¬ π.SameCycle z b → π' z = π z := fun z ha hb ↦ by
    have hza : z ≠ a := fun h ↦ ha (h ▸ Perm.SameCycle.refl _ _)
    have hzb : z ≠ b := fun h ↦ hb (h ▸ Perm.SameCycle.refl _ _)
    dsimp only [π']
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
  have hout : ∀ x, ¬ π.SameCycle x a → ¬ π.SameCycle x b → ∀ k : ℤ, (π' ^ k) x = (π ^ k) x := by
    intro x ha hb k
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      exact hstep_out _ (fun h ↦ ha (Perm.SameCycle.trans ⟨k, rfl⟩ h))
        (fun h ↦ hb (Perm.SameCycle.trans ⟨k, rfl⟩ h))
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      apply π'.injective
      change π' (π'.symm ((π ^ (-k : ℤ)) x)) = π' (π⁻¹ ((π ^ (-k : ℤ)) x))
      rw [π'.apply_symm_apply]
      have h1 : ¬ π.SameCycle (π⁻¹ ((π ^ (-k : ℤ)) x)) a := fun h ↦
        ha (Perm.SameCycle.trans ⟨-k, rfl⟩ (Perm.SameCycle.trans ⟨-1, by simp⟩ h))
      have h2 : ¬ π.SameCycle (π⁻¹ ((π ^ (-k : ℤ)) x)) b := fun h ↦
        hb (Perm.SameCycle.trans ⟨-k, rfl⟩ (Perm.SameCycle.trans ⟨-1, by simp⟩ h))
      rw [hstep_out _ h1 h2]
      exact (π.apply_symm_apply _).symm
  set ma := Function.minimalPeriod π a
  set mb := Function.minimalPeriod π b
  have hma : 0 < ma := Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts a)
  have hmb : 0 < mb := Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts b)
  have hpow1 : ∀ i : ℕ, 1 ≤ i → i ≤ mb → (π' ^ i) a = (π ^ i) b := by
    intro i hi1 him
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => simp [π', Perm.mul_apply, Equiv.swap_apply_left]
      | succ i =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        have hne_a : (π ^ (i + 1)) b ≠ a := fun h ↦ by
          have hsc : π.SameCycle b a := ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩
          exact hnc hsc.symm
        have hne_b : (π ^ (i + 1)) b ≠ b := fun h ↦ by
          have h1 : (π^[i + 1]) b = (π^[0]) b := by simpa [Perm.coe_pow] using h
          have := Function.iterate_injOn_Iio_minimalPeriod (by omega : i + 1 < mb) hmb h1
          omega
        dsimp only [π']
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Perm.mul_apply, ← pow_succ']
  have hmid : (π' ^ mb) a = b := by
    rw [hpow1 mb hmb le_rfl, Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have hpow2 : ∀ j : ℕ, 1 ≤ j → j ≤ ma → (π' ^ (mb + j)) a = (π ^ j) a := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        rw [pow_succ', Perm.mul_apply, hmid]
        simp [π', Perm.mul_apply, Equiv.swap_apply_right]
      | succ j =>
        rw [show mb + (j + 2) = (mb + (j + 1)) + 1 by omega, pow_succ', Perm.mul_apply,
          ih (by omega) (by omega)]
        have hne_a : (π ^ (j + 1)) a ≠ a := fun h ↦ by
          have h1 : (π^[j + 1]) a = (π^[0]) a := by simpa [Perm.coe_pow] using h
          have := Function.iterate_injOn_Iio_minimalPeriod (by omega : j + 1 < ma) hma h1
          omega
        have hne_b : (π ^ (j + 1)) a ≠ b := fun h ↦
          hnc ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩
        dsimp only [π']
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Perm.mul_apply, ← pow_succ']
  have hret : (π' ^ (mb + ma)) a = a := by
    rw [hpow2 ma hma le_rfl, Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have hmin : Function.minimalPeriod π' a = ma + mb := by
    rw [add_comm]
    apply Nat.le_antisymm
    · exact Nat.le_of_dvd (by omega)
        (Function.IsPeriodicPt.minimalPeriod_dvd (by simpa [Function.IsPeriodicPt,
          Function.IsFixedPt, Perm.coe_pow] using hret))
    · apply Nat.le_of_not_lt
      intro hlt
      set p := Function.minimalPeriod π' a
      have hp_pos : 0 < p :=
        Function.minimalPeriod_pos_of_mem_periodicPts (π'.injective.mem_periodicPts a)
      have hp_eq : (π' ^ p) a = a := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      by_cases hp : p ≤ mb
      · rw [hpow1 p hp_pos hp] at hp_eq
        have hsc : π.SameCycle b a := ⟨(p : ℤ), by rw [zpow_natCast]; exact hp_eq⟩
        exact hnc hsc.symm
      · have hp2 : p = mb + (p - mb) := by omega
        rw [hp2, hpow2 (p - mb) (by omega) (by omega)] at hp_eq
        have h1 : (π^[p - mb]) a = (π^[0]) a := by simpa [Perm.coe_pow] using hp_eq
        have := Function.iterate_injOn_Iio_minimalPeriod (by omega : p - mb < ma) hma h1
        omega
  have hsc : ∀ x, π'.SameCycle x a ↔ π.SameCycle x a ∨ π.SameCycle x b := by
    intro x
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      obtain ⟨k, hk⟩ := h
      rw [hout x hnot.1 hnot.2 k] at hk
      exact hnot.1 ⟨k, hk⟩
    · rintro (hxa | hxb)
      · obtain ⟨k, hk⟩ := hxa.symm
        obtain ⟨r, hr, hmod⟩ := perm_zpow_eq_pow_mod π a k
        have hrx : (π ^ r) a = x := hmod.trans hk
        by_cases hr0 : r = 0
        · have hsc' : π'.SameCycle a x := ⟨((mb + ma : ℕ) : ℤ), by
            rw [zpow_natCast, hpow2 ma hma le_rfl, Perm.coe_pow, Function.iterate_minimalPeriod]
            simpa [hr0] using hrx⟩
          exact hsc'.symm
        · have hsc' : π'.SameCycle a x :=
            ⟨((mb + r : ℕ) : ℤ), by rw [zpow_natCast, hpow2 r (by omega) (by omega), hrx]⟩
          exact hsc'.symm
      · obtain ⟨k, hk⟩ := hxb.symm
        obtain ⟨r, hr, hmod⟩ := perm_zpow_eq_pow_mod π b k
        have hrx : (π ^ r) b = x := hmod.trans hk
        by_cases hr0 : r = 0
        · have hsc' : π'.SameCycle a x := ⟨(mb : ℤ), by
            rw [zpow_natCast, hpow1 mb hmb le_rfl, Perm.coe_pow, Function.iterate_minimalPeriod]
            simpa [hr0] using hrx⟩
          exact hsc'.symm
        · have hsc' : π'.SameCycle a x :=
            ⟨(r : ℤ), by rw [zpow_natCast, hpow1 r (by omega) (by omega), hrx]⟩
          exact hsc'.symm
  exact ⟨hout, hsc, hmin⟩

/-- Multiplying `π` on the right by `Equiv.swap a b` when `b = (π ^ k) a` (`0 < k < m`) splits
`a`'s cycle into two disjoint cycles: `a`'s cycle of length `m - k` and `b`'s cycle of length `k`,
leaving all other cycles intact. -/
lemma sameCycle_mul_swap_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (π : Perm α) {a b : α} {k : ℕ} (hk0 : 0 < k) (hkm : k < Function.minimalPeriod π a)
    (hkb : (π ^ k) a = b) :
    let π' := π * Equiv.swap a b
    (∀ x, ¬ π.SameCycle x a → ∀ j : ℤ, (π' ^ j) x = (π ^ j) x) ∧
    ¬ π'.SameCycle a b ∧
    (∀ x, π'.SameCycle x a ↔
      ∃ i, 1 ≤ i ∧ i ≤ Function.minimalPeriod π a - k ∧ (π ^ (k + i)) a = x) ∧
    (∀ x, π'.SameCycle x b ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ (π ^ i) a = x) ∧
    Function.minimalPeriod π' a = Function.minimalPeriod π a - k ∧
    Function.minimalPeriod π' b = k := by
  intro π'
  set m := Function.minimalPeriod π a
  have hma : 0 < m := by omega
  have hsc_ab : π.SameCycle a b := ⟨(k : ℤ), by rw [zpow_natCast]; exact hkb⟩
  have hstep_out : ∀ z, ¬ π.SameCycle z a → π' z = π z := fun z hza ↦ by
    have h1 : z ≠ a := fun h ↦ hza (h ▸ Perm.SameCycle.refl _ _)
    have h2 : z ≠ b := fun h ↦ hza (h ▸ hsc_ab.symm)
    dsimp only [π']
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hout : ∀ x, ¬ π.SameCycle x a → ∀ j : ℤ, (π' ^ j) x = (π ^ j) x := by
    intro x hxa j
    induction j using Int.induction_on with
    | zero => rfl
    | succ j ih =>
      rw [add_comm (j : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      exact hstep_out _ (fun h ↦ hxa (Perm.SameCycle.trans ⟨j, rfl⟩ h))
    | pred j ih =>
      rw [sub_eq_add_neg, add_comm (-j : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      apply π'.injective
      change π' (π'.symm ((π ^ (-j : ℤ)) x)) = π' (π⁻¹ ((π ^ (-j : ℤ)) x))
      rw [π'.apply_symm_apply]
      have h1 : ¬ π.SameCycle (π⁻¹ ((π ^ (-j : ℤ)) x)) a := fun h ↦
        hxa (Perm.SameCycle.trans ⟨-j, rfl⟩ (Perm.SameCycle.trans ⟨-1, by simp⟩ h))
      rw [hstep_out _ h1]
      exact (π.apply_symm_apply _).symm
  have hpow_b : ∀ i : ℕ, 1 ≤ i → i ≤ k → (π' ^ i) b = (π ^ i) a := by
    intro i hi1 hik
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => simp [π', Perm.mul_apply, Equiv.swap_apply_right]
      | succ i =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        have hne_a : (π ^ (i + 1)) a ≠ a := fun h ↦ by
          have h1 : (π^[i + 1]) a = (π^[0]) a := by simpa [Perm.coe_pow] using h
          have := Function.iterate_injOn_Iio_minimalPeriod (by omega : i + 1 < m) hma h1
          omega
        have hne_b : (π ^ (i + 1)) a ≠ b := fun h ↦ by
          have h1 : (π^[i + 1]) a = (π^[k]) a := by simpa [Perm.coe_pow] using h.trans hkb.symm
          have := Function.iterate_injOn_Iio_minimalPeriod (by omega : i + 1 < m) hkm h1
          omega
        dsimp only [π']
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Perm.mul_apply, ← pow_succ']
  have hret_b : (π' ^ k) b = b := (hpow_b k hk0 le_rfl).trans hkb
  have hmin_b : Function.minimalPeriod π' b = k := by
    apply Nat.le_antisymm
    · exact Nat.le_of_dvd hk0
        (Function.IsPeriodicPt.minimalPeriod_dvd (by simpa [Function.IsPeriodicPt,
          Function.IsFixedPt, Perm.coe_pow] using hret_b))
    · apply Nat.le_of_not_lt
      intro hlt
      set p := Function.minimalPeriod π' b
      have hp_pos : 0 < p :=
        Function.minimalPeriod_pos_of_mem_periodicPts (π'.injective.mem_periodicPts b)
      have hp_eq : (π' ^ p) b = b := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      rw [hpow_b p hp_pos (by omega)] at hp_eq
      have h1 : (π^[p]) a = (π^[k]) a := by simpa [Perm.coe_pow] using hp_eq.trans hkb.symm
      have := Function.iterate_injOn_Iio_minimalPeriod (by omega : p < m) hkm h1
      omega
  have hpow_a : ∀ i : ℕ, 1 ≤ i → i ≤ m - k → (π' ^ i) a = (π ^ (k + i)) a := by
    intro i hi1 him
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero =>
        rw [Nat.zero_add, pow_one]
        dsimp only [π']
        rw [Perm.mul_apply, Equiv.swap_apply_left, ← hkb, ← Perm.mul_apply, ← pow_succ']
      | succ i =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega),
          show k + (i + 2) = (k + (i + 1)) + 1 by omega]
        have hne_a : (π ^ (k + (i + 1))) a ≠ a := fun h ↦ by
          have h1 : (π^[k + (i + 1)]) a = (π^[0]) a := by simpa [Perm.coe_pow] using h
          have := Function.iterate_injOn_Iio_minimalPeriod (by omega : k + (i + 1) < m) hma h1
          omega
        have hne_b : (π ^ (k + (i + 1))) a ≠ b := fun h ↦ by
          have h1 : (π^[k + (i + 1)]) a = (π^[k]) a := by
            simpa [Perm.coe_pow] using h.trans hkb.symm
          have := Function.iterate_injOn_Iio_minimalPeriod (by omega : k + (i + 1) < m) hkm h1
          omega
        dsimp only [π']
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Perm.mul_apply, ← pow_succ']
  have hret_a : (π' ^ (m - k)) a = a := by
    rw [hpow_a (m - k) (by omega) le_rfl, Nat.add_sub_cancel' (le_of_lt hkm), Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have hmin_a : Function.minimalPeriod π' a = m - k := by
    apply Nat.le_antisymm
    · exact Nat.le_of_dvd (by omega)
        (Function.IsPeriodicPt.minimalPeriod_dvd (by simpa [Function.IsPeriodicPt,
          Function.IsFixedPt, Perm.coe_pow] using hret_a))
    · apply Nat.le_of_not_lt
      intro hlt
      set p := Function.minimalPeriod π' a
      have hp_pos : 0 < p :=
        Function.minimalPeriod_pos_of_mem_periodicPts (π'.injective.mem_periodicPts a)
      have hp_eq : (π' ^ p) a = a := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      rw [hpow_a p hp_pos (by omega)] at hp_eq
      have h1 : (π^[k + p]) a = (π^[0]) a := by simpa [Perm.coe_pow] using hp_eq
      have := Function.iterate_injOn_Iio_minimalPeriod (by omega : k + p < m) hma h1
      omega
  have hsc_b : ∀ x, π'.SameCycle x b ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ (π ^ i) a = x := by
    intro x
    constructor
    · intro h
      obtain ⟨j, hj⟩ := h.symm
      obtain ⟨r, hr, hmod⟩ := perm_zpow_eq_pow_mod π' b j
      rw [hmin_b] at hr
      have hrx : (π' ^ r) b = x := hmod.trans hj
      by_cases hr0 : r = 0
      · exact ⟨k, hk0, le_rfl, hkb.trans (by simpa [hr0] using hrx)⟩
      · exact ⟨r, by omega, by omega, (hpow_b r (by omega) (by omega)).symm.trans hrx⟩
    · rintro ⟨i, hi1, hik, rfl⟩
      have hsc' : π'.SameCycle b ((π ^ i) a) :=
        ⟨(i : ℤ), by rw [zpow_natCast]; exact hpow_b i hi1 hik⟩
      exact hsc'.symm
  have hsc_a : ∀ x, π'.SameCycle x a ↔ ∃ i, 1 ≤ i ∧ i ≤ m - k ∧ (π ^ (k + i)) a = x := by
    intro x
    constructor
    · intro h
      obtain ⟨j, hj⟩ := h.symm
      obtain ⟨r, hr, hmod⟩ := perm_zpow_eq_pow_mod π' a j
      rw [hmin_a] at hr
      have hrx : (π' ^ r) a = x := hmod.trans hj
      by_cases hr0 : r = 0
      · refine ⟨m - k, by omega, le_rfl, ?_⟩
        rw [Nat.add_sub_cancel' (le_of_lt hkm), Perm.coe_pow, Function.iterate_minimalPeriod]
        simpa [hr0] using hrx
      · exact ⟨r, by omega, by omega, (hpow_a r (by omega) (by omega)).symm.trans hrx⟩
    · rintro ⟨i, hi1, him, rfl⟩
      have hsc' : π'.SameCycle a ((π ^ (k + i)) a) :=
        ⟨(i : ℤ), by rw [zpow_natCast]; exact hpow_a i hi1 him⟩
      exact hsc'.symm
  have hnot_ab : ¬ π'.SameCycle a b := fun h ↦ by
    obtain ⟨i, hi1, hik, hi⟩ := (hsc_b a).mp h
    have h1 : (π^[i]) a = (π^[0]) a := by simpa [Perm.coe_pow] using hi
    have := Function.iterate_injOn_Iio_minimalPeriod (by omega : i < m) hma h1
    omega
  exact ⟨hout, hnot_ab, hsc_a, hsc_b, hmin_a, hmin_b⟩

end CycleSplice

end PaperLib.RootedMap
