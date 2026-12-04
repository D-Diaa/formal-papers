module

public import PaperLib.Order.TransferLattice.Defs
public import PaperLib.Combinatorics.Enumerative.Tamari

/-!
# Poset Transport, Saturated Transfer Orders, and the Tamari Lattice Realization on Finite Chains

This module establishes finiteness, decidable equality, and order-isomorphism transport
(`Order.TransferOrder.congrOrderIso`) for transfer orders on arbitrary partial orders, characterizes
saturated transfer orders via the two-out-of-three property and enumerates the `2 ^ n` saturated
transfer orders on `Fin (n + 1)`, constructs the canonical order isomorphisms identifying
`Order.TransferOrder (Fin (n + 1))` with the Tamari lattice of Pallo bracket vectors
`PalloVec (n + 1)` and rooted binary trees `BinaryTree.treesOfNumNodesEq (n + 1)` of Catalan
cardinality `catalan (n + 1)`, and provides concrete separation and cardinality witnesses under
standard Lean axioms.

## Main declarations

- `Order.TransferOrder.instFinite`, `Order.TransferOrder.instFintype`,
  `Order.TransferOrder.instDecidableEq`: finiteness and decidable equality for transfer orders.
- `Order.TransferOrder.congrOrderIso`: functorial order isomorphism
  `TransferOrder P₁ ≃o TransferOrder P₂` induced by `e : P₁ ≃o P₂`, together with
  `Order.TransferOrder.congrOrderIso_rel`, `Order.TransferOrder.congrOrderIso_symm_rel`,
  `Order.TransferOrder.congrOrderIso_apply_rel`, `Order.TransferOrder.congrOrderIso_symm`,
  `Order.TransferOrder.congrOrderIso_refl`, and `Order.TransferOrder.congrOrderIso_trans`.
- `Order.TransferOrder.IsSaturated`, `Order.TransferOrder.isSaturated_iff_two_of_three`,
  `Order.TransferOrder.chainTransfer`, `Order.TransferOrder.saturatedFinEquiv`,
  `Order.TransferOrder.instFintypeSubtypeIsSaturated`, `Order.TransferOrder.card_saturated_fin`:
  saturated transfer orders, two-out-of-three characterization, covering-step bijection onto
  `Fin n → Bool`, and the `2 ^ n` enumeration on `Fin (n + 1)`.
- `Order.TransferOrder.upperFinset`, `Order.TransferOrder.upperMax`,
  `Order.TransferOrder.rel_iff_le_upperMax`, `Order.TransferOrder.toPalloVecFun`,
  `Order.TransferOrder.toPalloVec`, `Order.TransferOrder.ofPalloVec`,
  `Order.TransferOrder.finOrderIsoPalloVec`, `Order.TransferOrder.finOrderIsoTrees`,
  `Order.TransferOrder.card_transferOrder_fin`: upper-interval endpoints on `Fin (n + 1)`, Tamari
  lattice order isomorphisms with `PalloVec (n + 1)` and `BinaryTree.treesOfNumNodesEq (n + 1)`,
  and the Catalan count `catalan (n + 1)`.
- `Order.TransferOrder.nontrivial_of_exists_lt`, `Order.TransferOrder.instNontrivialFinTwoProd`,
  `Order.TransferOrder.exists_not_isSaturated_fin_three`,
  `Order.TransferOrder.card_transferOrder_fin_three`,
  `Order.TransferOrder.card_saturated_fin_three`: concrete nontriviality, non-saturation, and
  cardinality witnesses.
-/

public section

namespace Order.TransferOrder

section FiniteAndCongr

/-- Finiteness of `TransferOrder P` when `P` is finite. -/
instance instFinite {P : Type*} [PartialOrder P] [Finite P] : Finite (TransferOrder P) :=
  Finite.of_injective (fun R : TransferOrder P ↦ R.rel) fun _ _ h ↦
    ext_rel fun x y ↦ eq_iff_iff.mp (congrFun (congrFun h x) y)

/-- Noncomputable `Fintype` instance on `TransferOrder P` when `P` is a `Fintype`. -/
noncomputable instance instFintype {P : Type*} [PartialOrder P] [Fintype P] :
    Fintype (TransferOrder P) :=
  Fintype.ofFinite (TransferOrder P)

/-- Noncomputable decidable equality on `TransferOrder P`. -/
noncomputable instance instDecidableEq {P : Type*} [PartialOrder P] :
    DecidableEq (TransferOrder P) :=
  Classical.decEq _

private lemma isGLB_pair_map {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (f : P₁ ≃o P₂) {x z w : P₁} (hglb : IsGLB {x, z} w) :
    IsGLB {f x, f z} (f w) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hu with rfl | rfl
    · exact f.monotone (hglb.1 (Set.mem_insert x {z}))
    · exact f.monotone (hglb.1 (Set.mem_insert_of_mem x rfl))
  · have huw : f.symm u ≤ w := hglb.2 fun v hv ↦ by
      rcases hv with rfl | rfl
      · simpa only [OrderIso.symm_apply_apply] using f.symm.monotone (hu (Set.mem_insert _ _))
      · simpa only [OrderIso.symm_apply_apply] using
          f.symm.monotone (hu (Set.mem_insert_of_mem _ rfl))
    simpa only [OrderIso.apply_symm_apply] using f.monotone huw

/-- Order isomorphism `TransferOrder P₁ ≃o TransferOrder P₂` induced by an order isomorphism
`e : P₁ ≃o P₂` of underlying partial orders. -/
def congrOrderIso {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) : TransferOrder P₁ ≃o TransferOrder P₂ where
  toFun R :=
    { rel := fun x y ↦ R.rel (e.symm x) (e.symm y)
      le_of_rel' := fun hxy ↦ e.symm.le_iff_le.mp (R.le_of_rel hxy)
      refl' := fun x ↦ R.rel_refl (e.symm x)
      trans' := fun hxy hyz ↦ R.rel_trans hxy hyz
      glb_closed' := fun hxy hzy hglb ↦
        R.glb_closed hxy (e.symm.monotone hzy) (isGLB_pair_map e.symm hglb) }
  invFun R :=
    { rel := fun x y ↦ R.rel (e x) (e y)
      le_of_rel' := fun hxy ↦ e.le_iff_le.mp (R.le_of_rel hxy)
      refl' := fun x ↦ R.rel_refl (e x)
      trans' := fun hxy hyz ↦ R.rel_trans hxy hyz
      glb_closed' := fun hxy hzy hglb ↦
        R.glb_closed hxy (e.monotone hzy) (isGLB_pair_map e hglb) }
  left_inv R := ext_rel fun x y ↦ by simp
  right_inv R := ext_rel fun x y ↦ by simp
  map_rel_iff' {R S} := by
    refine ⟨fun h x y hR ↦ ?_, fun h x y hR ↦ h hR⟩
    have h' : R.rel (e.symm (e x)) (e.symm (e y)) := by
      simpa only [OrderIso.symm_apply_apply] using hR
    have hs : S.rel (e.symm (e x)) (e.symm (e y)) := h h'
    simpa only [OrderIso.symm_apply_apply] using hs

/-- Underlying relation of `congrOrderIso e R`. -/
@[simp, grind =]
theorem congrOrderIso_rel {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) (R : TransferOrder P₁) (x y : P₂) :
    (congrOrderIso e R).rel x y ↔ R.rel (e.symm x) (e.symm y) :=
  Iff.rfl

/-- Underlying relation of `(congrOrderIso e).symm R`. -/
@[grind =]
theorem congrOrderIso_symm_rel {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) (R : TransferOrder P₂) (x y : P₁) :
    ((congrOrderIso e).symm R).rel x y ↔ R.rel (e x) (e y) :=
  Iff.rfl

/-- Characterization of `congrOrderIso e R` on forward-mapped elements `e x` and `e y`. -/
theorem congrOrderIso_apply_rel {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) (R : TransferOrder P₁) (x y : P₁) :
    (congrOrderIso e R).rel (e x) (e y) ↔ R.rel x y := by
  simp [congrOrderIso_rel]

/-- Symmetry of `congrOrderIso` agrees with `congrOrderIso e.symm`. -/
@[simp]
theorem congrOrderIso_symm {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) :
    (congrOrderIso e).symm = congrOrderIso e.symm :=
  DFunLike.ext _ _ fun _ ↦ ext_rel fun _ _ ↦ Iff.rfl

/-- `congrOrderIso` sends `OrderIso.refl` to `OrderIso.refl`. -/
@[simp]
theorem congrOrderIso_refl (P : Type*) [PartialOrder P] :
    congrOrderIso (OrderIso.refl P) = OrderIso.refl (TransferOrder P) :=
  DFunLike.ext _ _ fun _ ↦ ext_rel fun _ _ ↦ Iff.rfl

/-- Functoriality of `congrOrderIso` under composition of order isomorphisms. -/
theorem congrOrderIso_trans {P₁ P₂ P₃ : Type*}
    [PartialOrder P₁] [PartialOrder P₂] [PartialOrder P₃]
    (e₁ : P₁ ≃o P₂) (e₂ : P₂ ≃o P₃) :
    congrOrderIso (e₁.trans e₂) = (congrOrderIso e₁).trans (congrOrderIso e₂) :=
  DFunLike.ext _ _ fun _ ↦ ext_rel fun _ _ ↦ Iff.rfl

end FiniteAndCongr

section Saturation

/-- A transfer order `R` on a partial order `P` is saturated if whenever `x ≤ y ≤ z`, `R.rel x y`,
and `R.rel x z` hold, one also has `R.rel y z`. -/
@[expose]
def IsSaturated {P : Type*} [PartialOrder P] (R : TransferOrder P) : Prop :=
  ∀ {x y z : P}, x ≤ y → y ≤ z → R.rel x y → R.rel x z → R.rel y z

/-- Definitional expansion of `TransferOrder.IsSaturated`. -/
theorem isSaturated_def {P : Type*} [PartialOrder P] (R : TransferOrder P) :
    R.IsSaturated = ∀ {x y z : P}, x ≤ y → y ≤ z → R.rel x y → R.rel x z → R.rel y z :=
  rfl

/-- Equivalence characterization of `TransferOrder.IsSaturated`. -/
@[simp, grind =]
theorem isSaturated_iff {P : Type*} [PartialOrder P] (R : TransferOrder P) :
    R.IsSaturated ↔ ∀ {x y z : P}, x ≤ y → y ≤ z → R.rel x y → R.rel x z → R.rel y z :=
  Iff.rfl

/-- The discrete transfer order `⊥` is saturated. -/
theorem bot_isSaturated {P : Type*} [PartialOrder P] :
    (⊥ : TransferOrder P).IsSaturated := by
  intro _ _ _ _ _ hxy hxz
  exact hxy.symm.trans hxz

/-- The complete transfer order `⊤` is saturated. -/
theorem top_isSaturated {P : Type*} [PartialOrder P] :
    (⊤ : TransferOrder P).IsSaturated := by
  intro _ _ _ _ hyz _ _
  exact hyz

/-- Transport along an order isomorphism preserves and reflects saturation. -/
theorem congrOrderIso_isSaturated_iff {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) (R : TransferOrder P₁) :
    (congrOrderIso e R).IsSaturated ↔ R.IsSaturated := by
  refine ⟨fun h x y z hxy hyz hrxy hrxz ↦ ?_, fun h x y z hxy hyz hrxy hrxz ↦
    h (e.symm.monotone hxy) (e.symm.monotone hyz) hrxy hrxz⟩
  exact (congrOrderIso_apply_rel e R y z).mp
    (h (e.monotone hxy) (e.monotone hyz)
      ((congrOrderIso_apply_rel e R x y).mpr hrxy)
      ((congrOrderIso_apply_rel e R x z).mpr hrxz))

private lemma rel_of_le_of_rel_aux {P : Type*} [PartialOrder P] (R : TransferOrder P)
    {x y z : P} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : R.rel x z) : R.rel x y := by
  refine R.glb_closed hxz hyz ⟨fun u hu ↦ ?_, fun u hu ↦ hu (Set.mem_insert x {y})⟩
  rcases hu with rfl | rfl
  · exact le_rfl
  · exact hxy

/-- Saturation is equivalent to the full two-out-of-three property on composable triples
`x ≤ y ≤ z` in any partial order. -/
theorem isSaturated_iff_two_of_three {P : Type*} [PartialOrder P] (R : TransferOrder P) :
    R.IsSaturated ↔
      (∀ {x y z : P}, x ≤ y → y ≤ z → R.rel x y → R.rel y z → R.rel x z) ∧
      (∀ {x y z : P}, x ≤ y → y ≤ z → R.rel y z → R.rel x z → R.rel x y) ∧
      (∀ {x y z : P}, x ≤ y → y ≤ z → R.rel x y → R.rel x z → R.rel y z) :=
  ⟨fun h ↦ ⟨fun _ _ hxy hyz ↦ R.rel_trans hxy hyz,
      fun hxy hyz _ hxz ↦ rel_of_le_of_rel_aux R hxy hyz hxz, h⟩,
    fun ⟨_, _, h⟩ ↦ h⟩

/-- Saturated transfer order on `Fin (n + 1)` generated by a Boolean vector of covering steps. -/
def chainTransfer {n : ℕ} (v : Fin n → Bool) : TransferOrder (Fin (n + 1)) :=
  mkOfInf
    (fun x y ↦ x ≤ y ∧ ∀ k : Fin n, x.1 ≤ k.1 → k.1 < y.1 → v k = true)
    (fun h ↦ h.1)
    (fun _ ↦ ⟨le_rfl, fun _ hxk hkx ↦ (Nat.not_lt_of_ge hxk hkx).elim⟩)
    (fun {x y z} ⟨hxy, h1⟩ ⟨hyz, h2⟩ ↦ ⟨hxy.trans hyz, fun k hxk hkz ↦ by
      by_cases hky : k.1 < y.1
      · exact h1 k hxk hky
      · exact h2 k (Nat.le_of_not_lt hky) hkz⟩)
    (fun {x y z} ⟨_, h1⟩ hzy ↦ by
      rcases le_total x z with hxz | hzx
      · rw [inf_eq_left.mpr hxz]
        exact ⟨hxz, fun k hxk hkz ↦ h1 k hxk (lt_of_lt_of_le hkz hzy)⟩
      · rw [inf_eq_right.mpr hzx]
        exact ⟨le_rfl, fun _ hzk hkz ↦ (Nat.not_lt_of_ge hzk hkz).elim⟩)

/-- Definitional unfolding of the underlying relation of `chainTransfer`. -/
theorem chainTransfer_def {n : ℕ} (v : Fin n → Bool) :
    (chainTransfer v).rel =
      fun x y ↦ x ≤ y ∧ ∀ k : Fin n, x.1 ≤ k.1 → k.1 < y.1 → v k = true := by
  rfl

/-- Underlying relation of `TransferOrder.chainTransfer`. -/
@[simp, grind =]
theorem chainTransfer_rel {n : ℕ} (v : Fin n → Bool) (x y : Fin (n + 1)) :
    (chainTransfer v).rel x y ↔
      x ≤ y ∧ ∀ k : Fin n, x.1 ≤ k.1 → k.1 < y.1 → v k = true :=
  Iff.rfl

/-- Every `chainTransfer v` is saturated. -/
theorem chainTransfer_isSaturated {n : ℕ} (v : Fin n → Bool) :
    (chainTransfer v).IsSaturated := by
  intro x y z hxy hyz _ hxz
  rw [chainTransfer_rel] at hxz ⊢
  exact ⟨hyz, fun k hyk hkz ↦ hxz.2 k (Nat.le_trans (Fin.le_def.mp hxy) hyk) hkz⟩

private theorem rel_iff_steps_of_isSaturated {n : ℕ} {R : TransferOrder (Fin (n + 1))}
    (hR : R.IsSaturated) (x y : Fin (n + 1)) :
    R.rel x y ↔ x ≤ y ∧ ∀ k : Fin n, x.1 ≤ k.1 → k.1 < y.1 → R.rel k.castSucc k.succ := by
  refine ⟨fun hxy ↦ ⟨R.le_of_rel hxy, fun k hxk hky ↦ ?_⟩, fun ⟨hxy, hsteps⟩ ↦ ?_⟩
  · have hxks : x ≤ k.castSucc := Fin.le_def.mpr hxk
    have hkss : k.castSucc ≤ k.succ := Fin.castSucc_le_succ k
    have hksy : k.succ ≤ y := Fin.le_def.mpr hky
    exact hR hxks hkss (rel_of_le_of_rel_aux R hxks (hkss.trans hksy) hxy)
      (rel_of_le_of_rel_aux R (hxks.trans hkss) hksy hxy)
  · have haux : ∀ d : ℕ, ∀ z : Fin (n + 1), x ≤ z →
        (∀ k : Fin n, x.1 ≤ k.1 → k.1 < z.1 → R.rel k.castSucc k.succ) →
        z.1 = x.1 + d → R.rel x z := by
      intro d
      induction d with
      | zero => intro z _ _ hz; exact (Fin.ext (by omega) : x = z) ▸ R.rel_refl x
      | succ d ih =>
        intro z hxz hst hz
        let k : Fin n := ⟨x.1 + d, by have := z.isLt; omega⟩
        have hxk : x ≤ k.castSucc := Fin.le_def.mpr (by dsimp [k]; omega)
        have hkst : ∀ j : Fin n, x.1 ≤ j.1 → j.1 < k.castSucc.1 → R.rel j.castSucc j.succ :=
          fun j hj1 hj2 ↦ hst j hj1 (by change j.1 < x.1 + d at hj2; omega)
        have hsucc : k.succ = z := Fin.ext (by change (x.1 + d) + 1 = z.1; omega)
        exact R.rel_trans (ih k.castSucc hxk hkst rfl)
          (hsucc ▸ hst k (by dsimp [k]; omega) (by dsimp [k]; omega))
    exact haux (y.1 - x.1) y hxy hsteps (by have := Fin.le_def.mp hxy; omega)

/-- Bijection between saturated transfer orders on `Fin (n + 1)` and `Fin n → Bool`, recording
which covering relations `i ↦ i + 1` belong to the transfer order. -/
noncomputable def saturatedFinEquiv (n : ℕ) :
    { R : TransferOrder (Fin (n + 1)) // R.IsSaturated } ≃ (Fin n → Bool) where
  toFun R i := by classical exact decide (R.1.rel i.castSucc i.succ)
  invFun v := ⟨chainTransfer v, chainTransfer_isSaturated v⟩
  left_inv R := Subtype.ext <| ext_rel fun x y ↦ by
    classical
    dsimp only
    rw [chainTransfer_rel, rel_iff_steps_of_isSaturated R.2 x y]
    simp only [decide_eq_true_eq]
  right_inv v := funext fun i ↦ by
    classical
    dsimp only
    rw [chainTransfer_rel]
    cases hv : v i
    · simp only [decide_eq_false_iff_not, not_and, not_forall]
      exact fun _ ↦ ⟨i, le_rfl, Nat.lt_succ_self _, by simp [hv]⟩
    · simp only [decide_eq_true_iff]
      refine ⟨Fin.castSucc_le_succ i, fun k h1 h2 ↦ ?_⟩
      have hki : k = i :=
        Fin.ext (by change i.1 ≤ k.1 at h1; change k.1 < i.1 + 1 at h2; omega)
      exact hki ▸ hv

/-- Evaluation of `saturatedFinEquiv` on a covering step `i.castSucc → i.succ`. -/
@[simp]
theorem saturatedFinEquiv_apply_eq_true (n : ℕ)
    (R : { R : TransferOrder (Fin (n + 1)) // R.IsSaturated }) (i : Fin n) :
    saturatedFinEquiv n R i = true ↔ R.1.rel i.castSucc i.succ := by
  unfold saturatedFinEquiv
  classical
  simp

/-- Underlying transfer order of `(saturatedFinEquiv n).symm v`. -/
@[simp]
theorem saturatedFinEquiv_symm_apply_coe (n : ℕ) (v : Fin n → Bool) :
    ((saturatedFinEquiv n).symm v : TransferOrder (Fin (n + 1))) = chainTransfer v := by
  rfl

/-- `Fintype` instance on saturated transfer orders over a finite partial order. -/
noncomputable instance instFintypeSubtypeIsSaturated {P : Type*} [PartialOrder P] [Fintype P] :
    Fintype { R : TransferOrder P // R.IsSaturated } :=
  Fintype.ofFinite _

/-- There are exactly `2 ^ n` saturated transfer orders on the finite chain `Fin (n + 1)`. -/
theorem card_saturated_fin (n : ℕ) :
    Fintype.card { R : TransferOrder (Fin (n + 1)) // R.IsSaturated } = 2 ^ n := by
  rw [Fintype.card_congr (saturatedFinEquiv n), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

end Saturation

section Tamari

open PaperLib
open scoped PaperLib.BinaryTree

/-- Finset of elements `y : Fin (n + 1)` reachable from `k` under `R`. -/
noncomputable def upperFinset {n : ℕ} (R : TransferOrder (Fin (n + 1)))
    (k : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter (R.rel k)

/-- Membership characterization for `upperFinset R k`. -/
@[simp, grind =]
theorem mem_upperFinset_iff {n : ℕ} (R : TransferOrder (Fin (n + 1)))
    (k y : Fin (n + 1)) : y ∈ upperFinset R k ↔ R.rel k y := by
  unfold upperFinset
  classical
  simp

/-- Membership of `k` in `upperFinset R k`. -/
theorem mem_upperFinset_self {n : ℕ} (R : TransferOrder (Fin (n + 1))) (k : Fin (n + 1)) :
    k ∈ upperFinset R k :=
  (mem_upperFinset_iff R k k).mpr (R.rel_refl k)

/-- Greatest element `upperMax R k` reachable from `k` under `R`. -/
noncomputable def upperMax {n : ℕ} (R : TransferOrder (Fin (n + 1)))
    (k : Fin (n + 1)) : Fin (n + 1) :=
  (upperFinset R k).max' ⟨k, mem_upperFinset_self R k⟩

/-- Definitional expansion of `upperMax`. -/
theorem upperMax_def {n : ℕ} (R : TransferOrder (Fin (n + 1))) (k : Fin (n + 1)) :
    upperMax R k = (upperFinset R k).max' ⟨k, mem_upperFinset_self R k⟩ := by
  rfl

/-- Every `k : Fin (n + 1)` satisfies `k ≤ upperMax R k`. -/
theorem le_upperMax {n : ℕ} (R : TransferOrder (Fin (n + 1))) (k : Fin (n + 1)) :
    k ≤ upperMax R k :=
  Finset.le_max' _ k (mem_upperFinset_self R k)

/-- Every `k : Fin (n + 1)` is related to `upperMax R k`. -/
theorem rel_upperMax {n : ℕ} (R : TransferOrder (Fin (n + 1))) (k : Fin (n + 1)) :
    R.rel k (upperMax R k) :=
  (mem_upperFinset_iff R k _).mp (Finset.max'_mem _ ⟨k, mem_upperFinset_self R k⟩)

/-- Interval characterization `R.rel k j ↔ k ≤ j ∧ j ≤ upperMax R k` on `Fin (n + 1)`. -/
theorem rel_iff_le_upperMax {n : ℕ} (R : TransferOrder (Fin (n + 1)))
    (k j : Fin (n + 1)) : R.rel k j ↔ k ≤ j ∧ j ≤ upperMax R k := by
  refine ⟨fun h ↦ ⟨R.le_of_rel h, Finset.le_max' _ j ((mem_upperFinset_iff R k j).mpr h)⟩,
    fun ⟨hkj, hjm⟩ ↦ ?_⟩
  simpa only [inf_eq_left.mpr hkj] using R.inf_closed (rel_upperMax R k) hjm

private lemma upperMax_le_of_le {n : ℕ} (R : TransferOrder (Fin (n + 1)))
    {k j : Fin (n + 1)} (hkj : k ≤ j) (hjm : j ≤ upperMax R k) :
    upperMax R j ≤ upperMax R k :=
  ((rel_iff_le_upperMax R k (upperMax R j)).mp
    (R.rel_trans ((rel_iff_le_upperMax R k j).mpr ⟨hkj, hjm⟩) (rel_upperMax R j))).2

/-- Underlying coordinate function of the Pallo bracket vector associated to
`R : TransferOrder (Fin (n + 1))`. -/
noncomputable def toPalloVecFun {n : ℕ} (R : TransferOrder (Fin (n + 1)))
    (i : Fin (n + 1)) : ℕ :=
  (upperMax R i.rev).1 - i.rev.1

/-- Definitional expansion of `toPalloVecFun`. -/
theorem toPalloVecFun_def {n : ℕ} (R : TransferOrder (Fin (n + 1))) :
    toPalloVecFun R = fun i ↦ (upperMax R i.rev).1 - i.rev.1 := by
  rfl

/-- Evaluation of `toPalloVecFun R` at `i : Fin (n + 1)`. -/
@[simp, grind =]
theorem toPalloVecFun_apply {n : ℕ} (R : TransferOrder (Fin (n + 1))) (i : Fin (n + 1)) :
    toPalloVecFun R i = (upperMax R i.rev).1 - i.rev.1 := by
  rfl

/-- `toPalloVecFun R` satisfies `IsPalloVec`. -/
theorem isPalloVec_toPalloVecFun {n : ℕ} (R : TransferOrder (Fin (n + 1))) :
    IsPalloVec (toPalloVecFun R) := by
  rw [isPalloVec_iff]
  refine ⟨fun i ↦ ?_, fun i j hji hlj ↦ ?_⟩
  · have h1 := (upperMax R i.rev).isLt
    have h2 : i.rev.1 = n + 1 - (i.1 + 1) := Fin.val_rev i
    rw [toPalloVecFun_apply]
    omega
  · have hm_i : i.rev ≤ upperMax R i.rev := le_upperMax R i.rev
    have hm_j : j.rev ≤ upperMax R j.rev := le_upperMax R j.rev
    have hi_rev : i.rev.1 = n + 1 - (i.1 + 1) := Fin.val_rev i
    have hj_rev : j.rev.1 = n + 1 - (j.1 + 1) := Fin.val_rev j
    have hij_rev : i.rev ≤ j.rev := Fin.rev_le_rev.mpr hji
    have hm_i_lt := (upperMax R i.rev).isLt
    have hm_j_lt := (upperMax R j.rev).isLt
    have hm_i_le : i.rev.1 ≤ (upperMax R i.rev).1 := hm_i
    have hm_j_le : j.rev.1 ≤ (upperMax R j.rev).1 := hm_j
    rw [toPalloVecFun_apply] at hlj ⊢
    rw [toPalloVecFun_apply]
    have hjm : j.rev ≤ upperMax R i.rev := Fin.le_def.mpr (by omega)
    have hnest : (upperMax R j.rev).1 ≤ (upperMax R i.rev).1 :=
      upperMax_le_of_le R hij_rev hjm
    omega

/-- Bundled Pallo bracket vector associated to `R : TransferOrder (Fin (n + 1))`. -/
noncomputable def toPalloVec {n : ℕ} (R : TransferOrder (Fin (n + 1))) : PalloVec (n + 1) :=
  PalloVec.mk (toPalloVecFun R) (isPalloVec_toPalloVecFun R)

/-- Definitional expansion of `toPalloVec`. -/
theorem toPalloVec_def {n : ℕ} (R : TransferOrder (Fin (n + 1))) :
    toPalloVec R = PalloVec.mk (toPalloVecFun R) (isPalloVec_toPalloVecFun R) := by
  rfl

/-- Underlying function of `toPalloVec R`. -/
@[simp, grind =]
theorem val_toPalloVec {n : ℕ} (R : TransferOrder (Fin (n + 1))) :
    (toPalloVec R).1 = toPalloVecFun R := by
  rfl

/-- Transfer order on `Fin (n + 1)` reconstructed from a Pallo bracket vector. -/
def ofPalloVec {n : ℕ} (w : PalloVec (n + 1)) : TransferOrder (Fin (n + 1)) :=
  mkOfInf
    (fun x y ↦ x ≤ y ∧ y.1 ≤ x.1 + w.1 x.rev)
    (fun h ↦ h.1)
    (fun _ ↦ ⟨le_rfl, Nat.le_add_right _ _⟩)
    (fun {x y z} ⟨hxy, hyw⟩ ⟨hyz, hzw⟩ ↦ ⟨hxy.trans hyz, by
      have hj_le_i : y.rev ≤ x.rev := Fin.rev_le_rev.mpr hxy
      have hxrev : x.rev.1 = n + 1 - (x.1 + 1) := Fin.val_rev x
      have hyrev : y.rev.1 = n + 1 - (y.1 + 1) := Fin.val_rev y
      have hwx := w.le_index x.rev
      have hwy := w.le_index y.rev
      have hbr := w.bracket_le hj_le_i (by omega)
      omega⟩)
    (fun {x y z} ⟨_, hyw⟩ hzy ↦ by
      rcases le_total x z with hxz | hzx
      · rw [inf_eq_left.mpr hxz]
        exact ⟨hxz, Nat.le_trans (Fin.le_def.mp hzy) hyw⟩
      · rw [inf_eq_right.mpr hzx]
        exact ⟨le_rfl, Nat.le_add_right _ _⟩)

/-- Definitional unfolding of the underlying relation of `ofPalloVec`. -/
theorem ofPalloVec_def {n : ℕ} (w : PalloVec (n + 1)) :
    (ofPalloVec w).rel = fun x y ↦ x ≤ y ∧ y.1 ≤ x.1 + w.1 x.rev := by
  rfl

/-- Underlying relation of `TransferOrder.ofPalloVec`. -/
@[simp, grind =]
theorem ofPalloVec_rel {n : ℕ} (w : PalloVec (n + 1)) (x y : Fin (n + 1)) :
    (ofPalloVec w).rel x y ↔ x ≤ y ∧ y.1 ≤ x.1 + w.1 x.rev :=
  Iff.rfl

/-- Canonical order isomorphism identifying `TransferOrder (Fin (n + 1))` with the Tamari lattice
of Pallo bracket vectors `PalloVec (n + 1)`. -/
noncomputable def finOrderIsoPalloVec (n : ℕ) :
    TransferOrder (Fin (n + 1)) ≃o PalloVec (n + 1) where
  toFun := toPalloVec
  invFun := ofPalloVec
  left_inv R := ext_rel fun x y ↦ by
    rw [ofPalloVec_rel, rel_iff_le_upperMax R x y]
    simp only [val_toPalloVec, toPalloVecFun_apply, Fin.rev_rev]
    have hx : x.1 ≤ (upperMax R x).1 := le_upperMax R x
    exact ⟨fun ⟨hxy, hy⟩ ↦ ⟨hxy, Fin.le_def.mpr (by omega)⟩,
      fun ⟨hxy, hy⟩ ↦ ⟨hxy, by have : y.1 ≤ (upperMax R x).1 := hy; omega⟩⟩
  right_inv w := PalloVec.ext fun i ↦ by
    simp only [val_toPalloVec, toPalloVecFun_apply]
    have hirev : i.rev.1 = n + 1 - (i.1 + 1) := Fin.val_rev i
    have hwi : w.1 i ≤ i.1 := w.le_index i
    let y₀ : Fin (n + 1) := ⟨i.rev.1 + w.1 i, by omega⟩
    have hy₀_mem : y₀ ∈ upperFinset (ofPalloVec w) i.rev := by
      rw [mem_upperFinset_iff, ofPalloVec_rel, Fin.rev_rev]
      exact ⟨Fin.le_def.mpr (by dsimp [y₀]; omega), le_rfl⟩
    have hy₀_max : upperMax (ofPalloVec w) i.rev = y₀ := by
      refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_) (Finset.le_max' _ y₀ hy₀_mem)
      rw [mem_upperFinset_iff, ofPalloVec_rel, Fin.rev_rev] at hz
      exact Fin.le_def.mpr hz.2
    rw [hy₀_max]
    dsimp [y₀]
    omega
  map_rel_iff' {R S} := by
    simp only [Equiv.coe_fn_mk, PalloVec.le_def, val_toPalloVec, toPalloVecFun_apply]
    refine ⟨fun h x y hR ↦ ?_, fun h i ↦ ?_⟩
    · have hx := h x.rev
      rw [Fin.rev_rev] at hx
      have hr : x.1 ≤ (upperMax R x).1 := le_upperMax R x
      have hs : x.1 ≤ (upperMax S x).1 := le_upperMax S x
      have hxy := (rel_iff_le_upperMax R x y).mp hR
      have hy_le : y.1 ≤ (upperMax R x).1 := hxy.2
      exact (rel_iff_le_upperMax S x y).mpr ⟨hxy.1, Fin.le_def.mpr (by omega)⟩
    · exact Nat.sub_le_sub_right
        (Fin.le_def.mp ((rel_iff_le_upperMax S i.rev (upperMax R i.rev)).mp
          (h (rel_upperMax R i.rev))).2) i.rev.1

/-- Forward evaluation of `finOrderIsoPalloVec`. -/
@[simp]
theorem finOrderIsoPalloVec_apply (n : ℕ) (R : TransferOrder (Fin (n + 1))) :
    finOrderIsoPalloVec n R = toPalloVec R := by
  rfl

/-- Inverse evaluation of `finOrderIsoPalloVec`. -/
@[simp]
theorem finOrderIsoPalloVec_symm_apply (n : ℕ) (w : PalloVec (n + 1)) :
    (finOrderIsoPalloVec n).symm w = ofPalloVec w := by
  rfl

/-- Canonical order isomorphism identifying `TransferOrder (Fin (n + 1))` with the Tamari lattice
on rooted binary trees with `n + 1` internal nodes. -/
noncomputable def finOrderIsoTrees (n : ℕ) :
    TransferOrder (Fin (n + 1)) ≃o BinaryTree.treesOfNumNodesEq (n + 1) :=
  (finOrderIsoPalloVec n).trans (BinaryTree.treesOrderIsoPalloVec (n + 1)).symm

/-- Definitional expansion of `finOrderIsoTrees`. -/
theorem finOrderIsoTrees_def (n : ℕ) :
    finOrderIsoTrees n =
      (finOrderIsoPalloVec n).trans (BinaryTree.treesOrderIsoPalloVec (n + 1)).symm := by
  rfl

/-- The number of transfer orders on the finite chain `Fin (n + 1)` equals the `(n + 1)`-st
Catalan number `catalan (n + 1)`. -/
theorem card_transferOrder_fin (n : ℕ) :
    Fintype.card (TransferOrder (Fin (n + 1))) = catalan (n + 1) := by
  rw [Fintype.card_congr (finOrderIsoPalloVec n).toEquiv, PalloVec.card_eq_catalan]

end Tamari

section Witnesses

/-- Any partial order with a strict comparison `a < b` supports a nontrivial type of transfer
orders (`⊥ ≠ ⊤`). -/
theorem nontrivial_of_exists_lt {P : Type*} [PartialOrder P] (h : ∃ a b : P, a < b) :
    Nontrivial (TransferOrder P) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨⟨⊥, ⊤, fun heq ↦ hab.ne ?_⟩⟩
  exact (bot_rel a b).mp (heq ▸ ((top_rel a b).mpr hab.le))

/-- `TransferOrder (Fin 2 × Fin 2)` is nontrivial. -/
instance instNontrivialFinTwoProd : Nontrivial (TransferOrder (Fin 2 × Fin 2)) :=
  nontrivial_of_exists_lt ⟨(0, 0), (1, 1), lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩⟩

/-- Witness of a non-saturated transfer order on `Fin 3` (`0 R 1`, `0 R 2`, `¬ 1 R 2`). -/
theorem exists_not_isSaturated_fin_three :
    ∃ R : TransferOrder (Fin 3), ¬ R.IsSaturated := by
  let R : TransferOrder (Fin 3) :=
    mkOfInf (fun x y ↦ x = y ∨ x = 0)
      (fun {x y} h ↦ h.elim (fun hxy ↦ hxy ▸ le_rfl) (fun hx ↦ hx ▸ Fin.zero_le y))
      (fun _ ↦ Or.inl rfl)
      (fun {_ _ _} hxy hyz ↦ hxy.elim (fun h ↦ h ▸ hyz) (fun h ↦ Or.inr h))
      (fun {x y z} hxy hzy ↦ hxy.elim
        (fun h ↦ by subst h; rw [inf_eq_right.mpr hzy]; exact Or.inl rfl)
        (fun h ↦ by subst h; rw [inf_eq_left.mpr (Fin.zero_le z)]; exact Or.inr rfl))
  refine ⟨R, fun hsat ↦ ?_⟩
  have h12 : R.rel 1 2 := hsat (x := 0) (y := 1) (z := 2) (by decide) (by decide)
    (Or.inr rfl) (Or.inr rfl)
  rw [mkOfInf_rel] at h12
  rcases h12 with h | h <;> simp at h

/-- Concrete count on `Fin 3`: `5` total transfer orders (`catalan 3 = 5`). -/
theorem card_transferOrder_fin_three : Fintype.card (TransferOrder (Fin 3)) = 5 := by
  rw [card_transferOrder_fin 2, catalan_succ, Fin.sum_univ_three]
  simp [catalan_succ]

/-- Concrete count of saturated transfer orders on `Fin 3`: `2 ^ 2 = 4`. -/
theorem card_saturated_fin_three :
    Fintype.card { R : TransferOrder (Fin 3) // R.IsSaturated } = 4 := by
  rw [card_saturated_fin 2]
  norm_num

end Witnesses

end Order.TransferOrder
