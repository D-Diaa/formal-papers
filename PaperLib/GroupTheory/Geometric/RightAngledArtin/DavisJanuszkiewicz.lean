module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Davis--Januszkiewicz Finite-Index Normal Embedding

For a simple graph `Γ : SimpleGraph V`, this file constructs the Davis--Januszkiewicz simple graph
`Γ.davisJanuszkiewiczGraph` (`Ω_Γ`) on `V ⊕ V` and the coordinatewise generator-inversion action
`Γ.inversionAction : Multiplicative (V → ZMod 2) →* MulAut Γ.RightAngledArtinGroup`.

For finite vertex types `V`, we establish the explicit group isomorphism
`Γ.davisJanuszkiewiczEquiv :
  Γ.RightAngledArtinGroup ⋊[Γ.inversionAction] Multiplicative (V → ZMod 2) ≃*
    Γ.davisJanuszkiewiczGraph.RightAngledCoxeterGroup`,
embedding `A(Γ)` via `Γ.davisJanuszkiewiczHom` as a normal subgroup of finite index
`2 ^ Fintype.card V` in the Right-Angled Coxeter Group `W(Ω_Γ)`.

## Main declarations

* `SimpleGraph.davisJanuszkiewiczAdj`, `SimpleGraph.davisJanuszkiewiczGraph`: the
  Davis--Januszkiewicz simple graph `Ω_Γ` on `V ⊕ V`.
* `SimpleGraph.inversionAction`: coordinatewise generator-inversion action of
  `Multiplicative (V → ZMod 2)` on `Γ.RightAngledArtinGroup`.
* `SimpleGraph.davisJanuszkiewiczHom`, `SimpleGraph.davisJanuszkiewiczInrHom`: canonical
  homomorphisms from `A(Γ)` and `Multiplicative (V → ZMod 2)` into `W(Ω_Γ)`.
* `SimpleGraph.davisJanuszkiewiczEquiv`: the Davis--Januszkiewicz semidirect product isomorphism
  `A(Γ) ⋊ (ℤ/2ℤ)^V ≃* W(Ω_Γ)`.
* `SimpleGraph.davisJanuszkiewiczProjHom`, `SimpleGraph.range_davisJanuszkiewiczHom_eq_ker`,
  `SimpleGraph.index_range_davisJanuszkiewiczHom`, `SimpleGraph.davisJanuszkiewiczHom_injective`,
  `SimpleGraph.normal_range_davisJanuszkiewiczHom`: injectivity, normality, and finite index
  `2 ^ Fintype.card V` of `A(Γ)` in `W(Ω_Γ)`.
-/

public section

noncomputable section

namespace SimpleGraph

/-! ### Davis--Januszkiewicz finite-index normal embedding into a Right-Angled Coxeter Group -/

section DavisJanuszkiewicz

/-- Adjacency relation on `V ⊕ V` (`Sum.inl v` for `s_v`, `Sum.inr v` for `t_v`) for the
Davis--Januszkiewicz graph `Ω_Γ`. -/
def davisJanuszkiewiczAdj {V : Type*} (Γ : SimpleGraph V) : V ⊕ V → V ⊕ V → Prop
  | Sum.inl u, Sum.inl v => Γ.Adj u v
  | Sum.inl u, Sum.inr v => u ≠ v
  | Sum.inr u, Sum.inl v => u ≠ v
  | Sum.inr u, Sum.inr v => u ≠ v

/-- The Davis--Januszkiewicz simple graph `Ω_Γ` on `V ⊕ V` associated to `Γ : SimpleGraph V`:
`s_u` (`Sum.inl u`) and `s_v` (`Sum.inl v`) are adjacent iff `Γ.Adj u v`, while `t_u` (`Sum.inr u`)
is adjacent to `t_v` (`Sum.inr v`) and to `s_v` (`Sum.inl v`) whenever `u ≠ v`. -/
def davisJanuszkiewiczGraph {V : Type*} (Γ : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj := Γ.davisJanuszkiewiczAdj
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by
    rintro (v | v) h
    · exact Γ.loopless.irrefl v h
    · exact h rfl⟩

/-- Definitional adjacency characterization for `Γ.davisJanuszkiewiczGraph`. -/
theorem davisJanuszkiewiczGraph_def {V : Type*} (Γ : SimpleGraph V) (x y : V ⊕ V) :
    Γ.davisJanuszkiewiczGraph.Adj x y ↔ Γ.davisJanuszkiewiczAdj x y := Iff.rfl

/-- Adjacency between `Sum.inl u` and `Sum.inl v` in `Ω_Γ` is `Γ.Adj u v`. -/
@[simp, grind =]
theorem davisJanuszkiewiczGraph_adj_inl_inl {V : Type*} (Γ : SimpleGraph V) (u v : V) :
    Γ.davisJanuszkiewiczGraph.Adj (Sum.inl u) (Sum.inl v) ↔ Γ.Adj u v := Iff.rfl

/-- Adjacency between `Sum.inl u` and `Sum.inr v` in `Ω_Γ` is `u ≠ v`. -/
@[simp, grind =]
theorem davisJanuszkiewiczGraph_adj_inl_inr {V : Type*} (Γ : SimpleGraph V) (u v : V) :
    Γ.davisJanuszkiewiczGraph.Adj (Sum.inl u) (Sum.inr v) ↔ u ≠ v := Iff.rfl

/-- Adjacency between `Sum.inr u` and `Sum.inl v` in `Ω_Γ` is `u ≠ v`. -/
@[simp, grind =]
theorem davisJanuszkiewiczGraph_adj_inr_inl {V : Type*} (Γ : SimpleGraph V) (u v : V) :
    Γ.davisJanuszkiewiczGraph.Adj (Sum.inr u) (Sum.inl v) ↔ u ≠ v := Iff.rfl

/-- Adjacency between `Sum.inr u` and `Sum.inr v` in `Ω_Γ` is `u ≠ v`. -/
@[simp, grind =]
theorem davisJanuszkiewiczGraph_adj_inr_inr {V : Type*} (Γ : SimpleGraph V) (u v : V) :
    Γ.davisJanuszkiewiczGraph.Adj (Sum.inr u) (Sum.inr v) ↔ u ≠ v := Iff.rfl

private def zmodSign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma zmodSign_zero : zmodSign 0 = 1 := rfl

private lemma zmodSign_add (a b : ZMod 2) :
    zmodSign (a + b) = zmodSign a * zmodSign b := by
  fin_cases a <;> fin_cases b <;> decide

private def inversionEnd {V : Type*} (Γ : SimpleGraph V) (k : V → ZMod 2) :
    Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup :=
  Γ.raagLift (fun v ↦ Γ.raagGen v ^ zmodSign (k v)) fun h ↦
    (Γ.commute_raagGen_of_adj h).zpow_zpow _ _

private lemma inversionEnd_raagGen {V : Type*} (Γ : SimpleGraph V) (k : V → ZMod 2) (v : V) :
    inversionEnd Γ k (Γ.raagGen v) = Γ.raagGen v ^ zmodSign (k v) :=
  Γ.raagLift_raagGen _ (fun h ↦ (Γ.commute_raagGen_of_adj h).zpow_zpow _ _) v

private lemma inversionEnd_zero {V : Type*} (Γ : SimpleGraph V) :
    inversionEnd Γ 0 = MonoidHom.id _ := by
  apply Γ.raag_hom_ext; intro v
  simp [inversionEnd_raagGen, zmodSign_zero]

private lemma inversionEnd_comp {V : Type*} (Γ : SimpleGraph V) (k₁ k₂ : V → ZMod 2) :
    (inversionEnd Γ k₁).comp (inversionEnd Γ k₂) = inversionEnd Γ (k₁ + k₂) := by
  apply Γ.raag_hom_ext; intro v
  simp [inversionEnd_raagGen, zmodSign_add, zpow_mul]

private lemma zmodTwo_fun_add_self {V : Type*} (k : V → ZMod 2) : k + k = 0 := by
  ext v
  exact CharTwo.add_self_eq_zero (k v)

/-- Action of `Multiplicative (V → ZMod 2)` by coordinatewise generator-inversion automorphisms on
the Right-Angled Artin Group `A(Γ)`. -/
def inversionAction {V : Type*} (Γ : SimpleGraph V) :
    Multiplicative (V → ZMod 2) →* MulAut Γ.RightAngledArtinGroup where
  toFun k :=
    MonoidHom.toMulEquiv (inversionEnd Γ k.toAdd) (inversionEnd Γ k.toAdd)
      (by rw [inversionEnd_comp, zmodTwo_fun_add_self, inversionEnd_zero])
      (by rw [inversionEnd_comp, zmodTwo_fun_add_self, inversionEnd_zero])
  map_one' := by
    ext x; simpa [MonoidHom.toMulEquiv] using DFunLike.congr_fun (inversionEnd_zero Γ) x
  map_mul' k₁ k₂ := by
    ext x
    simpa [MonoidHom.toMulEquiv, toAdd_mul] using
      (DFunLike.congr_fun (inversionEnd_comp Γ k₁.toAdd k₂.toAdd) x).symm

/-- Action of `Γ.inversionAction k` on a standard generator `Γ.raagGen v`. -/
theorem inversionAction_def {V : Type*} (Γ : SimpleGraph V)
    (k : Multiplicative (V → ZMod 2)) (v : V) :
    Γ.inversionAction k (Γ.raagGen v) =
      if k.toAdd v = 0 then Γ.raagGen v else (Γ.raagGen v)⁻¹ := by
  change inversionEnd Γ k.toAdd (Γ.raagGen v) = _
  rw [inversionEnd_raagGen]
  by_cases hv : k.toAdd v = 0
  · simp [hv, zmodSign_zero]
  · simp [zmodSign, hv]

/-- When `k.toAdd v = 0`, `Γ.inversionAction k` fixes `Γ.raagGen v`. -/
@[simp, grind =]
theorem inversionAction_raagGen_of_eq_zero {V : Type*} (Γ : SimpleGraph V)
    (k : Multiplicative (V → ZMod 2)) {v : V} (hv : k.toAdd v = 0) :
    Γ.inversionAction k (Γ.raagGen v) = Γ.raagGen v := by
  rw [inversionAction_def, ite_eq_left hv]

/-- When `k.toAdd v ≠ 0`, `Γ.inversionAction k` inverts `Γ.raagGen v`. -/
@[simp, grind =]
theorem inversionAction_raagGen_of_ne_zero {V : Type*} (Γ : SimpleGraph V)
    (k : Multiplicative (V → ZMod 2)) {v : V} (hv : k.toAdd v ≠ 0) :
    Γ.inversionAction k (Γ.raagGen v) = (Γ.raagGen v)⁻¹ := by
  rw [inversionAction_def, ite_eq_right hv]

private lemma zmodTerm_comm {V G : Type*} [Group G] (f : V → G)
    (hcomm : ∀ u v, u ≠ v → Commute (f u) (f v)) (k₁ k₂ : V → ZMod 2) {u v : V} (huv : u ≠ v) :
    Commute (if k₁ u = 0 then 1 else f u) (if k₂ v = 0 then 1 else f v) := by
  split_ifs <;> simp [hcomm u v huv]

private lemma zmodTerm_add {G : Type*} [Group G] (g : G) (hg : g * g = 1) (a b : ZMod 2) :
    (if a + b = 0 then 1 else g) = (if a = 0 then 1 else g) * (if b = 0 then 1 else g) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hab : a + b = 0 := by
        have h : a = b := (Fin.eq_one_of_ne_zero a ha).trans (Fin.eq_one_of_ne_zero b hb).symm
        exact h ▸ CharTwo.add_self_eq_zero b
      simp [ha, hb, hab, hg]

private def zmodProdLift {V G : Type*} [Fintype V] [Group G] (f : V → G)
    (hcomm : ∀ u v, u ≠ v → Commute (f u) (f v))
    (hsq : ∀ u, f u * f u = 1) : Multiplicative (V → ZMod 2) →* G where
  toFun k := Finset.univ.noncommProd (fun u ↦ if k.toAdd u = 0 then 1 else f u)
    (fun _ _ _ _ huv ↦ zmodTerm_comm f hcomm k.toAdd k.toAdd huv)
  map_one' := by
    simpa using Finset.noncommProd_eq_pow_card (Finset.univ : Finset V) (fun _ ↦ (1 : G))
      (fun _ _ _ _ _ ↦ Commute.one_left 1) 1 (fun _ _ ↦ rfl)
  map_mul' k₁ k₂ := by
    rw [← Finset.noncommProd_mul_distrib _ _
      (fun _ _ _ _ huv ↦ zmodTerm_comm f hcomm k₁.toAdd k₁.toAdd huv)
      (fun _ _ _ _ huv ↦ zmodTerm_comm f hcomm k₂.toAdd k₂.toAdd huv)
      (fun _ _ _ _ huv ↦ zmodTerm_comm f hcomm k₂.toAdd k₁.toAdd huv)]
    refine Finset.noncommProd_congr rfl (fun u _ ↦ ?_) _
    exact zmodTerm_add (f u) (hsq u) (k₁.toAdd u) (k₂.toAdd u)

private lemma zmodProdLift_single {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    (f : V → G) (hcomm : ∀ u v, u ≠ v → Commute (f u) (f v))
    (hsq : ∀ u, f u * f u = 1) (v : V) :
    zmodProdLift f hcomm hsq (Multiplicative.ofAdd (Pi.single v (1 : ZMod 2))) = f v := by
  simp only [zmodProdLift, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  have hs : (Finset.univ : Finset V) = insert v (Finset.univ.erase v) :=
    (Finset.insert_erase (Finset.mem_univ v)).symm
  let p : V → ZMod 2 := Pi.single v 1
  let g : V → G := fun x ↦ if p x = 0 then 1 else f x
  have hcomm_u : (↑(Finset.univ : Finset V) : Set V).Pairwise (Function.onFun Commute g) :=
    fun _ _ _ _ huv ↦ zmodTerm_comm f hcomm p p huv
  have hcomm_ins :
      (↑(insert v (Finset.univ.erase v)) : Set V).Pairwise (Function.onFun Commute g) :=
    hs ▸ hcomm_u
  change Finset.univ.noncommProd g hcomm_u = f v
  rw [Finset.noncommProd_congr hs (fun _ _ ↦ rfl) hcomm_u,
    Finset.noncommProd_insert_of_notMem _ _ _ hcomm_ins (Finset.notMem_erase v _)]
  rw [(Finset.noncommProd_eq_pow_card _ _ _ 1 (fun u hu ↦ by
      simp [g, p, Finset.ne_of_mem_erase hu])).trans (one_pow _)]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [g, p, h10]

private lemma mem_closure_single_zmodTwo {V : Type*} [Finite V] [DecidableEq V]
    (k : Multiplicative (V → ZMod 2)) :
    k ∈ Subgroup.closure
      (Set.range fun v : V ↦ Multiplicative.ofAdd (Pi.single v (1 : ZMod 2))) := by
  cases nonempty_fintype V
  have hprod : k = ∏ v : V,
      Multiplicative.ofAdd (if k.toAdd v = 0 then 0 else Pi.single v (1 : ZMod 2)) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    ext u
    simp only [toAdd_ofAdd, Finset.sum_apply]
    have hsum : ∀ x ∈ (Finset.univ : Finset V),
        (if k.toAdd x = 0 then (0 : V → ZMod 2) else Pi.single x 1) u =
          if x = u then k.toAdd u else 0 := by
      intro x _
      by_cases hxu : x = u
      · subst hxu
        by_cases hx : k.toAdd x = 0
        · simp [hx]
        · rw [ite_eq_right hx, Pi.single_eq_same, ite_eq_left rfl]
          exact (Fin.eq_one_of_ne_zero _ hx).symm
      · by_cases hx : k.toAdd x = 0 <;> simp [hx, hxu]
    simp [Finset.sum_congr rfl hsum]
  rw [hprod]
  refine prod_mem fun v _ ↦ ?_
  split_ifs
  · simp
  · exact Subgroup.subset_closure ⟨v, rfl⟩

private lemma zmodTwo_hom_ext {V G : Type*} [Finite V] [Group G]
    {φ ψ : Multiplicative (V → ZMod 2) →* G}
    (h : ∀ [DecidableEq V] (v : V),
      φ (Multiplicative.ofAdd (Pi.single v (1 : ZMod 2))) =
        ψ (Multiplicative.ofAdd (Pi.single v (1 : ZMod 2)))) :
    φ = ψ := by
  classical
  cases nonempty_fintype V
  refine MonoidHom.ext fun k ↦ ?_
  exact Subgroup.closure_induction (fun _ ⟨v, hv⟩ ↦ hv ▸ h v) (by simp)
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
    (mem_closure_single_zmodTwo k)

private lemma djGen_comm {V : Type*} (Γ : SimpleGraph V) {u v : V} (huv : Γ.Adj u v) :
    Commute
      (Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inl u) *
        Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr u))
      (Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inl v) *
        Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr v)) := by
  have hne : u ≠ v := huv.ne
  have hss := Γ.davisJanuszkiewiczGraph.commute_racgSimple_of_adj
    (Γ.davisJanuszkiewiczGraph_adj_inl_inl u v |>.mpr huv)
  have hst := Γ.davisJanuszkiewiczGraph.commute_racgSimple_of_adj
    (Γ.davisJanuszkiewiczGraph_adj_inl_inr u v |>.mpr hne)
  have hts := Γ.davisJanuszkiewiczGraph.commute_racgSimple_of_adj
    (Γ.davisJanuszkiewiczGraph_adj_inr_inl u v |>.mpr hne)
  have htt := Γ.davisJanuszkiewiczGraph.commute_racgSimple_of_adj
    (Γ.davisJanuszkiewiczGraph_adj_inr_inr u v |>.mpr hne)
  exact (hss.mul_right hst).mul_left (hts.mul_right htt)

/-- The canonical homomorphism `A(Γ) →* W(Ω_Γ)` sending each generator `v` to `s_v * t_v`. -/
def davisJanuszkiewiczHom {V : Type*} (Γ : SimpleGraph V) :
    Γ.RightAngledArtinGroup →* Γ.davisJanuszkiewiczGraph.RightAngledCoxeterGroup :=
  Γ.raagLift
    (fun v ↦ Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inl v) *
      Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr v))
    fun huv ↦ djGen_comm Γ huv

/-- `Γ.davisJanuszkiewiczHom` sends each generator `Γ.raagGen v` to `s_v * t_v`. -/
@[simp, grind =]
theorem davisJanuszkiewiczHom_raagGen {V : Type*} (Γ : SimpleGraph V) (v : V) :
    Γ.davisJanuszkiewiczHom (Γ.raagGen v) =
      Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inl v) *
        Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr v) :=
  Γ.raagLift_raagGen _ (fun huv ↦ djGen_comm Γ huv) v

private def djInvGen {V : Type*} (Γ : SimpleGraph V) : V ⊕ V →
    Γ.RightAngledArtinGroup ⋊[Γ.inversionAction] Multiplicative (V → ZMod 2) := by
  classical
  exact Sum.elim
    (fun v ↦ ⟨Γ.raagGen v, Multiplicative.ofAdd (Pi.single v 1)⟩)
    (fun v ↦ ⟨1, Multiplicative.ofAdd (Pi.single v 1)⟩)

private lemma djInvGen_sq {V : Type*} (Γ : SimpleGraph V) (x : V ⊕ V) :
    djInvGen Γ x * djInvGen Γ x = 1 := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases x with v | v
  · have hv0 :
        (Multiplicative.ofAdd (Pi.single v (1 : ZMod 2) : V → ZMod 2)).toAdd v ≠ 0 := by
      simp [h10]
    ext
    · simp [djInvGen, SemidirectProduct.mul_left,
        Γ.inversionAction_raagGen_of_ne_zero _ hv0]
    · simp [djInvGen, SemidirectProduct.mul_right, ← ofAdd_add, zmodTwo_fun_add_self]
  · ext
    · simp [djInvGen]
    · simp [djInvGen, SemidirectProduct.mul_right, ← ofAdd_add, zmodTwo_fun_add_self]

private lemma djInvGen_comm {V : Type*} (Γ : SimpleGraph V) {x y : V ⊕ V}
    (h : Γ.davisJanuszkiewiczGraph.Adj x y) :
    Commute (djInvGen Γ x) (djInvGen Γ y) := by
  classical
  rw [commute_iff_eq]
  rcases x with u | u <;> rcases y with v | v
  · have huv : Γ.Adj u v := h
    have hne : u ≠ v := huv.ne
    have hvu :
        (Multiplicative.ofAdd (Pi.single u (1 : ZMod 2) : V → ZMod 2)).toAdd v = 0 := by
      simp [Pi.single_eq_of_ne hne.symm]
    have huv0 :
        (Multiplicative.ofAdd (Pi.single v (1 : ZMod 2) : V → ZMod 2)).toAdd u = 0 := by
      simp [Pi.single_eq_of_ne hne]
    ext
    · simp only [djInvGen, Sum.elim_inl, SemidirectProduct.mul_left,
        Γ.inversionAction_raagGen_of_eq_zero _ hvu,
        Γ.inversionAction_raagGen_of_eq_zero _ huv0]
      exact (Γ.commute_raagGen_of_adj huv).eq
    · simp [djInvGen, SemidirectProduct.mul_right, ← ofAdd_add, add_comm]
  · have hne : u ≠ v := h
    have huv0 :
        (Multiplicative.ofAdd (Pi.single v (1 : ZMod 2) : V → ZMod 2)).toAdd u = 0 := by
      simp [Pi.single_eq_of_ne hne]
    ext
    · simp [djInvGen, SemidirectProduct.mul_left,
        Γ.inversionAction_raagGen_of_eq_zero _ huv0]
    · simp [djInvGen, SemidirectProduct.mul_right, ← ofAdd_add, add_comm]
  · have hne : u ≠ v := h
    have hvu :
        (Multiplicative.ofAdd (Pi.single u (1 : ZMod 2) : V → ZMod 2)).toAdd v = 0 := by
      simp [Pi.single_eq_of_ne hne.symm]
    ext
    · simp [djInvGen, SemidirectProduct.mul_left,
        Γ.inversionAction_raagGen_of_eq_zero _ hvu]
    · simp [djInvGen, SemidirectProduct.mul_right, ← ofAdd_add, add_comm]
  · ext
    · simp [djInvGen]
    · simp [djInvGen, SemidirectProduct.mul_right, ← ofAdd_add, add_comm]

section FiniteDJ

variable {V : Type*} [Fintype V] (Γ : SimpleGraph V)

/-- Homomorphism `(ℤ/2ℤ)^V →* W(Ω_Γ)` sending the `v`-th basis element `e_v` to `t_v`. -/
def davisJanuszkiewiczInrHom :
    Multiplicative (V → ZMod 2) →* Γ.davisJanuszkiewiczGraph.RightAngledCoxeterGroup :=
  zmodProdLift
    (fun v ↦ Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr v))
    (fun u v huv ↦ Γ.davisJanuszkiewiczGraph.commute_racgSimple_of_adj
      (Γ.davisJanuszkiewiczGraph_adj_inr_inr u v |>.mpr huv))
    (fun v ↦ Γ.davisJanuszkiewiczGraph.racgSimple_mul_self (Sum.inr v))

/-- `Γ.davisJanuszkiewiczInrHom` sends the `v`-th standard basis element of `(ℤ/2ℤ)^V` to `t_v`.
-/
@[simp, grind =]
theorem davisJanuszkiewiczInrHom_single [DecidableEq V] (v : V) :
    Γ.davisJanuszkiewiczInrHom (Multiplicative.ofAdd (Pi.single v (1 : ZMod 2))) =
      Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr v) :=
  zmodProdLift_single _ _ _ v

private lemma davisJanuszkiewicz_conj_compat (k : Multiplicative (V → ZMod 2)) :
    Γ.davisJanuszkiewiczHom.comp (Γ.inversionAction k).toMonoidHom =
      (MulAut.conj (Γ.davisJanuszkiewiczInrHom k)).toMonoidHom.comp Γ.davisJanuszkiewiczHom := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hgen : ∀ w : V,
      Γ.davisJanuszkiewiczHom.comp
          (Γ.inversionAction (Multiplicative.ofAdd (Pi.single w (1 : ZMod 2)))).toMonoidHom =
        (MulAut.conj (Γ.davisJanuszkiewiczInrHom
          (Multiplicative.ofAdd (Pi.single w (1 : ZMod 2))))).toMonoidHom.comp
            Γ.davisJanuszkiewiczHom := by
    intro w
    apply Γ.raag_hom_ext
    intro v
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      davisJanuszkiewiczInrHom_single, davisJanuszkiewiczHom_raagGen, racgSimple_inv]
    by_cases hvw : v = w
    · subst hvw
      rw [inversionAction_raagGen_of_ne_zero Γ _ (by simp [h10])]
      simp [map_inv, mul_inv_rev, mul_assoc]
    · rw [inversionAction_raagGen_of_eq_zero Γ _ (by simp [Pi.single_eq_of_ne hvw]),
        davisJanuszkiewiczHom_raagGen]
      have hts := Γ.davisJanuszkiewiczGraph.commute_racgSimple_of_adj
        (Γ.davisJanuszkiewiczGraph_adj_inr_inl w v |>.mpr (Ne.symm hvw))
      have htt := Γ.davisJanuszkiewiczGraph.commute_racgSimple_of_adj
        (Γ.davisJanuszkiewiczGraph_adj_inr_inr w v |>.mpr (Ne.symm hvw))
      have hcomm_prod : Commute (Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr w))
          (Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inl v) *
            Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr v)) :=
        hts.mul_right htt
      rw [hcomm_prod.eq, mul_assoc, Γ.davisJanuszkiewiczGraph.racgSimple_mul_self, mul_one]
  refine Subgroup.closure_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ hgen w) ?_ ?_ ?_
    (mem_closure_single_zmodTwo k)
  · refine MonoidHom.ext fun a ↦ ?_
    simp
  · intro x y _ _ hx hy
    refine MonoidHom.ext fun a ↦ ?_
    have hx' := DFunLike.congr_fun hx (Γ.inversionAction y a)
    have hy' := DFunLike.congr_fun hy a
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx' hy' ⊢
    rw [map_mul, MulAut.mul_apply, hx', hy', map_mul, mul_inv_rev]
    group
  · intro x _ hx
    refine MonoidHom.ext fun a ↦ ?_
    have hx' := DFunLike.congr_fun hx ((Γ.inversionAction x)⁻¹ a)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx' ⊢
    have hcancel : Γ.inversionAction x ((Γ.inversionAction x)⁻¹ a) = a := by
      rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
    rw [hcancel] at hx'
    rw [map_inv, map_inv, hx']
    group

/-- **Davis--Januszkiewicz Isomorphism**: for any finite simple graph `Γ`, the semidirect product
`A(Γ) ⋊ (ℤ/2ℤ)^V` (with `(ℤ/2ℤ)^V` acting by coordinatewise generator inversion) is canonically
isomorphic to the Right-Angled Coxeter Group `W(Ω_Γ)` of the Davis--Januszkiewicz graph `Ω_Γ`. -/
def davisJanuszkiewiczEquiv :
    (Γ.RightAngledArtinGroup ⋊[Γ.inversionAction] Multiplicative (V → ZMod 2)) ≃*
      Γ.davisJanuszkiewiczGraph.RightAngledCoxeterGroup :=
  MonoidHom.toMulEquiv
    (SemidirectProduct.lift Γ.davisJanuszkiewiczHom Γ.davisJanuszkiewiczInrHom
      Γ.davisJanuszkiewicz_conj_compat)
    (Γ.davisJanuszkiewiczGraph.racgLift (djInvGen Γ) (djInvGen_sq Γ) (djInvGen_comm Γ))
    (by
      classical
      apply SemidirectProduct.hom_ext
      · apply Γ.raag_hom_ext
        intro v
        simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inl, davisJanuszkiewiczHom_raagGen,
          map_mul, racgLift_racgSimple, MonoidHom.id_apply]
        ext
        · simp [djInvGen]
        · simp [djInvGen, SemidirectProduct.mul_right, ← ofAdd_add, zmodTwo_fun_add_self]
      · refine zmodTwo_hom_ext fun v ↦ ?_
        simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inr,
          davisJanuszkiewiczInrHom_single, racgLift_racgSimple, MonoidHom.id_apply]
        ext u
        · simp [djInvGen]
        · dsimp [djInvGen]
          by_cases huv : u = v <;> simp [huv])
    (by
      classical
      apply Γ.davisJanuszkiewiczGraph.racg_hom_ext
      rintro (v | v)
      · rw [MonoidHom.comp_apply, Γ.davisJanuszkiewiczGraph.racgLift_racgSimple]
        simp [djInvGen, mul_assoc]
      · rw [MonoidHom.comp_apply, Γ.davisJanuszkiewiczGraph.racgLift_racgSimple]
        simp [djInvGen])

/-- Evaluation formula for `Γ.davisJanuszkiewiczEquiv` on `(a, k)`. -/
theorem davisJanuszkiewiczEquiv_def (x : Γ.RightAngledArtinGroup ⋊[Γ.inversionAction]
    Multiplicative (V → ZMod 2)) :
    Γ.davisJanuszkiewiczEquiv x =
      Γ.davisJanuszkiewiczHom x.left * Γ.davisJanuszkiewiczInrHom x.right := by
  simp [davisJanuszkiewiczEquiv]

/-- Restriction of `Γ.davisJanuszkiewiczEquiv` to `SemidirectProduct.inl a` equals
`Γ.davisJanuszkiewiczHom a`. -/
@[simp, grind =]
theorem davisJanuszkiewiczEquiv_inl (a : Γ.RightAngledArtinGroup) :
    Γ.davisJanuszkiewiczEquiv (SemidirectProduct.inl a) = Γ.davisJanuszkiewiczHom a := by
  simp [davisJanuszkiewiczEquiv]

/-- Restriction of `Γ.davisJanuszkiewiczEquiv` to `SemidirectProduct.inr k` equals
`Γ.davisJanuszkiewiczInrHom k`. -/
@[simp, grind =]
theorem davisJanuszkiewiczEquiv_inr (k : Multiplicative (V → ZMod 2)) :
    Γ.davisJanuszkiewiczEquiv (SemidirectProduct.inr k) = Γ.davisJanuszkiewiczInrHom k := by
  simp [davisJanuszkiewiczEquiv]

/-- `Γ.davisJanuszkiewiczEquiv` sends the `v`-th standard basis element of `K` to `t_v`. -/
@[grind =]
theorem davisJanuszkiewiczEquiv_inr_single [DecidableEq V] (v : V) :
    Γ.davisJanuszkiewiczEquiv
        (SemidirectProduct.inr (Multiplicative.ofAdd (Pi.single v (1 : ZMod 2)))) =
      Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr v) := by
  simp

/-- Inverse of `Γ.davisJanuszkiewiczEquiv` on `s_v = racgSimple (Sum.inl v)`. -/
@[simp, grind =]
theorem davisJanuszkiewiczEquiv_symm_racgSimple_inl [DecidableEq V] (v : V) :
    Γ.davisJanuszkiewiczEquiv.symm (Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inl v)) =
      ⟨Γ.raagGen v, Multiplicative.ofAdd (Pi.single v 1)⟩ := by
  have h : Γ.davisJanuszkiewiczEquiv.symm (Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inl v)) =
      djInvGen Γ (Sum.inl v) := by
    simp [davisJanuszkiewiczEquiv]
  rw [h]
  ext u
  · simp [djInvGen]
  · dsimp [djInvGen]
    by_cases huv : u = v <;> simp [huv]

/-- Inverse of `Γ.davisJanuszkiewiczEquiv` on `t_v = racgSimple (Sum.inr v)`. -/
@[simp, grind =]
theorem davisJanuszkiewiczEquiv_symm_racgSimple_inr [DecidableEq V] (v : V) :
    Γ.davisJanuszkiewiczEquiv.symm (Γ.davisJanuszkiewiczGraph.racgSimple (Sum.inr v)) =
      SemidirectProduct.inr (Multiplicative.ofAdd (Pi.single v 1)) := by
  apply Γ.davisJanuszkiewiczEquiv.injective
  simp

/-- Projection homomorphism `W(Ω_Γ) →* Multiplicative (V → ZMod 2)` whose kernel is the embedded
Right-Angled Artin Group `Γ.davisJanuszkiewiczHom.range`. -/
def davisJanuszkiewiczProjHom :
    Γ.davisJanuszkiewiczGraph.RightAngledCoxeterGroup →* Multiplicative (V → ZMod 2) :=
  SemidirectProduct.rightHom.comp Γ.davisJanuszkiewiczEquiv.symm.toMonoidHom

/-- The range of `Γ.davisJanuszkiewiczHom` equals the kernel of `Γ.davisJanuszkiewiczProjHom`.
-/
theorem range_davisJanuszkiewiczHom_eq_ker :
    Γ.davisJanuszkiewiczHom.range = Γ.davisJanuszkiewiczProjHom.ker := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    simp [davisJanuszkiewiczProjHom, ← davisJanuszkiewiczEquiv_inl]
  · intro hw
    rw [MonoidHom.mem_ker, davisJanuszkiewiczProjHom, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom] at hw
    have hmem : Γ.davisJanuszkiewiczEquiv.symm w ∈
        (SemidirectProduct.inl : Γ.RightAngledArtinGroup →* _).range := by
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      exact hw
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, ?_⟩
    simpa using congrArg Γ.davisJanuszkiewiczEquiv ha

/-- The image of `A(Γ)` under `Γ.davisJanuszkiewiczHom` has finite index `2 ^ Fintype.card V` in
`W(Ω_Γ)`. -/
@[simp, grind =]
theorem index_range_davisJanuszkiewiczHom :
    Γ.davisJanuszkiewiczHom.range.index = 2 ^ Fintype.card V := by
  classical
  have hsurj : Function.Surjective Γ.davisJanuszkiewiczProjHom :=
    SemidirectProduct.rightHom_surjective.comp Γ.davisJanuszkiewiczEquiv.symm.surjective
  rw [Γ.range_davisJanuszkiewiczHom_eq_ker, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (V → ZMod 2) ≃ (V → ZMod 2)),
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end FiniteDJ

/-- For any finite simple graph `Γ`, the Davis--Januszkiewicz homomorphism
`A(Γ) →* W(Ω_Γ)` sending `v ↦ s_v * t_v` is injective. -/
theorem davisJanuszkiewiczHom_injective {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Function.Injective Γ.davisJanuszkiewiczHom := by
  cases nonempty_fintype V
  have hcomp : Γ.davisJanuszkiewiczHom =
      Γ.davisJanuszkiewiczEquiv.toMonoidHom.comp SemidirectProduct.inl := by
    ext a; simp
  rw [hcomp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact Γ.davisJanuszkiewiczEquiv.injective.comp SemidirectProduct.inl_injective

/-- The image of `A(Γ)` under `Γ.davisJanuszkiewiczHom` is a normal subgroup of `W(Ω_Γ)`. -/
instance normal_range_davisJanuszkiewiczHom {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Γ.davisJanuszkiewiczHom.range.Normal := by
  cases nonempty_fintype V
  rw [Γ.range_davisJanuszkiewiczHom_eq_ker]
  infer_instance

end DavisJanuszkiewicz

end SimpleGraph

end
