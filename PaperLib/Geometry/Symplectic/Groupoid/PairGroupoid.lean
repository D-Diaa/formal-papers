module

public import PaperLib.Geometry.Symplectic.Groupoid.LocalGroupoid
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.FiberProduct.Manifold
public import TauCeti.Geometry.Manifold.Submersion.Basic

import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Pair Groupoids, Open Diagonal Restrictions, and Smooth Local Lie Groupoids

Set-theoretic and smooth Lie theory of global pair groupoids $M \times M \rightrightarrows M$,
open diagonal pair groupoids $U \rightrightarrows M$, cyclic $n$-cycle characterizations, and
smooth local Lie groupoids with diffeomorphic transport:

1. **Pair groupoids and open diagonal pair groupoids**: `SymplecticGroupoid.pairLocalGroupoid` on
   $M \times M$ and `SymplecticGroupoid.openPairLocalGroupoid` on any subset
   $U \subseteq M \times M$ containing the diagonal, following convention $(y, x) : x \to y$
   (`src (y, x) = x`, `tgt (y, x) = y`), exact $n$-cycle characterizations, and the open
   unit-diagonal neighborhood `SymplecticGroupoid.openPairCycleAmbient`.
2. **Smooth local Lie groupoids**: `SymplecticGroupoid.IsLocalLieGroupoid`, formulating smooth
   submersivity of source and target, smooth embedding of the unit map, openness and smoothness of
   inversion, and openness and smoothness of multiplication on
   `{q : S × S // G.src q.1 = G.tgt q.2}` equipped with
   `TauCeti.transverseFiberProductChartedSpace`, instantiated on `pairLocalGroupoid` and
   `openPairLocalGroupoid` and transported along diffeomorphisms via
   `SymplecticGroupoid.IsLocalLieGroupoid.comapDiffeomorph`.

## Main declarations

* `SymplecticGroupoid.pairLocalGroupoid`, `SymplecticGroupoid.openPairLocalGroupoid`,
  `SymplecticGroupoid.openPairCycleAmbient`,
  `SymplecticGroupoid.isNCycle_pairLocalGroupoid_iff`,
  `SymplecticGroupoid.isNCycle_openPairLocalGroupoid_iff`,
  `SymplecticGroupoid.isNCycle_openPairLocalGroupoid_iff_of_mem_openPairCycleAmbient`.
* `SymplecticGroupoid.LocalGroupoid.composable_transverse`,
  `SymplecticGroupoid.IsLocalLieGroupoid`,
  `SymplecticGroupoid.IsLocalLieGroupoid.comapDiffeomorph`,
  `SymplecticGroupoid.isLocalLieGroupoid_comapEquiv_iff`,
  `SymplecticGroupoid.isLocalLieGroupoid_pairLocalGroupoid`,
  `SymplecticGroupoid.isLocalLieGroupoid_openPairLocalGroupoid`.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace SymplecticGroupoid

open TauCeti Manifold

/-! ### 1. Pair groupoid and open diagonal pair groupoid -/

section PairGroupoid

/-- The global pair groupoid $M \times M \rightrightarrows M$ with convention $(y, x) : x \to y$,
so that `src (y, x) = x`, `tgt (y, x) = y`, `unit x = (x, x)`, `inv (y, x) = (x, y)`, and
`mul (y, z) (z, x) = (y, x)`. -/
def pairLocalGroupoid (M : Type*) : LocalGroupoid M (M × M) where
  src p := p.2; tgt p := p.1; unit x := (x, x)
  invDom := univ; inv p := (p.2, p.1)
  mulDom := {pq | pq.1.2 = pq.2.1}; mul p q := (p.1, q.2)
  src_unit _ := rfl; tgt_unit _ := rfl
  unit_mem_invDom _ := mem_univ _; inv_mem_invDom _ := mem_univ _
  inv_inv _ := rfl; inv_unit _ := rfl; src_inv _ := rfl; tgt_inv _ := rfl
  composable_of_mem_mulDom hp := hp; unit_pair_mem_mulDom _ := rfl
  src_mul _ := rfl; tgt_mul _ := rfl
  unit_left_mem_mulDom _ := rfl; mul_unit_left _ := rfl
  unit_right_mem_mulDom _ := rfl; mul_unit_right _ := rfl
  mul_inv_right_mem_mulDom _ := rfl; mul_inv_right _ := rfl
  mul_inv_left_mem_mulDom _ := rfl; mul_inv_left _ := rfl
  mul_assoc _ _ _ _ := rfl

@[simp, grind =] theorem pairLocalGroupoid_src {M : Type*} (p : M × M) :
    (pairLocalGroupoid M).src p = p.2 := by rfl

@[simp, grind =] theorem pairLocalGroupoid_tgt {M : Type*} (p : M × M) :
    (pairLocalGroupoid M).tgt p = p.1 := by rfl

@[simp, grind =] theorem pairLocalGroupoid_unit {M : Type*} (x : M) :
    (pairLocalGroupoid M).unit x = (x, x) := by rfl

@[simp, grind =] theorem pairLocalGroupoid_invDom (M : Type*) :
    (pairLocalGroupoid M).invDom = univ := by rfl

@[simp, grind =] theorem pairLocalGroupoid_inv {M : Type*} (p : M × M) :
    (pairLocalGroupoid M).inv p = (p.2, p.1) := by rfl

@[simp, grind =] theorem pairLocalGroupoid_mulDom (M : Type*) :
    (pairLocalGroupoid M).mulDom = {pq : (M × M) × (M × M) | pq.1.2 = pq.2.1} := by rfl

@[simp, grind =] theorem pairLocalGroupoid_mul {M : Type*} (p q : M × M) :
    (pairLocalGroupoid M).mul p q = (p.1, q.2) := by rfl

private noncomputable def openPairInv {M : Type*} (U : Set (M × M)) (p : U) : U := by
  classical exact if h : (p.1.2, p.1.1) ∈ U then ⟨(p.1.2, p.1.1), h⟩ else p

private lemma openPairInv_of_mem {M : Type*} {U : Set (M × M)} {p : U}
    (hp : (p.1.2, p.1.1) ∈ U) : openPairInv U p = ⟨(p.1.2, p.1.1), hp⟩ := by
  unfold openPairInv; classical simp only [hp, ↓reduceDIte]

private noncomputable def openPairMul {M : Type*} (U : Set (M × M)) (p q : U) : U := by
  classical exact if h : (p.1.1, q.1.2) ∈ U then ⟨(p.1.1, q.1.2), h⟩ else p

private lemma openPairMul_of_mem {M : Type*} {U : Set (M × M)} {p q : U}
    (hpq : (p.1.1, q.1.2) ∈ U) : openPairMul U p q = ⟨(p.1.1, q.1.2), hpq⟩ := by
  unfold openPairMul; classical simp only [hpq, ↓reduceDIte]

/-- The local pair groupoid $U \rightrightarrows M$ on any subset $U \subseteq M \times M$
containing the diagonal $\{(x, x) \mid x \in M\}$, with `invDom = {p : U | (p.1.2, p.1.1) ∈ U}` and
`mulDom = {pq : U × U | pq.1.1.2 = pq.2.1.1 ∧ (pq.1.1.1, pq.2.1.2) ∈ U}`. -/
noncomputable def openPairLocalGroupoid {M : Type*} (U : Set (M × M))
    (hdiag : ∀ x : M, (x, x) ∈ U) : LocalGroupoid M U where
  src p := p.1.2; tgt p := p.1.1; unit x := ⟨(x, x), hdiag x⟩
  invDom := {p : U | (p.1.2, p.1.1) ∈ U}; inv := openPairInv U
  mulDom := {pq : U × U | pq.1.1.2 = pq.2.1.1 ∧ (pq.1.1.1, pq.2.1.2) ∈ U}; mul := openPairMul U
  src_unit _ := rfl; tgt_unit _ := rfl; unit_mem_invDom x := hdiag x
  inv_mem_invDom {a} ha := by rw [openPairInv_of_mem ha]; exact a.2
  inv_inv {a} ha := by rw [openPairInv_of_mem ha, openPairInv_of_mem a.2]
  inv_unit x := openPairInv_of_mem (hdiag x)
  src_inv {a} ha := by rw [openPairInv_of_mem ha]
  tgt_inv {a} ha := by rw [openPairInv_of_mem ha]
  composable_of_mem_mulDom hp := hp.1; unit_pair_mem_mulDom x := ⟨rfl, hdiag x⟩
  src_mul {a b} hab := by rw [openPairMul_of_mem hab.2]
  tgt_mul {a b} hab := by rw [openPairMul_of_mem hab.2]
  unit_left_mem_mulDom a := ⟨rfl, a.2⟩
  mul_unit_left a := openPairMul_of_mem (p := ⟨(a.1.1, a.1.1), hdiag a.1.1⟩) (q := a) a.2
  unit_right_mem_mulDom a := ⟨rfl, a.2⟩
  mul_unit_right a := openPairMul_of_mem (p := a) (q := ⟨(a.1.2, a.1.2), hdiag a.1.2⟩) a.2
  mul_inv_right_mem_mulDom {a} ha := by rw [openPairInv_of_mem ha]; exact ⟨rfl, hdiag a.1.1⟩
  mul_inv_right {a} ha := by rw [openPairInv_of_mem ha, openPairMul_of_mem (hdiag a.1.1)]
  mul_inv_left_mem_mulDom {a} ha := by rw [openPairInv_of_mem ha]; exact ⟨rfl, hdiag a.1.2⟩
  mul_inv_left {a} ha := by rw [openPairInv_of_mem ha, openPairMul_of_mem (hdiag a.1.2)]
  mul_assoc {a b c} hab hbc hab_c _ := by
    have hac : (a.1.1, c.1.2) ∈ U := by have h := hab_c.2; rwa [openPairMul_of_mem hab.2] at h
    rw [openPairMul_of_mem hab.2, openPairMul_of_mem hbc.2,
      openPairMul_of_mem (p := ⟨(a.1.1, b.1.2), hab.2⟩) (q := c) hac,
      openPairMul_of_mem (p := a) (q := ⟨(b.1.1, c.1.2), hbc.2⟩) hac]

@[simp, grind =] theorem openPairLocalGroupoid_src {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) (p : U) :
    (openPairLocalGroupoid U hdiag).src p = p.1.2 := by rfl

@[simp, grind =] theorem openPairLocalGroupoid_tgt {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) (p : U) :
    (openPairLocalGroupoid U hdiag).tgt p = p.1.1 := by rfl

@[simp, grind =] theorem openPairLocalGroupoid_unit {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) (x : M) :
    (openPairLocalGroupoid U hdiag).unit x = ⟨(x, x), hdiag x⟩ := by rfl

@[simp, grind =] theorem openPairLocalGroupoid_invDom {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) :
    (openPairLocalGroupoid U hdiag).invDom = {p : U | (p.1.2, p.1.1) ∈ U} := by rfl

theorem openPairLocalGroupoid_inv_of_mem {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) {p : U} (hp : (p.1.2, p.1.1) ∈ U) :
    (openPairLocalGroupoid U hdiag).inv p = ⟨(p.1.2, p.1.1), hp⟩ :=
  openPairInv_of_mem hp

@[simp] theorem openPairLocalGroupoid_inv_coe_of_mem {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) {p : U} (hp : (p.1.2, p.1.1) ∈ U) :
    ((openPairLocalGroupoid U hdiag).inv p : M × M) = (p.1.2, p.1.1) := by
  rw [openPairLocalGroupoid_inv_of_mem hdiag hp]

@[simp, grind =] theorem openPairLocalGroupoid_mulDom {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) :
    (openPairLocalGroupoid U hdiag).mulDom =
      {pq : U × U | pq.1.1.2 = pq.2.1.1 ∧ (pq.1.1.1, pq.2.1.2) ∈ U} := by rfl

theorem openPairLocalGroupoid_mul_of_mem {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) {p q : U} (hpq : (p.1.1, q.1.2) ∈ U) :
    (openPairLocalGroupoid U hdiag).mul p q = ⟨(p.1.1, q.1.2), hpq⟩ :=
  openPairMul_of_mem hpq

@[simp] theorem openPairLocalGroupoid_mul_coe_of_mem {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) {p q : U} (hpq : (p.1.1, q.1.2) ∈ U) :
    ((openPairLocalGroupoid U hdiag).mul p q : M × M) = (p.1.1, q.1.2) := by
  rw [openPairLocalGroupoid_mul_of_mem hdiag hpq]

/-- In `pairLocalGroupoid M`, a $2$-tuple $\alpha$ is a $2$-cycle if and only if
$\alpha_1 = \mathrm{inv}(\alpha_0)$. -/
theorem mem_pairLocalGroupoid_nCycleSet_two_iff {M : Type*} (α : Fin 2 → M × M) :
    α ∈ (pairLocalGroupoid M).nCycleSet 2 ↔ α 1 = (pairLocalGroupoid M).inv (α 0) :=
  (pairLocalGroupoid M).mem_nCycleSet_two_iff_of_mem_invDom (mem_univ _)

/-- In `openPairLocalGroupoid U hdiag`, a $2$-tuple $\alpha : \mathrm{Fin}\,2 \to U$ is a $2$-cycle
if and only if $\alpha_0 \in \mathrm{invDom}$ and $\alpha_1 = \mathrm{inv}(\alpha_0)$. -/
theorem mem_openPairLocalGroupoid_nCycleSet_two_iff {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) (α : Fin 2 → U) :
    α ∈ (openPairLocalGroupoid U hdiag).nCycleSet 2 ↔
      α 0 ∈ (openPairLocalGroupoid U hdiag).invDom ∧
        α 1 = (openPairLocalGroupoid U hdiag).inv (α 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨ha0, h1⟩ ↦
    ((openPairLocalGroupoid U hdiag).mem_nCycleSet_two_iff_of_mem_invDom ha0).2 h1⟩
  have hcyc := ((openPairLocalGroupoid U hdiag).isNCycle_def α).1
    (((openPairLocalGroupoid U hdiag).mem_nCycleSet_iff α).1 h)
  have h01 : (α 0).1.2 = (α 1).1.1 := by simpa using hcyc.1 0
  have h10 : (α 1).1.2 = (α 0).1.1 := by simpa using hcyc.1 1
  have ha0 : α 0 ∈ (openPairLocalGroupoid U hdiag).invDom := by
    rw [openPairLocalGroupoid_invDom, mem_ofPred_eq, h01, ← h10]; exact (α 1).2
  exact ⟨ha0, ((openPairLocalGroupoid U hdiag).mem_nCycleSet_two_iff_of_mem_invDom ha0).1 h⟩

private lemma isChainProduct_openPairLocalGroupoid_iff {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) {l : List U} (hl : l ≠ []) (res : U) :
    (openPairLocalGroupoid U hdiag).IsChainProduct l res ↔
      l.IsChain (fun p q : U ↦ p.1.2 = q.1.1) ∧
        (∀ p ∈ l, (p.1.1, (l.getLast hl).1.2) ∈ U) ∧
        res.1 = ((l.head hl).1.1, (l.getLast hl).1.2) := by
  induction l generalizing res with
  | nil => exact absurd rfl hl
  | cons a tail ih =>
    cases tail with
    | nil =>
      rw [LocalGroupoid.isChainProduct_singleton]
      simp only [List.IsChain.singleton, List.mem_singleton, forall_eq, List.getLast_singleton,
        List.head_cons, Prod.mk.eta, a.2, true_and]
      exact ⟨fun h ↦ congrArg Subtype.val h.symm, fun h ↦ Subtype.ext h.symm⟩
    | cons b rest =>
      have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
      have hlast : (a :: b :: rest).getLast hl = (b :: rest).getLast hne := List.getLast_cons hne
      rw [LocalGroupoid.isChainProduct_cons_cons]
      simp only [openPairLocalGroupoid_mulDom, Set.mem_ofPred_eq, List.isChain_cons_cons,
        hlast, List.head_cons]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, hc, ⟨hab, hacU⟩, rfl⟩
        obtain ⟨hchain, hmemU, hcval⟩ := (ih hne c).1 hc
        simp only [List.head_cons] at hcval
        have hcb : c.1.1 = b.1.1 := by rw [hcval]
        have hcz : c.1.2 = ((b :: rest).getLast hne).1.2 := by rw [hcval]
        rw [hcb] at hab; rw [hcz] at hacU
        refine ⟨⟨hab, hchain⟩, fun p hp ↦ ?_,
          (openPairLocalGroupoid_mul_coe_of_mem hdiag (hcz.symm ▸ hacU)).trans (Prod.ext rfl hcz)⟩
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact hacU
        · exact hmemU p hp'
      · rintro ⟨⟨hab, hchain⟩, hmemU, hres⟩
        have haU : (a.1.1, ((b :: rest).getLast hne).1.2) ∈ U := hmemU a List.mem_cons_self
        have hbU : (b.1.1, ((b :: rest).getLast hne).1.2) ∈ U :=
          hmemU b (List.mem_cons_of_mem a List.mem_cons_self)
        let c : U := ⟨(b.1.1, ((b :: rest).getLast hne).1.2), hbU⟩
        refine ⟨c, (ih hne c).2 ⟨hchain, fun p hp ↦ hmemU p (List.mem_cons_of_mem a hp), rfl⟩,
          ⟨hab, haU⟩, Subtype.ext ?_⟩
        rw [openPairLocalGroupoid_mul_coe_of_mem hdiag (p := a) (q := c) haU, hres]

private lemma isChain_ofFn_of_cyclicSucc {α : Type*} {n : ℕ} (R : α → α → Prop) (f : Fin n → α)
    (h : ∀ k : Fin n, R (f k) (f (cyclicSucc k))) : (List.ofFn f).IsChain R := by
  rw [List.isChain_iff_getElem]; intro i hi
  simp only [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
  simpa [cyclicSucc_eq_of_lt (k := ⟨i, Nat.lt_of_succ_lt hi⟩) hi] using h ⟨i, Nat.lt_of_succ_lt hi⟩

/-- Exact $n$-cycle characterization for `openPairLocalGroupoid U hdiag`: $\alpha : \mathrm{Fin}\,n
\to U$ is an $n$-cycle iff consecutive cyclic endpoints agree and every $(\alpha_k.1, \alpha_0.1)$
lies in $U$. -/
theorem isNCycle_openPairLocalGroupoid_iff {M : Type*} {U : Set (M × M)}
    (hdiag : ∀ x : M, (x, x) ∈ U) {n : ℕ} (α : Fin n → U) :
    (openPairLocalGroupoid U hdiag).IsNCycle α ↔
      (∀ k : Fin n, (α (cyclicPred k)).1.2 = (α k).1.1) ∧
        (∀ hn : 0 < n, ∀ k : Fin n, ((α k).1.1, (α ⟨0, hn⟩).1.1) ∈ U) := by
  have hcyc_equiv :
      (∀ k : Fin n, (α k).1.2 = (α (cyclicSucc k)).1.1) ↔
        (∀ k : Fin n, (α (cyclicPred k)).1.2 = (α k).1.1) :=
    ⟨fun h k ↦ by simpa using h (cyclicPred k), fun h k ↦ by simpa using h (cyclicSucc k)⟩
  have hne (hn : 0 < n) : List.ofFn α ≠ [] := fun h ↦ by
    have hlen := congrArg List.length h; simp [Nat.ne_of_gt hn] at hlen
  have hlast_snd (hcyc : ∀ k : Fin n, (α k).1.2 = (α (cyclicSucc k)).1.1) (hn : 0 < n) :
      ((List.ofFn α).getLast (hne hn)).1.2 = (α ⟨0, hn⟩).1.1 := by
    rw [List.getLast_eq_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]
    have hc := hcyc ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    rwa [cyclicSucc_eq_of_eq (k := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (Nat.sub_add_cancel hn)] at hc
  rw [LocalGroupoid.isNCycle_def]
  simp only [openPairLocalGroupoid_src, openPairLocalGroupoid_tgt, openPairLocalGroupoid_unit]
  refine ⟨fun ⟨hcyc, hprod⟩ ↦ ⟨hcyc_equiv.1 hcyc, fun hn k ↦ ?_⟩, fun ⟨hcyc', hmem⟩ ↦ ?_⟩
  · obtain ⟨_, hmemU, _⟩ :=
      (isChainProduct_openPairLocalGroupoid_iff hdiag (hne hn) _).1 (hprod hn)
    exact hlast_snd hcyc hn ▸ hmemU (α k) (List.mem_ofFn.2 ⟨k, rfl⟩)
  · have hcyc := hcyc_equiv.2 hcyc'
    refine ⟨hcyc, fun hn ↦ ?_⟩
    have hhead_eq : (List.ofFn α).head (hne hn) = α ⟨0, hn⟩ := by
      rw [List.head_eq_getElem_zero]; simp
    refine (isChainProduct_openPairLocalGroupoid_iff hdiag (hne hn) _).2
      ⟨isChain_ofFn_of_cyclicSucc _ α hcyc, ?_, by rw [hhead_eq, hlast_snd hcyc hn]⟩
    rintro p hp; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact (hlast_snd hcyc hn).symm ▸ hmem hn k

/-- Cyclic predecessor endpoint characterization of $n$-cycles in `pairLocalGroupoid M`. -/
theorem isNCycle_pairLocalGroupoid_iff_forall_cyclicPred {M : Type*} {n : ℕ}
    (α : Fin n → M × M) :
    (pairLocalGroupoid M).IsNCycle α ↔ ∀ k : Fin n, (α (cyclicPred k)).2 = (α k).1 := by
  let e : (univ : Set (M × M)) ≃ (M × M) := Equiv.Set.univ (M × M)
  have hG : openPairLocalGroupoid (univ : Set (M × M)) (fun x : M ↦ mem_univ (x, x)) =
      (pairLocalGroupoid M).comapEquiv e := by ext <;> simp [e]
  let α' : Fin n → (univ : Set (M × M)) := fun k ↦ ⟨α k, mem_univ _⟩
  have h1 :
      (openPairLocalGroupoid (univ : Set (M × M)) (fun x : M ↦ mem_univ (x, x))).IsNCycle α' ↔
        (pairLocalGroupoid M).IsNCycle α := by
    rw [hG, LocalGroupoid.isNCycle_comapEquiv_iff]; rfl
  rw [← h1, isNCycle_openPairLocalGroupoid_iff]
  exact and_iff_left fun _ _ ↦ mem_univ _

/-- Vertex parametrization of $n$-cycles in `pairLocalGroupoid M`: $\alpha : \mathrm{Fin}\,n \to
M \times M$ is an $n$-cycle if and only if $\alpha_k = (x_k, x_{k+1 \bmod n})$ for some vertex tuple
$x : \mathrm{Fin}\,n \to M$. -/
theorem isNCycle_pairLocalGroupoid_iff {M : Type*} {n : ℕ} (α : Fin n → M × M) :
    (pairLocalGroupoid M).IsNCycle α ↔
      ∃ x : Fin n → M, ∀ k : Fin n, α k = (x k, x (cyclicSucc k)) := by
  rw [isNCycle_pairLocalGroupoid_iff_forall_cyclicPred]
  exact ⟨fun h ↦ ⟨fun k ↦ (α k).1, fun k ↦ Prod.ext rfl (by simpa using h (cyclicSucc k))⟩,
    fun ⟨x, hx⟩ k ↦ by rw [hx (cyclicPred k), hx k, cyclicSucc_cyclicPred]⟩

/-- Open neighborhood of the unit diagonal inside $\mathrm{Fin}\,n \to U$ for an open subset
$U \subseteq M \times M$, consisting of tuples $\alpha$ whose target components satisfy
$(\alpha_j.1, \alpha_k.1) \in U$ for all $j, k$. -/
def openPairCycleAmbient {M : Type*} [TopologicalSpace M]
    (U : TopologicalSpace.Opens (M × M)) (n : ℕ) : TopologicalSpace.Opens (Fin n → U) where
  carrier := {α : Fin n → U | ∀ j k : Fin n, ((α j).1.1, (α k).1.1) ∈ U}
  is_open' := by
    have heq : {α : Fin n → U | ∀ j k : Fin n, ((α j).1.1, (α k).1.1) ∈ U} =
        ⋂ (j : Fin n) (k : Fin n),
          (fun α : Fin n → U ↦ ((α j).1.1, (α k).1.1)) ⁻¹' (U : Set (M × M)) := by ext α; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦ U.isOpen.preimage ?_
    exact (continuous_fst.comp (continuous_subtype_val.comp (continuous_apply j))).prodMk
      (continuous_fst.comp (continuous_subtype_val.comp (continuous_apply k)))

theorem coe_openPairCycleAmbient {M : Type*} [TopologicalSpace M]
    (U : TopologicalSpace.Opens (M × M)) (n : ℕ) :
    (openPairCycleAmbient U n : Set (Fin n → U)) =
      {α : Fin n → U | ∀ j k : Fin n, ((α j).1.1, (α k).1.1) ∈ U} := by rfl

@[simp, grind =] theorem mem_openPairCycleAmbient_iff {M : Type*} [TopologicalSpace M]
    {U : TopologicalSpace.Opens (M × M)} {n : ℕ} (α : Fin n → U) :
    α ∈ openPairCycleAmbient U n ↔ ∀ j k : Fin n, ((α j).1.1, (α k).1.1) ∈ U := by rfl

/-- Every unit-diagonal tuple $k \mapsto (x, x)$ lies in `openPairCycleAmbient U n`. -/
theorem unit_diag_mem_openPairCycleAmbient {M : Type*} [TopologicalSpace M]
    (U : TopologicalSpace.Opens (M × M)) (hdiag : ∀ x : M, (x, x) ∈ U) (n : ℕ) (x : M) :
    (fun _ : Fin n ↦ (⟨(x, x), hdiag x⟩ : U)) ∈ openPairCycleAmbient U n :=
  fun _ _ ↦ hdiag x

/-- Inside `openPairCycleAmbient U n`, all intermediate product pairs lie in $U$ automatically, so
the $n$-cycle condition reduces to pure cyclic endpoint matching
$(\alpha_{k-1 \bmod n}).2 = (\alpha_k).1$. -/
theorem isNCycle_openPairLocalGroupoid_iff_of_mem_openPairCycleAmbient {M : Type*}
    [TopologicalSpace M] {U : TopologicalSpace.Opens (M × M)} (hdiag : ∀ x : M, (x, x) ∈ U)
    {n : ℕ} {α : Fin n → U} (hα : α ∈ openPairCycleAmbient U n) :
    (openPairLocalGroupoid (U : Set (M × M)) hdiag).IsNCycle α ↔
      ∀ k : Fin n, (α (cyclicPred k)).1.2 = (α k).1.1 := by
  rw [isNCycle_openPairLocalGroupoid_iff hdiag]
  exact and_iff_left fun hn k ↦ (mem_openPairCycleAmbient_iff α).1 hα k ⟨0, hn⟩

end PairGroupoid

/-! ### 2. Smooth local Lie groupoids, pair groupoids, and diffeomorphic transport -/

section LocalLieGroupoid

private theorem isSubmersionOfComplement_snd {𝕜 E E' H G M N : Type*} [NontriviallyNormedField 𝕜]
    {n : WithTop ℕ∞} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold I n M] [IsManifold J n N] :
    Manifold.IsSubmersionOfComplement E (I.prod J) J n (@Prod.snd M N) := by
  refine Manifold.isSubmersionOfComplement_iff.mpr fun p ↦ ?_
  refine .mk_of_continuousAt continuous_snd.continuousAt
    (ContinuousLinearEquiv.prodComm 𝕜 E E') (chartAt (ModelProd H G) p) (chartAt G p.2)
    (mem_chart_source _ p) (mem_chart_source _ p.2) (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas p.2) ?_
  intro y hy
  rw [← extChartAt, ← extChartAt] at *
  rw [extChartAt_prod] at hy ⊢
  exact (extChartAt J p.2).right_inv hy.2

private lemma one_le_smooth : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private lemma smooth_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

private theorem isSubmersion_comp_diffeomorph_changeModel
    {EM HM M ES HS S ES' HS' S' : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    [NormedAddCommGroup ES'] [NormedSpace ℝ ES'] [TopologicalSpace HS']
    {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
    {IS' : ModelWithCorners ℝ ES' HS'}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
    [TopologicalSpace S'] [ChartedSpace HS' S'] [IsManifold IM ∞ M] [IsManifold IS ∞ S]
    [IS.Boundaryless] [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES]
    {f : S' → M} (hf : Manifold.IsSubmersion IS' IM ∞ f) (e : S ≃ₘ⟮IS, IS'⟯ S') :
    Manifold.IsSubmersion IS IM ∞ (f ∘ e) := by
  refine ((hf.contMDiff.comp e.contMDiff).isSubmersionOfComplement_of_surjective_mfderiv
    one_le_smooth fun a ↦ ?_).isSubmersion
  rw [e.mfderiv_comp_diffeomorph smooth_ne_zero f a, ContinuousLinearMap.coe_comp]
  exact (hf.surjective_mfderiv smooth_ne_zero (e a)).comp
    (e.isInvertible_mfderiv smooth_ne_zero).surjective

variable {EM HM M ES HS S : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]

/-- Submersivity of `G.src` automatically yields transversality of `G.src` and `G.tgt` along all
composable pairs, since `mfderiv IS IM G.src` is already surjective everywhere. -/
theorem LocalGroupoid.composable_transverse
    {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
    (G : LocalGroupoid M S) (hsrc : Manifold.IsSubmersion IS IM ∞ G.src) :
    ∀ p : S × S, G.src p.1 = G.tgt p.2 →
      (mfderiv IS IM G.src p.1).range ⊔
        (((tangentSpaceCast IM (G.tgt p.2) (G.src p.1)).toContinuousLinearMap).comp
          (mfderiv IS IM G.tgt p.2)).range = ⊤ := fun p _ ↦ by
  rw [LinearMap.range_eq_top.2 (hsrc.surjective_mfderiv smooth_ne_zero p.1), top_sup_eq]

/-- Smooth local Lie groupoid structure on a set-theoretic local groupoid `G : LocalGroupoid M S`
over finite-dimensional boundaryless smooth manifolds `(M, IM)` and `(S, IS)`: source and target
are `C^∞` submersions, the unit map is a `C^∞` embedding, `invDom` is open in `S` with `C^∞`
inversion, and the composable multiplication domain is open in the transverse fiber product
`{q : S × S // G.src q.1 = G.tgt q.2}` with `C^∞` multiplication with respect to
`TauCeti.transverseFiberProductChartedSpace`. -/
structure IsLocalLieGroupoid (IM : ModelWithCorners ℝ EM HM) (IS : ModelWithCorners ℝ ES HS)
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
    [IsManifold IM ∞ M] [IsManifold IS ∞ S] [IM.Boundaryless] [IS.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] (G : LocalGroupoid M S) : Prop where
  /-- Source map $s : S \to M$ is a smooth submersion. -/
  isSubmersion_src : Manifold.IsSubmersion IS IM ∞ G.src
  /-- Target map $t : S \to M$ is a smooth submersion. -/
  isSubmersion_tgt : Manifold.IsSubmersion IS IM ∞ G.tgt
  /-- Unit map $\epsilon : M \to S$ is a smooth embedding. -/
  isSmoothEmbedding_unit : Manifold.IsSmoothEmbedding IM IS ∞ G.unit
  /-- Inversion domain $\mathrm{invDom} \subseteq S$ is open. -/
  isOpen_invDom : IsOpen G.invDom
  /-- Inversion $i : S \to S$ is smooth on $\mathrm{invDom}$. -/
  contMDiffOn_inv : ContMDiffOn IS IS ∞ G.inv G.invDom
  /-- Preimage of $\mathrm{mulDom}$ in `{q : S × S // G.src q.1 = G.tgt q.2}` is open. -/
  isOpen_preimage_mulDom : IsOpen {p : {q : S × S // G.src q.1 = G.tgt q.2} | p.1 ∈ G.mulDom}
  /-- Multiplication is smooth on the open multiplication domain inside the transverse fiber
  product `{q : S × S // G.src q.1 = G.tgt q.2}`. -/
  contMDiffOn_mul :
    @ContMDiffOn ℝ _
      (Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ) _ _
      (Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ) _
      𝓘(ℝ, Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ)
      {q : S × S // G.src q.1 = G.tgt q.2} _
      (transverseFiberProductChartedSpace (WithTop.coe_le_coe.2 le_top) isSubmersion_src.contMDiff
        isSubmersion_tgt.contMDiff (G.composable_transverse isSubmersion_src))
      ES _ _ HS _ IS S _ _ ∞
      (fun p : {q : S × S // G.src q.1 = G.tgt q.2} ↦ G.mul p.1.1 p.1.2)
      {p : {q : S × S // G.src q.1 = G.tgt q.2} | p.1 ∈ G.mulDom}

namespace IsLocalLieGroupoid

section Projections

variable {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IM ∞ M] [IsManifold IS ∞ S] [IM.Boundaryless] [IS.Boundaryless]
  [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] {G : LocalGroupoid M S}

/-- Smoothness of the source map of a local Lie groupoid. -/
theorem contMDiff_src (hG : IsLocalLieGroupoid IM IS G) : ContMDiff IS IM ∞ G.src :=
  hG.isSubmersion_src.contMDiff

/-- Smoothness of the target map of a local Lie groupoid. -/
theorem contMDiff_tgt (hG : IsLocalLieGroupoid IM IS G) : ContMDiff IS IM ∞ G.tgt :=
  hG.isSubmersion_tgt.contMDiff

/-- Smoothness of the unit map of a local Lie groupoid. -/
theorem contMDiff_unit (hG : IsLocalLieGroupoid IM IS G) : ContMDiff IM IS ∞ G.unit :=
  hG.isSmoothEmbedding_unit.contMDiff

/-- Composable pairs of a local Lie groupoid form a smooth manifold with respect to
`transverseFiberProductChartedSpace`. -/
theorem isManifold_composable (hG : IsLocalLieGroupoid IM IS G) :
    @IsManifold ℝ _
      (Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ) _ _
      (Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ) _
      𝓘(ℝ, Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ) ∞
      {q : S × S // G.src q.1 = G.tgt q.2} _
      (transverseFiberProductChartedSpace (WithTop.coe_le_coe.2 le_top)
        hG.isSubmersion_src.contMDiff hG.isSubmersion_tgt.contMDiff
        (G.composable_transverse hG.isSubmersion_src)) :=
  isManifold_transverseFiberProduct one_le_smooth hG.isSubmersion_src.contMDiff
    hG.isSubmersion_tgt.contMDiff (G.composable_transverse hG.isSubmersion_src)

/-- Inclusion of composable pairs `{q : S × S // G.src q.1 = G.tgt q.2} → S × S` is a smooth
embedding. -/
theorem isSmoothEmbedding_coe_composable (hG : IsLocalLieGroupoid IM IS G) :
    @Manifold.IsSmoothEmbedding ℝ _
      (Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ) (ES × ES) _ _ _ _
      (Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ)
      (ModelProd HS HS) _ _
      𝓘(ℝ, Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ)
      (IS.prod IS) {q : S × S // G.src q.1 = G.tgt q.2} (S × S) _
      (transverseFiberProductChartedSpace (WithTop.coe_le_coe.2 le_top)
        hG.isSubmersion_src.contMDiff hG.isSubmersion_tgt.contMDiff
        (G.composable_transverse hG.isSubmersion_src)) _ _ ∞ Subtype.val :=
  isSmoothEmbedding_coe_transverseFiberProduct one_le_smooth hG.isSubmersion_src.contMDiff
    hG.isSubmersion_tgt.contMDiff (G.composable_transverse hG.isSubmersion_src)

end Projections

/-- Transport an `IsLocalLieGroupoid` structure along any smooth diffeomorphism
`e : S ≃ₘ⟮IS, IS'⟯ S'` onto a finite-dimensional boundaryless smooth manifold `S'`. -/
theorem comapDiffeomorph {ES' HS' S' : Type*}
    [NormedAddCommGroup ES'] [NormedSpace ℝ ES'] [TopologicalSpace HS']
    {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
    {IS' : ModelWithCorners ℝ ES' HS'}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
    [TopologicalSpace S'] [ChartedSpace HS' S']
    [IsManifold IM ∞ M] [IsManifold IS ∞ S] [IsManifold IS' ∞ S']
    [IM.Boundaryless] [IS.Boundaryless] [IS'.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] [FiniteDimensional ℝ ES']
    {G : LocalGroupoid M S'} (hG : IsLocalLieGroupoid IM IS' G) (e : S ≃ₘ⟮IS, IS'⟯ S') :
    IsLocalLieGroupoid IM IS (G.comapEquiv e.toEquiv) := by
  have hsrc_eq : (G.comapEquiv e.toEquiv).src = G.src ∘ ⇑e := funext (G.comapEquiv_src e.toEquiv)
  have htgt_eq : (G.comapEquiv e.toEquiv).tgt = G.tgt ∘ ⇑e := funext (G.comapEquiv_tgt e.toEquiv)
  have hunit_eq : (G.comapEquiv e.toEquiv).unit = ⇑e.symm ∘ G.unit :=
    funext (G.comapEquiv_unit e.toEquiv)
  have hinvDom_eq : (G.comapEquiv e.toEquiv).invDom = ⇑e ⁻¹' G.invDom := G.comapEquiv_invDom _
  have hinv_eq : (G.comapEquiv e.toEquiv).inv = ⇑e.symm ∘ G.inv ∘ ⇑e :=
    funext (G.comapEquiv_inv e.toEquiv)
  have hsrc : Manifold.IsSubmersion IS IM ∞ (G.comapEquiv e.toEquiv).src :=
    hsrc_eq ▸ isSubmersion_comp_diffeomorph_changeModel hG.isSubmersion_src e
  have htgt : Manifold.IsSubmersion IS IM ∞ (G.comapEquiv e.toEquiv).tgt :=
    htgt_eq ▸ isSubmersion_comp_diffeomorph_changeModel hG.isSubmersion_tgt e
  have hunit : Manifold.IsSmoothEmbedding IM IS ∞ (G.comapEquiv e.toEquiv).unit :=
    hunit_eq ▸ e.symm.isSmoothEmbedding_comp one_le_smooth hG.isSmoothEmbedding_unit
  have hinv_open : IsOpen (G.comapEquiv e.toEquiv).invDom :=
    hinvDom_eq ▸ hG.isOpen_invDom.preimage e.continuous
  have hinv_smooth :
      ContMDiffOn IS IS ∞ (G.comapEquiv e.toEquiv).inv (G.comapEquiv e.toEquiv).invDom := by
    rw [hinv_eq, hinvDom_eq]
    exact e.symm.contMDiff.comp_contMDiffOn
      (hG.contMDiffOn_inv.comp e.contMDiff.contMDiffOn fun _ ha ↦ ha)
  let Φ : {q : S × S // (G.comapEquiv e.toEquiv).src q.1 = (G.comapEquiv e.toEquiv).tgt q.2} →
      {q' : S' × S' // G.src q'.1 = G.tgt q'.2} := fun p ↦ ⟨(e p.1.1, e p.1.2), by simpa using p.2⟩
  have hΦ_cont : Continuous Φ :=
    ((e.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (e.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hmulDom_pre :
      {p : {q : S × S // (G.comapEquiv e.toEquiv).src q.1 =
        (G.comapEquiv e.toEquiv).tgt q.2} | p.1 ∈ (G.comapEquiv e.toEquiv).mulDom} =
        Φ ⁻¹' {p' : {q' : S' × S' // G.src q'.1 = G.tgt q'.2} | p'.1 ∈ G.mulDom} :=
    Set.ext fun p ↦ G.mem_comapEquiv_mulDom_iff e.toEquiv p.1
  have hmul_open :
      IsOpen {p : {q : S × S // (G.comapEquiv e.toEquiv).src q.1 =
        (G.comapEquiv e.toEquiv).tgt q.2} | p.1 ∈ (G.comapEquiv e.toEquiv).mulDom} :=
    hmulDom_pre ▸ hG.isOpen_preimage_mulDom.preimage hΦ_cont
  refine ⟨hsrc, htgt, hunit, hinv_open, hinv_smooth, hmul_open, ?_⟩
  let := transverseFiberProductChartedSpace one_le_smooth hsrc.contMDiff htgt.contMDiff
    ((G.comapEquiv e.toEquiv).composable_transverse hsrc)
  let := transverseFiberProductChartedSpace one_le_smooth hG.isSubmersion_src.contMDiff
    hG.isSubmersion_tgt.contMDiff (G.composable_transverse hG.isSubmersion_src)
  have hemb := isSmoothEmbedding_coe_transverseFiberProduct one_le_smooth hsrc.contMDiff
    htgt.contMDiff ((G.comapEquiv e.toEquiv).composable_transverse hsrc)
  have hemb' := hG.isSmoothEmbedding_coe_composable
  have hΦ_smooth : ContMDiff
      𝓘(ℝ, Fin (Module.finrank ℝ ES + Module.finrank ℝ ES - Module.finrank ℝ EM) → ℝ)
      𝓘(ℝ, Fin (Module.finrank ℝ ES' + Module.finrank ℝ ES' - Module.finrank ℝ EM) → ℝ) ∞ Φ :=
    (hemb'.contMDiff_iff_comp).2
      (((e.contMDiff.comp contMDiff_fst).prodMk (e.contMDiff.comp contMDiff_snd)).comp
        hemb.contMDiff)
  have hmul_S' : ContMDiffOn
      𝓘(ℝ, Fin (Module.finrank ℝ ES' + Module.finrank ℝ ES' - Module.finrank ℝ EM) → ℝ) IS' ∞
      (fun p : {q' : S' × S' // G.src q'.1 = G.tgt q'.2} ↦ G.mul p.1.1 p.1.2)
      {p : {q' : S' × S' // G.src q'.1 = G.tgt q'.2} | p.1 ∈ G.mulDom} := hG.contMDiffOn_mul
  have hmul_fn :
      (fun p : {q : S × S // (G.comapEquiv e.toEquiv).src q.1 =
        (G.comapEquiv e.toEquiv).tgt q.2} ↦ (G.comapEquiv e.toEquiv).mul p.1.1 p.1.2) =
        ⇑e.symm ∘
          (fun p' : {q' : S' × S' // G.src q'.1 = G.tgt q'.2} ↦ G.mul p'.1.1 p'.1.2) ∘ Φ :=
    funext fun p ↦ G.comapEquiv_mul e.toEquiv p.1.1 p.1.2
  rw [hmul_fn, hmulDom_pre]
  exact e.symm.contMDiff.comp_contMDiffOn (hmul_S'.comp hΦ_smooth.contMDiffOn fun _ hp ↦ hp)

end IsLocalLieGroupoid

/-- Pulling back a local groupoid along a smooth diffeomorphism `e : S ≃ₘ⟮IS, IS'⟯ S'` preserves and
reflects being a smooth local Lie groupoid. -/
theorem isLocalLieGroupoid_comapEquiv_iff {ES' HS' S' : Type*}
    [NormedAddCommGroup ES'] [NormedSpace ℝ ES'] [TopologicalSpace HS']
    {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
    {IS' : ModelWithCorners ℝ ES' HS'}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
    [TopologicalSpace S'] [ChartedSpace HS' S']
    [IsManifold IM ∞ M] [IsManifold IS ∞ S] [IsManifold IS' ∞ S']
    [IM.Boundaryless] [IS.Boundaryless] [IS'.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] [FiniteDimensional ℝ ES']
    (G : LocalGroupoid M S') (e : S ≃ₘ⟮IS, IS'⟯ S') :
    IsLocalLieGroupoid IM IS (G.comapEquiv e.toEquiv) ↔ IsLocalLieGroupoid IM IS' G := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comapDiffeomorph e⟩
  have h' := h.comapDiffeomorph e.symm
  change IsLocalLieGroupoid IM IS' ((G.comapEquiv e.toEquiv).comapEquiv e.toEquiv.symm) at h'
  rwa [LocalGroupoid.comapEquiv_symm_comapEquiv] at h'

/-- The global pair groupoid `pairLocalGroupoid M` of any finite-dimensional boundaryless smooth
manifold $(M, IM)$ is a smooth local Lie groupoid. -/
theorem isLocalLieGroupoid_pairLocalGroupoid
    (IM : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold IM ∞ M] [IM.Boundaryless] [FiniteDimensional ℝ EM] :
    IsLocalLieGroupoid IM (IM.prod IM) (pairLocalGroupoid M) := by
  have hsrc : Manifold.IsSubmersion (IM.prod IM) IM ∞ (pairLocalGroupoid M).src :=
    isSubmersionOfComplement_snd.isSubmersion
  have htgt : Manifold.IsSubmersion (IM.prod IM) IM ∞ (pairLocalGroupoid M).tgt :=
    Manifold.isSubmersion_fst
  have hunit : Manifold.IsSmoothEmbedding IM (IM.prod IM) ∞ (pairLocalGroupoid M).unit :=
    contMDiff_id.isSmoothEmbedding_graph
  have hmul_open :
      IsOpen {p : {q : (M × M) × (M × M) // (pairLocalGroupoid M).src q.1 =
        (pairLocalGroupoid M).tgt q.2} | p.1 ∈ (pairLocalGroupoid M).mulDom} := by
    convert isOpen_univ using 1; exact eq_univ_of_forall fun p ↦ p.2
  refine ⟨hsrc, htgt, hunit, isOpen_univ, (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn,
    hmul_open, ?_⟩
  let := transverseFiberProductChartedSpace one_le_smooth hsrc.contMDiff htgt.contMDiff
    ((pairLocalGroupoid M).composable_transverse hsrc)
  have hemb := isSmoothEmbedding_coe_transverseFiberProduct one_le_smooth hsrc.contMDiff
    htgt.contMDiff ((pairLocalGroupoid M).composable_transverse hsrc)
  exact (((contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd)).comp
    hemb.contMDiff).contMDiffOn

/-- For any open neighborhood $U \subseteq M \times M$ of the diagonal of a finite-dimensional
boundaryless smooth manifold $(M, IM)$, `openPairLocalGroupoid U hdiag` is a smooth local Lie
groupoid. -/
theorem isLocalLieGroupoid_openPairLocalGroupoid
    (IM : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold IM ∞ M] [IM.Boundaryless] [FiniteDimensional ℝ EM]
    (U : TopologicalSpace.Opens (M × M)) (hdiag : ∀ x : M, (x, x) ∈ U) :
    IsLocalLieGroupoid (S := U) IM (IM.prod IM)
      (openPairLocalGroupoid (U : Set (M × M)) hdiag) := by
  let G : LocalGroupoid M U := openPairLocalGroupoid (U : Set (M × M)) hdiag
  have hsrc : Manifold.IsSubmersion (IM.prod IM) IM ∞ G.src :=
    (Manifold.isSubmersionOfComplement_iff.mpr fun p ↦
      IsLocalDiffeomorphAt.isSubmersionAtOfComplement_comp
        (isLocalDiffeomorph_subtype_val (I := IM.prod IM) (n := ∞) (U := U) p)
        (isSubmersionOfComplement_snd.isSubmersionAt (p : M × M))).isSubmersion
  have htgt : Manifold.IsSubmersion (IM.prod IM) IM ∞ G.tgt :=
    (Manifold.isSubmersionOfComplement_iff.mpr fun p ↦
      IsLocalDiffeomorphAt.isSubmersionAtOfComplement_comp
        (isLocalDiffeomorph_subtype_val (I := IM.prod IM) (n := ∞) (U := U) p)
        (Manifold.isSubmersionOfComplement_fst.isSubmersionAt (p : M × M))).isSubmersion
  have hunit : Manifold.IsSmoothEmbedding IM (IM.prod IM) ∞ G.unit :=
    contMDiff_id.isSmoothEmbedding_graph.codRestrict U hdiag
  have hinv_open : IsOpen G.invDom :=
    U.isOpen.preimage ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val))
  have hinv_smooth : ContMDiffOn (IM.prod IM) (IM.prod IM) ∞ G.inv G.invDom := by
    rw [← ContMDiffOn.subtypeVal_comp_iff U]
    exact (((contMDiff_snd.comp contMDiff_subtype_val).prodMk
      (contMDiff_fst.comp contMDiff_subtype_val)).contMDiffOn).congr fun _ hp ↦
      openPairLocalGroupoid_inv_coe_of_mem hdiag hp
  have hmul_open : IsOpen {p : {q : U × U // G.src q.1 = G.tgt q.2} | p.1 ∈ G.mulDom} := by
    have heq : {p : {q : U × U // G.src q.1 = G.tgt q.2} | p.1 ∈ G.mulDom} =
        (fun p : {q : U × U // G.src q.1 = G.tgt q.2} ↦ (p.1.1.1.1, p.1.2.1.2)) ⁻¹'
          (U : Set (M × M)) := Set.ext fun p ↦ ⟨fun hp ↦ hp.2, fun hp ↦ ⟨p.2, hp⟩⟩
    exact heq ▸ U.isOpen.preimage
      ((continuous_fst.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))))
  refine ⟨hsrc, htgt, hunit, hinv_open, hinv_smooth, hmul_open, ?_⟩
  let := transverseFiberProductChartedSpace one_le_smooth hsrc.contMDiff htgt.contMDiff
    (G.composable_transverse hsrc)
  have hemb := isSmoothEmbedding_coe_transverseFiberProduct one_le_smooth hsrc.contMDiff
    htgt.contMDiff (G.composable_transverse hsrc)
  rw [← ContMDiffOn.subtypeVal_comp_iff U]
  have hamb : ContMDiff ((IM.prod IM).prod (IM.prod IM)) (IM.prod IM) ∞
      (fun q : U × U ↦ (q.1.1.1, q.2.1.2)) :=
    (contMDiff_fst.comp (contMDiff_subtype_val.comp contMDiff_fst)).prodMk
      (contMDiff_snd.comp (contMDiff_subtype_val.comp contMDiff_snd))
  exact (hamb.comp hemb.contMDiff).contMDiffOn.congr fun _ hp ↦
    openPairLocalGroupoid_mul_coe_of_mem hdiag hp.2

end LocalLieGroupoid

end SymplecticGroupoid
