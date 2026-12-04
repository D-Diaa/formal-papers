module

public import PaperLib.Topology.Category.InverseSeq

import Mathlib.Tactic.Ring

/-!
# Ladder Morphisms and Induced Pro-Morphisms

This module formalizes ladder morphisms $L = (m, n, d) \colon C \to D$ between countable inverse
sequences, their identity and composition laws, canonical cone lifts and functorial induced
morphisms in `TauCeti.Pro (Type u)` and `TauCeti.Pro TopCat.{u}`, and concrete non-identity
integer tower witnesses.

## Main declarations

* `Topology.LadderHom`: ladder morphisms $L = (m, n, d)$ between inverse sequences `C` and `D`,
  with strictly increasing index sequences $m, n \colon \mathbb{N} \to \mathbb{N}$ and commuting
  level maps $d_k \colon C_{m(k)} \to D_{n(k)}$.
* `Topology.LadderHom.d_comp_bondingMap`: multi-step ladder square commutativity
  $d_j \circ f_{m(j), m(k)} = g_{n(j), n(k)} \circ d_k$ for $j \le k$.
* `Topology.LadderHom.id` and `Topology.LadderHom.comp`: identity and composition of ladder
  morphisms, together with `Topology.LadderHom.id_comp`, `Topology.LadderHom.comp_id_m`,
  `Topology.LadderHom.comp_id_n`, `Topology.LadderHom.comp_id_d`, and
  `Topology.LadderHom.continuous_comp_d`.
* `Topology.LadderHom.proTypeCone` and `Topology.LadderHom.toProTypeHom`: canonical cone and
  induced pro-morphism in `TauCeti.Pro (Type u)`, satisfying `Topology.LadderHom.toProTypeHom_π`,
  `Topology.LadderHom.id_toProTypeHom`, and `Topology.LadderHom.comp_toProTypeHom`.
* `Topology.LadderHom.proTopCone` and `Topology.LadderHom.toProTopHom`: canonical cone and induced
  pro-morphism in `TauCeti.Pro TopCat.{u}` for continuous inverse sequences and continuous level
  maps, satisfying `Topology.LadderHom.toProTopHom_π`, `Topology.LadderHom.id_toProTopHom`, and
  `Topology.LadderHom.comp_toProTopHom`.
* `Topology.dyadicIntSeq`, `Topology.quadricIntSeq`, `Topology.dyadicIntSeq_ne_quadricIntSeq`, and
  `Topology.dyadicToQuadricLadder`: distinct integer towers on $\mathbb{Z}$ and a non-identity
  ladder morphism between them.
-/

@[expose] public section

open CategoryTheory Opposite

namespace Topology

section Morphisms

universe u v w

/-- A ladder morphism $L = (m, n, d)$ between inverse sequences `C` and `D`, consisting of
strictly increasing index maps $m, n \colon \mathbb{N} \to \mathbb{N}$ and level maps
$d_k \colon C_{m(k)} \to D_{n(k)}$ making every single-step ladder square
$d_k \circ f_{m(k), m(k+1)} = g_{n(k), n(k+1)} \circ d_{k+1}$ commute. -/
@[ext]
structure LadderHom (C : InverseSeq.{u}) (D : InverseSeq.{v}) where
  /-- Source index sequence $m \colon \mathbb{N} \to \mathbb{N}$. -/
  m : ℕ → ℕ
  /-- Target index sequence $n \colon \mathbb{N} \to \mathbb{N}$. -/
  n : ℕ → ℕ
  /-- Level maps $d_k \colon C_{m(k)} \to D_{n(k)}$. -/
  d : ∀ k : ℕ, C.obj (m k) → D.obj (n k)
  /-- Strict monotonicity of the source index sequence `m`. -/
  strictMono_m : StrictMono m
  /-- Strict monotonicity of the target index sequence `n`. -/
  strictMono_n : StrictMono n
  /-- Commutativity of each single-step ladder square
  $d_k \circ f_{m(k), m(k+1)} = g_{n(k), n(k+1)} \circ d_{k+1}$. -/
  comm : ∀ (k : ℕ) (x : C.obj (m (k + 1))),
    d k (C.bondingMap (m k) (m (k + 1)) (le_of_lt (strictMono_m (Nat.lt_succ_self k))) x) =
      D.bondingMap (n k) (n (k + 1)) (le_of_lt (strictMono_n (Nat.lt_succ_self k)))
        (d (k + 1) x)

namespace LadderHom

section Basic

variable {C : InverseSeq.{u}} {D : InverseSeq.{v}} {E : InverseSeq.{w}}

/-- Monotonicity $m(j) \le m(k)$ for $j \le k$ along the source index map of a ladder morphism. -/
lemma le_m (L : LadderHom C D) {j k : ℕ} (hjk : j ≤ k) : L.m j ≤ L.m k :=
  L.strictMono_m.monotone hjk

/-- Monotonicity $n(j) \le n(k)$ for $j \le k$ along the target index map of a ladder morphism. -/
lemma le_n (L : LadderHom C D) {j k : ℕ} (hjk : j ≤ k) : L.n j ≤ L.n k :=
  L.strictMono_n.monotone hjk

/-- Lower bound $k \le m(k)$ for the source index map of a ladder morphism. -/
lemma id_le_m (L : LadderHom C D) (k : ℕ) : k ≤ L.m k :=
  L.strictMono_m.id_le k

/-- Lower bound $k \le n(k)$ for the target index map of a ladder morphism. -/
lemma id_le_n (L : LadderHom C D) (k : ℕ) : k ≤ L.n k :=
  L.strictMono_n.id_le k

/-- Multi-step ladder square commutativity
$d_j \circ f_{m(j), m(k)} = g_{n(j), n(k)} \circ d_k$ for $j \le k$. -/
lemma d_comp_bondingMap (L : LadderHom C D) {j k : ℕ} (hjk : j ≤ k) (x : C.obj (L.m k)) :
    L.d j (C.bondingMap (L.m j) (L.m k) (L.le_m hjk) x) =
      D.bondingMap (L.n j) (L.n k) (L.le_n hjk) (L.d k x) := by
  induction hjk with
  | refl => simp
  | @step l hjl ih =>
    have hml : L.m l ≤ L.m (l + 1) := le_of_lt (L.strictMono_m (Nat.lt_succ_self l))
    have hnl : L.n l ≤ L.n (l + 1) := le_of_lt (L.strictMono_n (Nat.lt_succ_self l))
    rw [← C.bondingMap_comp (L.le_m hjl) hml, ih, L.comm l x,
      D.bondingMap_comp (L.le_n hjl) hnl]

/-- The identity ladder morphism $\mathrm{id}_C \colon C \to C$ on an inverse sequence `C`. -/
def id (C : InverseSeq.{u}) : LadderHom C C where
  m k := k
  n k := k
  d _ := _root_.id
  strictMono_m := strictMono_id
  strictMono_n := strictMono_id
  comm _ _ := rfl

/-- Definitional unfolding of `Topology.LadderHom.id`. -/
lemma id_def (C : InverseSeq.{u}) :
    LadderHom.id C =
      { m := fun k ↦ k
        n := fun k ↦ k
        d := fun _ ↦ _root_.id
        strictMono_m := strictMono_id
        strictMono_n := strictMono_id
        comm := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
lemma id_m (C : InverseSeq.{u}) (k : ℕ) : (LadderHom.id C).m k = k := rfl

@[simp, grind =]
lemma id_n (C : InverseSeq.{u}) (k : ℕ) : (LadderHom.id C).n k = k := rfl

@[simp, grind =]
lemma id_d (C : InverseSeq.{u}) (k : ℕ) (x : C.obj k) : (LadderHom.id C).d k x = x := rfl

/-- Diagrammatic composition `L₁.comp L₂` of ladder morphisms $L_1 \colon C \to D$ and
$L_2 \colon D \to E$, with source index map $m_1 \circ m_2$, target index map $n_2$, and $k$-th
level map $d_{2,k} \circ g_{m_2(k), n_1(m_2(k))} \circ d_{1, m_2(k)}$. -/
def comp (L₁ : LadderHom C D) (L₂ : LadderHom D E) : LadderHom C E where
  m k := L₁.m (L₂.m k)
  n k := L₂.n k
  d k x :=
    L₂.d k (D.bondingMap (L₂.m k) (L₁.n (L₂.m k)) (L₁.id_le_n (L₂.m k)) (L₁.d (L₂.m k) x))
  strictMono_m := L₁.strictMono_m.comp L₂.strictMono_m
  strictMono_n := L₂.strictMono_n
  comm k x := by
    have hab : L₂.m k ≤ L₂.m (k + 1) := le_of_lt (L₂.strictMono_m (Nat.lt_succ_self k))
    rw [L₁.d_comp_bondingMap hab x, D.bondingMap_comp (L₁.id_le_n (L₂.m k)) (L₁.le_n hab),
      ← D.bondingMap_comp hab (L₁.id_le_n (L₂.m (k + 1))), L₂.comm k]

/-- Definitional unfolding of `Topology.LadderHom.comp`. -/
lemma comp_def (L₁ : LadderHom C D) (L₂ : LadderHom D E) :
    L₁.comp L₂ =
      { m := fun k ↦ L₁.m (L₂.m k)
        n := fun k ↦ L₂.n k
        d := fun k x ↦
          L₂.d k (D.bondingMap (L₂.m k) (L₁.n (L₂.m k)) (L₁.id_le_n (L₂.m k))
            (L₁.d (L₂.m k) x))
        strictMono_m := L₁.strictMono_m.comp L₂.strictMono_m
        strictMono_n := L₂.strictMono_n
        comm := fun k x ↦ by
          have hab : L₂.m k ≤ L₂.m (k + 1) := le_of_lt (L₂.strictMono_m (Nat.lt_succ_self k))
          rw [L₁.d_comp_bondingMap hab x, D.bondingMap_comp (L₁.id_le_n (L₂.m k)) (L₁.le_n hab),
            ← D.bondingMap_comp hab (L₁.id_le_n (L₂.m (k + 1))), L₂.comm k] } := rfl

@[simp, grind =]
lemma comp_m (L₁ : LadderHom C D) (L₂ : LadderHom D E) (k : ℕ) :
    (L₁.comp L₂).m k = L₁.m (L₂.m k) := rfl

@[simp, grind =]
lemma comp_n (L₁ : LadderHom C D) (L₂ : LadderHom D E) (k : ℕ) :
    (L₁.comp L₂).n k = L₂.n k := rfl

@[simp, grind =]
lemma comp_d (L₁ : LadderHom C D) (L₂ : LadderHom D E) (k : ℕ) (x : C.obj (L₁.m (L₂.m k))) :
    (L₁.comp L₂).d k x =
      L₂.d k (D.bondingMap (L₂.m k) (L₁.n (L₂.m k)) (L₁.id_le_n (L₂.m k))
        (L₁.d (L₂.m k) x)) := rfl

/-- Left identity law `(LadderHom.id C).comp L = L` ($L \circ \mathrm{id}_C = L$). -/
@[simp, grind =]
lemma id_comp (L : LadderHom C D) : (LadderHom.id C).comp L = L := by
  refine LadderHom.ext rfl rfl (heq_of_eq ?_)
  funext k x
  exact congrArg (L.d k) (congrFun (C.bondingMap_self (L.m k)) x)

/-- Source index sequence of `L.comp (LadderHom.id D)` ($\mathrm{id}_D \circ L$). -/
lemma comp_id_m (L : LadderHom C D) (j : ℕ) : (L.comp (LadderHom.id D)).m j = L.m j := rfl

/-- Target index sequence of `L.comp (LadderHom.id D)` ($\mathrm{id}_D \circ L$). -/
lemma comp_id_n (L : LadderHom C D) (j : ℕ) : (L.comp (LadderHom.id D)).n j = j := rfl

/-- Level maps of `L.comp (LadderHom.id D)` ($\mathrm{id}_D \circ L$), given by
$g_{j, n(j)} \circ d_j$. -/
lemma comp_id_d (L : LadderHom C D) (j : ℕ) (x : C.obj (L.m j)) :
    (L.comp (LadderHom.id D)).d j x =
      D.bondingMap j (L.n j) (L.id_le_n j) (L.d j x) := rfl

/-- Composition of ladder morphisms preserves continuity of level maps when the intermediate
sequence `D` has continuous bonding maps and both `L₁` and `L₂` have continuous level maps. -/
lemma continuous_comp_d {L₁ : LadderHom C D} {L₂ : LadderHom D E}
    [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    [∀ n, TopologicalSpace (E.obj n)] (hD : ∀ n, Continuous (D.bond n))
    (hd₁ : ∀ k, Continuous (L₁.d k)) (hd₂ : ∀ k, Continuous (L₂.d k)) (k : ℕ) :
    Continuous ((L₁.comp L₂).d k) :=
  (hd₂ k).comp ((D.continuous_bondingMap hD (L₁.id_le_n (L₂.m k))).comp (hd₁ (L₂.m k)))

end Basic

end LadderHom

end Morphisms

namespace LadderHom

section ProType

universe u

variable {C D E : InverseSeq.{u}}

/-- The compatible cone in `TauCeti.Pro (Type u)` with vertex `C.toProType` over
`D.smallTypeDiagram ⋙ TauCeti.Pro.const` induced by a ladder morphism `L : LadderHom C D`. -/
noncomputable def proTypeCone (L : LadderHom C D) :
    Limits.Cone (D.smallTypeDiagram ⋙ TauCeti.Pro.const) where
  pt := C.toProType
  π :=
    { app := fun j ↦
        TauCeti.Pro.π C.smallTypeDiagram
            (AsSmall.up.obj (Opposite.op (L.m (AsSmall.down.obj j).unop))) ≫
          TauCeti.Pro.const.map
            (TypeCat.ofHom fun x ↦
              D.bondingMap (AsSmall.down.obj j).unop (L.n (AsSmall.down.obj j).unop)
                (L.id_le_n _) (L.d _ x))
      naturality := fun j' j φ ↦ by
        let a : ℕ := (AsSmall.down.obj j).unop
        let a' : ℕ := (AsSmall.down.obj j').unop
        have haa' : a ≤ a' := leOfHom (AsSmall.down.map φ).unop
        let u' : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (L.m a'))
        let u : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (L.m a))
        let ψ : u' ⟶ u := AsSmall.up.map (homOfLE (L.le_m haa')).op
        let f' : C.smallTypeDiagram.obj u' ⟶ D.smallTypeDiagram.obj j' :=
          TypeCat.ofHom fun x ↦ D.bondingMap a' (L.n a') (L.id_le_n a') (L.d a' x)
        let f : C.smallTypeDiagram.obj u ⟶ D.smallTypeDiagram.obj j :=
          TypeCat.ofHom fun x ↦ D.bondingMap a (L.n a) (L.id_le_n a) (L.d a x)
        have hf : f' ≫ D.smallTypeDiagram.map φ = C.smallTypeDiagram.map ψ ≫ f := by
          ext x
          change D.bondingMap a a' haa' (D.bondingMap a' (L.n a') (L.id_le_n a') (L.d a' x)) =
            D.bondingMap a (L.n a) (L.id_le_n a)
              (L.d a (C.bondingMap (L.m a) (L.m a') (L.le_m haa') x))
          rw [L.d_comp_bondingMap haa' x, D.bondingMap_comp (L.id_le_n a) (L.le_n haa'),
            D.bondingMap_comp haa' (L.id_le_n a')]
        have hstep :
            (TauCeti.Pro.π C.smallTypeDiagram u' ≫ TauCeti.Pro.const.map f') ≫
              TauCeti.Pro.const.map (D.smallTypeDiagram.map φ) =
            TauCeti.Pro.π C.smallTypeDiagram u ≫ TauCeti.Pro.const.map f := by
          rw [Category.assoc, ← TauCeti.Pro.const.map_comp, hf,
            TauCeti.Pro.const.map_comp, TauCeti.Pro.π_naturality_assoc]
        exact (Category.id_comp _).trans hstep.symm }

@[simp, grind =]
lemma proTypeCone_pt (L : LadderHom C D) : L.proTypeCone.pt = C.toProType := rfl

@[simp, grind =]
lemma proTypeCone_π_app (L : LadderHom C D) (j : AsSmall.{u} ℕᵒᵖ) :
    L.proTypeCone.π.app j =
      TauCeti.Pro.π C.smallTypeDiagram
          (AsSmall.up.obj (Opposite.op (L.m (AsSmall.down.obj j).unop))) ≫
        TauCeti.Pro.const.map
          (TypeCat.ofHom fun x ↦
            D.bondingMap (AsSmall.down.obj j).unop (L.n (AsSmall.down.obj j).unop)
              (L.id_le_n _) (L.d _ x)) := rfl

/-- Definitional characterization of `Topology.LadderHom.proTypeCone` by its vertex and stage
projections. -/
lemma proTypeCone_def (L : LadderHom C D) :
    L.proTypeCone.pt = C.toProType ∧
      ∀ j : AsSmall.{u} ℕᵒᵖ,
        L.proTypeCone.π.app j =
          TauCeti.Pro.π C.smallTypeDiagram
              (AsSmall.up.obj (Opposite.op (L.m (AsSmall.down.obj j).unop))) ≫
            TauCeti.Pro.const.map
              (TypeCat.ofHom fun x ↦
                D.bondingMap (AsSmall.down.obj j).unop (L.n (AsSmall.down.obj j).unop)
                  (L.id_le_n _) (L.d _ x)) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The canonical pro-morphism `[L] : C.toProType ⟶ D.toProType` in `TauCeti.Pro (Type u)`
induced by a ladder morphism `L : LadderHom C D` via universal cone lifting. -/
noncomputable def toProTypeHom (L : LadderHom C D) : C.toProType ⟶ D.toProType :=
  TauCeti.Pro.lift L.proTypeCone

/-- Definitional unfolding of `Topology.LadderHom.toProTypeHom`. -/
lemma toProTypeHom_def (L : LadderHom C D) :
    L.toProTypeHom = TauCeti.Pro.lift L.proTypeCone := rfl

/-- Stage projection identity for `L.toProTypeHom` at an arbitrary index `j : AsSmall.{u} ℕᵒᵖ`. -/
lemma toProTypeHom_π_app (L : LadderHom C D) (j : AsSmall.{u} ℕᵒᵖ) :
    L.toProTypeHom ≫ TauCeti.Pro.π D.smallTypeDiagram j =
      TauCeti.Pro.π C.smallTypeDiagram
          (AsSmall.up.obj (Opposite.op (L.m (AsSmall.down.obj j).unop))) ≫
        TauCeti.Pro.const.map
          (TypeCat.ofHom fun x ↦
            D.bondingMap (AsSmall.down.obj j).unop (L.n (AsSmall.down.obj j).unop)
              (L.id_le_n _) (L.d _ x)) :=
  TauCeti.Pro.lift_π L.proTypeCone j

/-- Stage projection identity $\pi_{D, j} \circ [L] = c(g_{j, n(j)} \circ d_j) \circ \pi_{C, m(j)}$
in `TauCeti.Pro (Type u)` for every $j \in \mathbb{N}$. -/
@[reassoc (attr := simp)]
lemma toProTypeHom_π (L : LadderHom C D) (j : ℕ) :
    L.toProTypeHom ≫ TauCeti.Pro.π D.smallTypeDiagram (AsSmall.up.obj (Opposite.op j)) =
      TauCeti.Pro.π C.smallTypeDiagram (AsSmall.up.obj (Opposite.op (L.m j))) ≫
        TauCeti.Pro.const.map
          (TypeCat.ofHom fun x ↦ D.bondingMap j (L.n j) (L.id_le_n j) (L.d j x)) :=
  L.toProTypeHom_π_app (AsSmall.up.obj (Opposite.op j))

/-- The identity ladder morphism on `C` induces the identity pro-morphism on `C.toProType`. -/
@[simp, grind =]
lemma id_toProTypeHom (C : InverseSeq.{u}) :
    (LadderHom.id C).toProTypeHom = 𝟙 C.toProType := by
  refine TauCeti.Pro.hom_ext fun j ↦ ?_
  let k : ℕ := (AsSmall.down.obj j).unop
  let f : C.smallTypeDiagram.obj j ⟶ C.smallTypeDiagram.obj j :=
    TypeCat.ofHom fun x ↦
      C.bondingMap k ((LadderHom.id C).n k) ((LadderHom.id C).id_le_n k) ((LadderHom.id C).d k x)
  have hid : f = 𝟙 (C.smallTypeDiagram.obj j) := by
    ext x
    exact congrFun (C.bondingMap_self k) x
  have h1 :
      (LadderHom.id C).toProTypeHom ≫ TauCeti.Pro.π C.smallTypeDiagram j =
        TauCeti.Pro.π C.smallTypeDiagram j ≫ TauCeti.Pro.const.map f :=
    (LadderHom.id C).toProTypeHom_π_app j
  rw [h1, hid, TauCeti.Pro.const.map_id, Category.comp_id, Category.id_comp]

/-- Functoriality `[L₁.comp L₂] = [L₁] ≫ [L₂]` of induced pro-morphisms in
`TauCeti.Pro (Type u)`. -/
@[simp, grind =]
lemma comp_toProTypeHom (L₁ : LadderHom C D) (L₂ : LadderHom D E) :
    (L₁.comp L₂).toProTypeHom = L₁.toProTypeHom ≫ L₂.toProTypeHom := by
  refine TauCeti.Pro.hom_ext fun j ↦ ?_
  let k : ℕ := (AsSmall.down.obj j).unop
  let j₁ : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (L₂.m k))
  let j₀ : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (L₁.m (L₂.m k)))
  let f₁ : C.smallTypeDiagram.obj j₀ ⟶ D.smallTypeDiagram.obj j₁ :=
    TypeCat.ofHom fun x ↦
      D.bondingMap (L₂.m k) (L₁.n (L₂.m k)) (L₁.id_le_n (L₂.m k)) (L₁.d (L₂.m k) x)
  let f₂ : D.smallTypeDiagram.obj j₁ ⟶ E.smallTypeDiagram.obj j :=
    TypeCat.ofHom fun y ↦ E.bondingMap k (L₂.n k) (L₂.id_le_n k) (L₂.d k y)
  let f₁₂ : C.smallTypeDiagram.obj j₀ ⟶ E.smallTypeDiagram.obj j :=
    TypeCat.ofHom fun x ↦
      E.bondingMap k ((L₁.comp L₂).n k) ((L₁.comp L₂).id_le_n k) ((L₁.comp L₂).d k x)
  have hf : f₁ ≫ f₂ = f₁₂ := rfl
  have h₁ :
      L₁.toProTypeHom ≫ TauCeti.Pro.π D.smallTypeDiagram j₁ =
        TauCeti.Pro.π C.smallTypeDiagram j₀ ≫ TauCeti.Pro.const.map f₁ :=
    L₁.toProTypeHom_π_app j₁
  have h₂ :
      L₂.toProTypeHom ≫ TauCeti.Pro.π E.smallTypeDiagram j =
        TauCeti.Pro.π D.smallTypeDiagram j₁ ≫ TauCeti.Pro.const.map f₂ :=
    L₂.toProTypeHom_π_app j
  have h₁₂ :
      (L₁.comp L₂).toProTypeHom ≫ TauCeti.Pro.π E.smallTypeDiagram j =
        TauCeti.Pro.π C.smallTypeDiagram j₀ ≫ TauCeti.Pro.const.map f₁₂ :=
    (L₁.comp L₂).toProTypeHom_π_app j
  rw [h₁₂, ← hf, TauCeti.Pro.const.map_comp, ← Category.assoc, ← h₁,
    Category.assoc, ← h₂, Category.assoc]

end ProType

section ProTop

universe u

variable {C D E : InverseSeq.{u}}
  [∀ n, TopologicalSpace (C.obj n)]
  [∀ n, TopologicalSpace (D.obj n)]
  [∀ n, TopologicalSpace (E.obj n)]

/-- The compatible cone in `TauCeti.Pro TopCat.{u}` with vertex `C.toProTop hC` over
`D.smallTopDiagram hD ⋙ TauCeti.Pro.const` induced by a continuous ladder morphism `L`. -/
noncomputable def proTopCone (L : LadderHom C D)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) :
    Limits.Cone (D.smallTopDiagram hD ⋙ TauCeti.Pro.const) where
  pt := C.toProTop hC
  π :=
    { app := fun j ↦
        TauCeti.Pro.π (C.smallTopDiagram hC)
            (AsSmall.up.obj (Opposite.op (L.m (AsSmall.down.obj j).unop))) ≫
          TauCeti.Pro.const.map
            (TopCat.ofHom
              ⟨fun x ↦ D.bondingMap (AsSmall.down.obj j).unop (L.n (AsSmall.down.obj j).unop)
                  (L.id_le_n _) (L.d _ x),
                (D.continuous_bondingMap hD (L.id_le_n _)).comp (hd _)⟩)
      naturality := fun j' j φ ↦ by
        let a : ℕ := (AsSmall.down.obj j).unop
        let a' : ℕ := (AsSmall.down.obj j').unop
        have haa' : a ≤ a' := leOfHom (AsSmall.down.map φ).unop
        let u' : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (L.m a'))
        let u : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (L.m a))
        let ψ : u' ⟶ u := AsSmall.up.map (homOfLE (L.le_m haa')).op
        let f' : (C.smallTopDiagram hC).obj u' ⟶ (D.smallTopDiagram hD).obj j' :=
          TopCat.ofHom
            ⟨fun x ↦ D.bondingMap a' (L.n a') (L.id_le_n a') (L.d a' x),
              (D.continuous_bondingMap hD (L.id_le_n a')).comp (hd a')⟩
        let f : (C.smallTopDiagram hC).obj u ⟶ (D.smallTopDiagram hD).obj j :=
          TopCat.ofHom
            ⟨fun x ↦ D.bondingMap a (L.n a) (L.id_le_n a) (L.d a x),
              (D.continuous_bondingMap hD (L.id_le_n a)).comp (hd a)⟩
        have hf : f' ≫ (D.smallTopDiagram hD).map φ = (C.smallTopDiagram hC).map ψ ≫ f := by
          ext x
          change D.bondingMap a a' haa' (D.bondingMap a' (L.n a') (L.id_le_n a') (L.d a' x)) =
            D.bondingMap a (L.n a) (L.id_le_n a)
              (L.d a (C.bondingMap (L.m a) (L.m a') (L.le_m haa') x))
          rw [L.d_comp_bondingMap haa' x, D.bondingMap_comp (L.id_le_n a) (L.le_n haa'),
            D.bondingMap_comp haa' (L.id_le_n a')]
        have hstep :
            (TauCeti.Pro.π (C.smallTopDiagram hC) u' ≫ TauCeti.Pro.const.map f') ≫
              TauCeti.Pro.const.map ((D.smallTopDiagram hD).map φ) =
            TauCeti.Pro.π (C.smallTopDiagram hC) u ≫ TauCeti.Pro.const.map f := by
          rw [Category.assoc, ← TauCeti.Pro.const.map_comp, hf,
            TauCeti.Pro.const.map_comp, TauCeti.Pro.π_naturality_assoc]
        exact (Category.id_comp _).trans hstep.symm }

@[simp, grind =]
lemma proTopCone_pt (L : LadderHom C D)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) :
    (L.proTopCone hC hD hd).pt = C.toProTop hC := rfl

@[simp, grind =]
lemma proTopCone_π_app (L : LadderHom C D)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) (j : AsSmall.{u} ℕᵒᵖ) :
    (L.proTopCone hC hD hd).π.app j =
      TauCeti.Pro.π (C.smallTopDiagram hC)
          (AsSmall.up.obj (Opposite.op (L.m (AsSmall.down.obj j).unop))) ≫
        TauCeti.Pro.const.map
          (TopCat.ofHom
            ⟨fun x ↦ D.bondingMap (AsSmall.down.obj j).unop (L.n (AsSmall.down.obj j).unop)
                (L.id_le_n _) (L.d _ x),
              (D.continuous_bondingMap hD (L.id_le_n _)).comp (hd _)⟩) := rfl

/-- Definitional characterization of `Topology.LadderHom.proTopCone` by its vertex and stage
projections. -/
lemma proTopCone_def (L : LadderHom C D)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) :
    (L.proTopCone hC hD hd).pt = C.toProTop hC ∧
      ∀ j : AsSmall.{u} ℕᵒᵖ,
        (L.proTopCone hC hD hd).π.app j =
          TauCeti.Pro.π (C.smallTopDiagram hC)
              (AsSmall.up.obj (Opposite.op (L.m (AsSmall.down.obj j).unop))) ≫
            TauCeti.Pro.const.map
              (TopCat.ofHom
                ⟨fun x ↦
                    D.bondingMap (AsSmall.down.obj j).unop (L.n (AsSmall.down.obj j).unop)
                      (L.id_le_n _) (L.d _ x),
                  (D.continuous_bondingMap hD (L.id_le_n _)).comp (hd _)⟩) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The canonical pro-morphism `[L]ₜₒₚ : C.toProTop hC ⟶ D.toProTop hD` in
`TauCeti.Pro TopCat.{u}` induced by a continuous ladder morphism `L`. -/
noncomputable def toProTopHom (L : LadderHom C D)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) : C.toProTop hC ⟶ D.toProTop hD :=
  TauCeti.Pro.lift (L.proTopCone hC hD hd)

/-- Definitional unfolding of `Topology.LadderHom.toProTopHom`. -/
lemma toProTopHom_def (L : LadderHom C D)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) :
    L.toProTopHom hC hD hd = TauCeti.Pro.lift (L.proTopCone hC hD hd) := rfl

/-- Stage projection identity for `L.toProTopHom` at an arbitrary index `j : AsSmall.{u} ℕᵒᵖ`. -/
lemma toProTopHom_π_app (L : LadderHom C D)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) (j : AsSmall.{u} ℕᵒᵖ) :
    L.toProTopHom hC hD hd ≫ TauCeti.Pro.π (D.smallTopDiagram hD) j =
      TauCeti.Pro.π (C.smallTopDiagram hC)
          (AsSmall.up.obj (Opposite.op (L.m (AsSmall.down.obj j).unop))) ≫
        TauCeti.Pro.const.map
          (TopCat.ofHom
            ⟨fun x ↦ D.bondingMap (AsSmall.down.obj j).unop (L.n (AsSmall.down.obj j).unop)
                (L.id_le_n _) (L.d _ x),
              (D.continuous_bondingMap hD (L.id_le_n _)).comp (hd _)⟩) :=
  TauCeti.Pro.lift_π (L.proTopCone hC hD hd) j

/-- Stage projection identity
$\pi_{D, j} \circ [L]_{\mathrm{top}} = c(g_{j, n(j)} \circ d_j) \circ \pi_{C, m(j)}$ in
`TauCeti.Pro TopCat.{u}` for every $j \in \mathbb{N}$. -/
@[reassoc (attr := simp)]
lemma toProTopHom_π (L : LadderHom C D)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (L.d k)) (j : ℕ) :
    L.toProTopHom hC hD hd ≫
        TauCeti.Pro.π (D.smallTopDiagram hD) (AsSmall.up.obj (Opposite.op j)) =
      TauCeti.Pro.π (C.smallTopDiagram hC) (AsSmall.up.obj (Opposite.op (L.m j))) ≫
        TauCeti.Pro.const.map
          (TopCat.ofHom
            ⟨fun x ↦ D.bondingMap j (L.n j) (L.id_le_n j) (L.d j x),
              (D.continuous_bondingMap hD (L.id_le_n j)).comp (hd j)⟩) :=
  L.toProTopHom_π_app hC hD hd (AsSmall.up.obj (Opposite.op j))

/-- The identity ladder morphism on a continuous inverse sequence `C` induces the identity
pro-morphism on `C.toProTop hC` in `TauCeti.Pro TopCat.{u}`. -/
@[simp, grind =]
lemma id_toProTopHom (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n))
    (hid : ∀ k, Continuous ((LadderHom.id C).d k) := fun _ ↦ continuous_id) :
    (LadderHom.id C).toProTopHom hC hC hid = 𝟙 (C.toProTop hC) := by
  refine TauCeti.Pro.hom_ext fun j ↦ ?_
  let k : ℕ := (AsSmall.down.obj j).unop
  let f : (C.smallTopDiagram hC).obj j ⟶ (C.smallTopDiagram hC).obj j :=
    TopCat.ofHom
      ⟨fun x ↦
          C.bondingMap k ((LadderHom.id C).n k) ((LadderHom.id C).id_le_n k)
            ((LadderHom.id C).d k x),
        (C.continuous_bondingMap hC ((LadderHom.id C).id_le_n k)).comp (hid k)⟩
  have hmap : f = 𝟙 ((C.smallTopDiagram hC).obj j) := by
    ext x
    exact congrFun (C.bondingMap_self k) x
  have h1 :
      (LadderHom.id C).toProTopHom hC hC hid ≫ TauCeti.Pro.π (C.smallTopDiagram hC) j =
        TauCeti.Pro.π (C.smallTopDiagram hC) j ≫ TauCeti.Pro.const.map f :=
    (LadderHom.id C).toProTopHom_π_app hC hC hid j
  rw [h1, hmap, TauCeti.Pro.const.map_id, Category.comp_id, Category.id_comp]

/-- Functoriality `[L₁.comp L₂]ₜₒₚ = [L₁]ₜₒₚ ≫ [L₂]ₜₒₚ` of induced pro-morphisms in
`TauCeti.Pro TopCat.{u}`. -/
@[simp, grind =]
lemma comp_toProTopHom (L₁ : LadderHom C D) (L₂ : LadderHom D E)
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hE : ∀ n, Continuous (E.bond n))
    (hd₁ : ∀ k, Continuous (L₁.d k)) (hd₂ : ∀ k, Continuous (L₂.d k))
    (hd₁₂ : ∀ k, Continuous ((L₁.comp L₂).d k) :=
      LadderHom.continuous_comp_d hD hd₁ hd₂) :
    (L₁.comp L₂).toProTopHom hC hE hd₁₂ =
      L₁.toProTopHom hC hD hd₁ ≫ L₂.toProTopHom hD hE hd₂ := by
  refine TauCeti.Pro.hom_ext fun j ↦ ?_
  let k : ℕ := (AsSmall.down.obj j).unop
  let j₁ : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (L₂.m k))
  let j₀ : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (L₁.m (L₂.m k)))
  let f₁ : (C.smallTopDiagram hC).obj j₀ ⟶ (D.smallTopDiagram hD).obj j₁ :=
    TopCat.ofHom
      ⟨fun x ↦ D.bondingMap (L₂.m k) (L₁.n (L₂.m k)) (L₁.id_le_n (L₂.m k)) (L₁.d (L₂.m k) x),
        (D.continuous_bondingMap hD (L₁.id_le_n (L₂.m k))).comp (hd₁ (L₂.m k))⟩
  let f₂ : (D.smallTopDiagram hD).obj j₁ ⟶ (E.smallTopDiagram hE).obj j :=
    TopCat.ofHom
      ⟨fun y ↦ E.bondingMap k (L₂.n k) (L₂.id_le_n k) (L₂.d k y),
        (E.continuous_bondingMap hE (L₂.id_le_n k)).comp (hd₂ k)⟩
  let f₁₂ : (C.smallTopDiagram hC).obj j₀ ⟶ (E.smallTopDiagram hE).obj j :=
    TopCat.ofHom
      ⟨fun x ↦
          E.bondingMap k ((L₁.comp L₂).n k) ((L₁.comp L₂).id_le_n k) ((L₁.comp L₂).d k x),
        (E.continuous_bondingMap hE ((L₁.comp L₂).id_le_n k)).comp (hd₁₂ k)⟩
  have hf : f₁ ≫ f₂ = f₁₂ := rfl
  have h₁ :
      L₁.toProTopHom hC hD hd₁ ≫ TauCeti.Pro.π (D.smallTopDiagram hD) j₁ =
        TauCeti.Pro.π (C.smallTopDiagram hC) j₀ ≫ TauCeti.Pro.const.map f₁ :=
    L₁.toProTopHom_π_app hC hD hd₁ j₁
  have h₂ :
      L₂.toProTopHom hD hE hd₂ ≫ TauCeti.Pro.π (E.smallTopDiagram hE) j =
        TauCeti.Pro.π (D.smallTopDiagram hD) j₁ ≫ TauCeti.Pro.const.map f₂ :=
    L₂.toProTopHom_π_app hD hE hd₂ j
  have h₁₂ :
      (L₁.comp L₂).toProTopHom hC hE hd₁₂ ≫ TauCeti.Pro.π (E.smallTopDiagram hE) j =
        TauCeti.Pro.π (C.smallTopDiagram hC) j₀ ≫ TauCeti.Pro.const.map f₁₂ :=
    (L₁.comp L₂).toProTopHom_π_app hC hE hd₁₂ j
  rw [h₁₂, ← hf, TauCeti.Pro.const.map_comp, ← Category.assoc, ← h₁,
    Category.assoc, ← h₂, Category.assoc]

end ProTop

end LadderHom

section Witnesses

/-- The dyadic integer tower $(\mathbb{Z}, x \mapsto 2x)_{n \in \mathbb{N}}$. -/
abbrev dyadicIntSeq : InverseSeq.{0} where
  obj _ := ℤ
  bond _ x := 2 * x

/-- The quadric integer tower $(\mathbb{Z}, y \mapsto 4y)_{n \in \mathbb{N}}$. -/
abbrev quadricIntSeq : InverseSeq.{0} where
  obj _ := ℤ
  bond _ y := 4 * y

/-- The dyadic and quadric integer towers are distinct inverse sequences on $\mathbb{Z}$. -/
theorem dyadicIntSeq_ne_quadricIntSeq : dyadicIntSeq ≠ quadricIntSeq := by
  intro h
  have h0 : HEq dyadicIntSeq.bond quadricIntSeq.bond := h ▸ HEq.rfl
  have h1 : (2 : ℤ) * 1 = 4 * 1 := congrFun (congrFun (eq_of_heq h0) 0) 1
  omega

/-- Doubling $k \mapsto 2k$ on $\mathbb{N}$ is strictly increasing. -/
lemma strictMono_mul_two : StrictMono (fun k : ℕ ↦ 2 * k) :=
  fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab Nat.zero_lt_two

/-- Non-identity ladder morphism from `Topology.dyadicIntSeq` to `Topology.quadricIntSeq` with
source index map $m(k) = 2k$, target index map $n(k) = k$, and level maps $d_k(x) = 3x$. -/
def dyadicToQuadricLadder : LadderHom dyadicIntSeq quadricIntSeq where
  m k := 2 * k
  n k := k
  d _ x := 3 * x
  strictMono_m := strictMono_mul_two
  strictMono_n := strictMono_id
  comm k x := by
    have hlhs : dyadicIntSeq.bondingMap (2 * k) (2 * (k + 1))
        (le_of_lt (strictMono_mul_two (Nat.lt_succ_self k))) x = 4 * x := by
      have hstep1 := dyadicIntSeq.bondingMap_succ_right (Nat.le_succ (2 * k)) x
      have hstep2 := dyadicIntSeq.bondingMap_succ (2 * k) (dyadicIntSeq.bond (2 * k + 1) x)
      exact (hstep1.trans hstep2).trans (by dsimp [dyadicIntSeq]; ring)
    rw [hlhs, quadricIntSeq.bondingMap_succ k (3 * x)]
    dsimp [dyadicIntSeq, quadricIntSeq]
    ring

/-- Definitional unfolding of `Topology.dyadicToQuadricLadder`. -/
lemma dyadicToQuadricLadder_def :
    dyadicToQuadricLadder =
      { m := fun k ↦ 2 * k
        n := fun k ↦ k
        d := fun _ x ↦ 3 * x
        strictMono_m := strictMono_mul_two
        strictMono_n := strictMono_id
        comm := fun k x ↦ by
          have hlhs : dyadicIntSeq.bondingMap (2 * k) (2 * (k + 1))
              (le_of_lt (strictMono_mul_two (Nat.lt_succ_self k))) x = 4 * x := by
            have hstep1 := dyadicIntSeq.bondingMap_succ_right (Nat.le_succ (2 * k)) x
            have hstep2 := dyadicIntSeq.bondingMap_succ (2 * k)
              (dyadicIntSeq.bond (2 * k + 1) x)
            exact (hstep1.trans hstep2).trans (by dsimp [dyadicIntSeq]; ring)
          rw [hlhs, quadricIntSeq.bondingMap_succ k (3 * x)]
          dsimp [dyadicIntSeq, quadricIntSeq]
          ring } := rfl

@[simp, grind =]
lemma dyadicToQuadricLadder_m (k : ℕ) : dyadicToQuadricLadder.m k = 2 * k := rfl

@[simp, grind =]
lemma dyadicToQuadricLadder_n (k : ℕ) : dyadicToQuadricLadder.n k = k := rfl

@[simp, grind =]
lemma dyadicToQuadricLadder_d (k : ℕ) (x : ℤ) : dyadicToQuadricLadder.d k x = 3 * x := rfl

/-- Witness that `Topology.dyadicToQuadricLadder` has a non-identity source index map
($m(1) = 2 \neq 1$). -/
theorem dyadicToQuadricLadder_m_one_ne_one : dyadicToQuadricLadder.m 1 ≠ 1 := by
  simp

end Witnesses

end Topology
