module

public import PaperLib.Topology.Category.LadderHom

/-!
# Morita Zigzag Pro-Isomorphisms and Categorical Pro-Isomorphisms

This module formalizes Morita zigzag pro-isomorphisms $Z = (m, n, d, u)$ between countable inverse
sequences, their underlying ladder morphisms, reflexivity, shifted symmetry, and interleaved
transitivity, canonical truncation and telescoping zigzags, continuity preservation, the
pro-isomorphism and topological pro-isomorphism relations, and induced categorical isomorphisms in
`TauCeti.Pro (Type u)` and `TauCeti.Pro TopCat.{u}`.

## Main declarations

* `Topology.ZigzagIso`: Morita zigzag pro-isomorphisms $Z = (m, n, d, u)$ between countable inverse
  sequences `C` and `D`, with strictly increasing index maps
  $m, n \colon \mathbb{N} \to \mathbb{N}$, downwards maps $d_k \colon C_{m(k)} \to D_{n(k)}$, and
  upwards maps $u_k \colon D_{n(k+1)} \to C_{m(k)}$ making every adjacent upper and lower triangle
  commute.
* `Topology.ZigzagIso.toLadderHom`, `Topology.ZigzagIso.d_comp_bondingMap`, and
  `Topology.ZigzagIso.u_comp_bondingMap`: underlying ladder morphism obtained by forgetting `u`, and
  multi-step commutativity of the downwards and upwards level maps.
* `Topology.ZigzagIso.refl`, `Topology.ZigzagIso.symm`, `Topology.ZigzagIso.transTargetStep`, and
  `Topology.ZigzagIso.trans`: identity, shifted symmetry, and interleaved composition of zigzag
  pro-isomorphisms.
* `Topology.ZigzagIso.truncate` and `Topology.ZigzagIso.telescope`: canonical zigzag
  pro-isomorphisms from `C` to its $p$-truncation `C.truncate p` and to any telescoping
  `C.telescope m hm`.
* `Topology.ZigzagIso.IsContinuous`: continuity predicate for a zigzag pro-isomorphism between
  topological inverse sequences, together with closure under `refl`, `symm`, `trans`, `truncate`,
  and `telescope`.
* `Topology.ZigzagIso.proTypeIso` and `Topology.ZigzagIso.proTopIso`: canonical categorical
  isomorphisms in `TauCeti.Pro (Type u)` and `TauCeti.Pro TopCat.{u}` induced by a (continuous)
  zigzag pro-isomorphism.
* `Topology.IsProIso` and `Topology.IsTopProIso`: set-theoretic and topological pro-isomorphism
  relations on countable inverse sequences, their equivalence properties, truncation and
  telescoping invariance, and induced categorical pro-isomorphisms.
-/

@[expose] public section

open CategoryTheory Opposite

namespace Topology

section Basic

universe u v w

/-- A Morita zigzag pro-isomorphism $Z = (m, n, d, u)$ between inverse sequences `C` and `D`,
consisting of strictly increasing index maps $m, n \colon \mathbb{N} \to \mathbb{N}$, downwards
maps $d_k \colon C_{m(k)} \to D_{n(k)}$, and upwards maps $u_k \colon D_{n(k+1)} \to C_{m(k)}$
making every upper triangle $u_k \circ d_{k+1} = f_{m(k), m(k+1)}$ and lower triangle
$d_k \circ u_k = g_{n(k), n(k+1)}$ commute. -/
@[ext]
structure ZigzagIso (C : InverseSeq.{u}) (D : InverseSeq.{v}) where
  /-- Source index sequence $m \colon \mathbb{N} \to \mathbb{N}$. -/
  m : ℕ → ℕ
  /-- Target index sequence $n \colon \mathbb{N} \to \mathbb{N}$. -/
  n : ℕ → ℕ
  /-- Downwards level maps $d_k \colon C_{m(k)} \to D_{n(k)}$. -/
  d : ∀ k : ℕ, C.obj (m k) → D.obj (n k)
  /-- Upwards level maps $u_k \colon D_{n(k+1)} \to C_{m(k)}$. -/
  u : ∀ k : ℕ, D.obj (n (k + 1)) → C.obj (m k)
  /-- Strict monotonicity of the source index sequence `m`. -/
  strictMono_m : StrictMono m
  /-- Strict monotonicity of the target index sequence `n`. -/
  strictMono_n : StrictMono n
  /-- Upper triangle commutativity $u_k(d_{k+1}(x)) = f_{m(k), m(k+1)}(x)$. -/
  u_comp_d : ∀ (k : ℕ) (x : C.obj (m (k + 1))),
    u k (d (k + 1) x) =
      C.bondingMap (m k) (m (k + 1)) (le_of_lt (strictMono_m (Nat.lt_succ_self k))) x
  /-- Lower triangle commutativity $d_k(u_k(y)) = g_{n(k), n(k+1)}(y)$. -/
  d_comp_u : ∀ (k : ℕ) (y : D.obj (n (k + 1))),
    d k (u k y) =
      D.bondingMap (n k) (n (k + 1)) (le_of_lt (strictMono_n (Nat.lt_succ_self k))) y

namespace ZigzagIso

section Operations

variable {C : InverseSeq.{u}} {D : InverseSeq.{v}} {E : InverseSeq.{w}}

/-- The underlying ladder morphism $L_Z = (m, n, d) \colon C \to D$ of a zigzag pro-isomorphism
`Z`, obtained by forgetting the upwards maps. -/
def toLadderHom (Z : ZigzagIso C D) : LadderHom C D where
  m := Z.m
  n := Z.n
  d := Z.d
  strictMono_m := Z.strictMono_m
  strictMono_n := Z.strictMono_n
  comm k x := by rw [← Z.u_comp_d k x, Z.d_comp_u k (Z.d (k + 1) x)]

/-- Definitional unfolding of `Topology.ZigzagIso.toLadderHom`. -/
lemma toLadderHom_def (Z : ZigzagIso C D) :
    Z.toLadderHom =
      { m := Z.m
        n := Z.n
        d := Z.d
        strictMono_m := Z.strictMono_m
        strictMono_n := Z.strictMono_n
        comm := fun k x ↦ by rw [← Z.u_comp_d k x, Z.d_comp_u k (Z.d (k + 1) x)] } := rfl

@[simp, grind =]
lemma toLadderHom_m (Z : ZigzagIso C D) (k : ℕ) : Z.toLadderHom.m k = Z.m k := rfl

@[simp, grind =]
lemma toLadderHom_n (Z : ZigzagIso C D) (k : ℕ) : Z.toLadderHom.n k = Z.n k := rfl

@[simp, grind =]
lemma toLadderHom_d (Z : ZigzagIso C D) (k : ℕ) (x : C.obj (Z.m k)) :
    Z.toLadderHom.d k x = Z.d k x := rfl

/-- Multi-step downwards square commutativity
$d_j \circ f_{m(j), m(k)} = g_{n(j), n(k)} \circ d_k$ for $j \le k$ in a zigzag pro-isomorphism. -/
lemma d_comp_bondingMap (Z : ZigzagIso C D) {j k : ℕ} (hjk : j ≤ k) (x : C.obj (Z.m k)) :
    Z.d j (C.bondingMap (Z.m j) (Z.m k) (Z.strictMono_m.monotone hjk) x) =
      D.bondingMap (Z.n j) (Z.n k) (Z.strictMono_n.monotone hjk) (Z.d k x) :=
  Z.toLadderHom.d_comp_bondingMap hjk x

/-- The reflexive zigzag pro-isomorphism $(k, k, \mathrm{id}_{C_k}, f_k)$ on an inverse sequence
`C`. -/
def refl (C : InverseSeq.{u}) : ZigzagIso C C where
  m k := k
  n k := k
  d _ := id
  u k := C.bond k
  strictMono_m := strictMono_id
  strictMono_n := strictMono_id
  u_comp_d k x := (C.bondingMap_succ k x).symm
  d_comp_u k y := (C.bondingMap_succ k y).symm

/-- Definitional unfolding of `Topology.ZigzagIso.refl`. -/
lemma refl_def (C : InverseSeq.{u}) :
    ZigzagIso.refl C =
      { m := fun k ↦ k
        n := fun k ↦ k
        d := fun _ ↦ id
        u := fun k ↦ C.bond k
        strictMono_m := strictMono_id
        strictMono_n := strictMono_id
        u_comp_d := fun k x ↦ (C.bondingMap_succ k x).symm
        d_comp_u := fun k y ↦ (C.bondingMap_succ k y).symm } := rfl

@[simp, grind =]
lemma refl_m (C : InverseSeq.{u}) (k : ℕ) : (ZigzagIso.refl C).m k = k := rfl

@[simp, grind =]
lemma refl_n (C : InverseSeq.{u}) (k : ℕ) : (ZigzagIso.refl C).n k = k := rfl

@[simp, grind =]
lemma refl_d (C : InverseSeq.{u}) (k : ℕ) (x : C.obj k) : (ZigzagIso.refl C).d k x = x := rfl

@[simp, grind =]
lemma refl_u (C : InverseSeq.{u}) (k : ℕ) (x : C.obj (k + 1)) :
    (ZigzagIso.refl C).u k x = C.bond k x := rfl

/-- The shifted dual zigzag pro-isomorphism
$Z^{\mathrm{sym}} = (k \mapsto n(k+1), m, u, k \mapsto d_{k+1})$ from `D` to `C`. -/
def symm (Z : ZigzagIso C D) : ZigzagIso D C where
  m k := Z.n (k + 1)
  n k := Z.m k
  d k := Z.u k
  u k := Z.d (k + 1)
  strictMono_m _ _ hij := Z.strictMono_n (Nat.add_lt_add_right hij 1)
  strictMono_n := Z.strictMono_m
  u_comp_d k y := Z.d_comp_u (k + 1) y
  d_comp_u k x := Z.u_comp_d k x

/-- Definitional unfolding of `Topology.ZigzagIso.symm`. -/
lemma symm_def (Z : ZigzagIso C D) :
    Z.symm =
      { m := fun k ↦ Z.n (k + 1)
        n := fun k ↦ Z.m k
        d := fun k ↦ Z.u k
        u := fun k ↦ Z.d (k + 1)
        strictMono_m := fun _ _ hij ↦ Z.strictMono_n (Nat.add_lt_add_right hij 1)
        strictMono_n := Z.strictMono_m
        u_comp_d := fun k y ↦ Z.d_comp_u (k + 1) y
        d_comp_u := fun k x ↦ Z.u_comp_d k x } := rfl

@[simp, grind =]
lemma symm_m (Z : ZigzagIso C D) (k : ℕ) : Z.symm.m k = Z.n (k + 1) := rfl

@[simp, grind =]
lemma symm_n (Z : ZigzagIso C D) (k : ℕ) : Z.symm.n k = Z.m k := rfl

@[simp, grind =]
lemma symm_d (Z : ZigzagIso C D) (k : ℕ) (y : D.obj (Z.n (k + 1))) :
    Z.symm.d k y = Z.u k y := rfl

@[simp, grind =]
lemma symm_u (Z : ZigzagIso C D) (k : ℕ) (x : C.obj (Z.m (k + 1))) :
    Z.symm.u k x = Z.d (k + 1) x := rfl

/-- Multi-step upwards square commutativity
$u_j \circ g_{n(j+1), n(k+1)} = f_{m(j), m(k)} \circ u_k$ for $j \le k$ in a zigzag
pro-isomorphism. -/
lemma u_comp_bondingMap (Z : ZigzagIso C D) {j k : ℕ} (hjk : j ≤ k)
    (y : D.obj (Z.n (k + 1))) :
    Z.u j (D.bondingMap (Z.n (j + 1)) (Z.n (k + 1))
        (Z.strictMono_n.monotone (Nat.succ_le_succ hjk)) y) =
      C.bondingMap (Z.m j) (Z.m k) (Z.strictMono_m.monotone hjk) (Z.u k y) :=
  Z.symm.d_comp_bondingMap hjk y

/-- Interleaved target step sequence $j_k$ for composing zigzag pro-isomorphisms, defined by
$j_0 = 0$ and $j_{k+1} = n_1(m_2(j_k) + 1) + 1$. -/
def transTargetStep (m₂ n₁ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n₁ (m₂ (transTargetStep m₂ n₁ k) + 1) + 1

@[simp, grind =]
lemma transTargetStep_zero (m₂ n₁ : ℕ → ℕ) : transTargetStep m₂ n₁ 0 = 0 := rfl

@[simp, grind =]
lemma transTargetStep_succ (m₂ n₁ : ℕ → ℕ) (k : ℕ) :
    transTargetStep m₂ n₁ (k + 1) = n₁ (m₂ (transTargetStep m₂ n₁ k) + 1) + 1 := rfl

/-- When $m_2$ and $n_1$ are strictly increasing, `Topology.ZigzagIso.transTargetStep` is strictly
increasing. -/
lemma strictMono_transTargetStep {m₂ n₁ : ℕ → ℕ} (hm₂ : StrictMono m₂) (hn₁ : StrictMono n₁) :
    StrictMono (transTargetStep m₂ n₁) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h₁ : transTargetStep m₂ n₁ k ≤ m₂ (transTargetStep m₂ n₁ k) :=
    hm₂.id_le (transTargetStep m₂ n₁ k)
  have h₂ : m₂ (transTargetStep m₂ n₁ k) + 1 ≤ n₁ (m₂ (transTargetStep m₂ n₁ k) + 1) :=
    hn₁.id_le (m₂ (transTargetStep m₂ n₁ k) + 1)
  rw [transTargetStep_succ]
  omega

/-- Interleaved composition `Z₁.trans Z₂` of zigzag pro-isomorphisms `Z₁ : ZigzagIso C D` and
`Z₂ : ZigzagIso D E` along `Topology.ZigzagIso.transTargetStep`. -/
def trans (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E) : ZigzagIso C E where
  m k := Z₁.m (Z₂.m (transTargetStep Z₂.m Z₁.n k))
  n k := Z₂.n (transTargetStep Z₂.m Z₁.n k)
  d k x :=
    Z₂.d (transTargetStep Z₂.m Z₁.n k)
      (D.bondingMap
        (Z₂.m (transTargetStep Z₂.m Z₁.n k))
        (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k)))
        (Z₁.strictMono_n.id_le _)
        (Z₁.d (Z₂.m (transTargetStep Z₂.m Z₁.n k)) x))
  u k z :=
    Z₁.u (Z₂.m (transTargetStep Z₂.m Z₁.n k))
      (D.bondingMap
        (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1))
        (Z₂.m (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)))
        (Z₂.strictMono_m.id_le _)
        (Z₂.u (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)) z))
  strictMono_m := Z₁.strictMono_m.comp (Z₂.strictMono_m.comp
    (strictMono_transTargetStep Z₂.strictMono_m Z₁.strictMono_n))
  strictMono_n := Z₂.strictMono_n.comp
    (strictMono_transTargetStep Z₂.strictMono_m Z₁.strictMono_n)
  u_comp_d k x := by
    have hik_rk : Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1 ≤
        Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) := Z₁.strictMono_n.id_le _
    have hr_mr : Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) ≤
        Z₂.m (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)) := Z₂.strictMono_m.id_le _
    have hmr_mr1 : Z₂.m (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)) ≤
        Z₂.m (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) + 1) :=
      le_of_lt (Z₂.strictMono_m (Nat.lt_succ_self _))
    have hik_step : Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1 ≤
        Z₂.m (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) + 1) :=
      le_trans hik_rk (Nat.le_of_succ_le (Z₂.strictMono_m.id_le _))
    have hm1_step : Z₁.m (Z₂.m (transTargetStep Z₂.m Z₁.n k)) ≤
        Z₁.m (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) :=
      le_of_lt (Z₁.strictMono_m (Nat.lt_succ_self _))
    simp only [transTargetStep_succ] at x ⊢
    rw [Z₂.u_comp_d, D.bondingMap_comp hr_mr hmr_mr1,
      D.bondingMap_comp (le_trans hr_mr hmr_mr1) (Z₁.strictMono_n.id_le _),
      ← Z₁.d_comp_bondingMap hik_step x, Z₁.u_comp_d,
      C.bondingMap_comp hm1_step (Z₁.strictMono_m.monotone hik_step)]
  d_comp_u k z := by
    have hi_ni : Z₂.m (transTargetStep Z₂.m Z₁.n k) ≤
        Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k)) := Z₁.strictMono_n.id_le _
    have hni_r : Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k)) ≤
        Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) :=
      le_of_lt (Z₁.strictMono_n (Nat.lt_succ_self _))
    have hr_mr : Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) ≤
        Z₂.m (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)) := Z₂.strictMono_m.id_le _
    have hj_r : transTargetStep Z₂.m Z₁.n k ≤
        Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) :=
      le_trans (Z₂.strictMono_m.id_le _) (le_trans (Nat.le_succ _) (Z₁.strictMono_n.id_le _))
    have hn2_step : Z₂.n (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)) ≤
        Z₂.n (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1) + 1) :=
      le_of_lt (Z₂.strictMono_n (Nat.lt_succ_self _))
    simp only [transTargetStep_succ] at z ⊢
    rw [Z₁.d_comp_u, D.bondingMap_comp hi_ni hni_r,
      D.bondingMap_comp (le_trans hi_ni hni_r) hr_mr,
      Z₂.d_comp_bondingMap hj_r (Z₂.u _ z), Z₂.d_comp_u,
      E.bondingMap_comp (Z₂.strictMono_n.monotone hj_r) hn2_step]

@[simp, grind =]
lemma trans_m (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E) (k : ℕ) :
    (Z₁.trans Z₂).m k = Z₁.m (Z₂.m (transTargetStep Z₂.m Z₁.n k)) := rfl

@[simp, grind =]
lemma trans_n (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E) (k : ℕ) :
    (Z₁.trans Z₂).n k = Z₂.n (transTargetStep Z₂.m Z₁.n k) := rfl

@[simp, grind =]
lemma trans_d (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E) (k : ℕ)
    (x : C.obj (Z₁.m (Z₂.m (transTargetStep Z₂.m Z₁.n k)))) :
    (Z₁.trans Z₂).d k x =
      Z₂.d (transTargetStep Z₂.m Z₁.n k)
        (D.bondingMap
          (Z₂.m (transTargetStep Z₂.m Z₁.n k))
          (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k)))
          (Z₁.strictMono_n.id_le _)
          (Z₁.d (Z₂.m (transTargetStep Z₂.m Z₁.n k)) x)) := rfl

@[simp, grind =]
lemma trans_u (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E) (k : ℕ)
    (z : E.obj (Z₂.n (transTargetStep Z₂.m Z₁.n (k + 1)))) :
    (Z₁.trans Z₂).u k z =
      Z₁.u (Z₂.m (transTargetStep Z₂.m Z₁.n k))
        (D.bondingMap
          (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1))
          (Z₂.m (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)))
          (Z₂.strictMono_m.id_le _)
          (Z₂.u (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)) z)) := rfl

/-- Definitional characterization of `Topology.ZigzagIso.trans` by its index sequences and
downwards and upwards level maps. -/
lemma trans_def (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E) :
    (Z₁.trans Z₂).m = (fun k ↦ Z₁.m (Z₂.m (transTargetStep Z₂.m Z₁.n k))) ∧
      (Z₁.trans Z₂).n = (fun k ↦ Z₂.n (transTargetStep Z₂.m Z₁.n k)) ∧
      (∀ (k : ℕ) (x : C.obj (Z₁.m (Z₂.m (transTargetStep Z₂.m Z₁.n k)))),
        (Z₁.trans Z₂).d k x =
          Z₂.d (transTargetStep Z₂.m Z₁.n k)
            (D.bondingMap (Z₂.m (transTargetStep Z₂.m Z₁.n k))
              (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k)))
              (Z₁.strictMono_n.id_le _) (Z₁.d (Z₂.m (transTargetStep Z₂.m Z₁.n k)) x))) ∧
      (∀ (k : ℕ) (z : E.obj (Z₂.n (transTargetStep Z₂.m Z₁.n (k + 1)))),
        (Z₁.trans Z₂).u k z =
          Z₁.u (Z₂.m (transTargetStep Z₂.m Z₁.n k))
            (D.bondingMap (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1))
              (Z₂.m (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)))
              (Z₂.strictMono_m.id_le _)
              (Z₂.u (Z₁.n (Z₂.m (transTargetStep Z₂.m Z₁.n k) + 1)) z))) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Canonical zigzag pro-isomorphism between an inverse sequence `C` and its $p$-truncation
`C.truncate p`. -/
def truncate (C : InverseSeq.{u}) (p : ℕ) : ZigzagIso C (C.truncate p) where
  m k := p + k
  n k := k
  d _ := id
  u k := C.bond (p + k)
  strictMono_m _ _ hij := Nat.add_lt_add_left hij p
  strictMono_n := strictMono_id
  u_comp_d k x := (C.bondingMap_succ (p + k) x).symm
  d_comp_u k y := ((C.truncate p).bondingMap_succ k y).symm

/-- Definitional unfolding of `Topology.ZigzagIso.truncate`. -/
lemma truncate_def (C : InverseSeq.{u}) (p : ℕ) :
    ZigzagIso.truncate C p =
      { m := fun k ↦ p + k
        n := fun k ↦ k
        d := fun _ ↦ id
        u := fun k ↦ C.bond (p + k)
        strictMono_m := fun _ _ hij ↦ Nat.add_lt_add_left hij p
        strictMono_n := strictMono_id
        u_comp_d := fun k x ↦ (C.bondingMap_succ (p + k) x).symm
        d_comp_u := fun k y ↦ ((C.truncate p).bondingMap_succ k y).symm } := rfl

@[simp, grind =]
lemma truncate_m (C : InverseSeq.{u}) (p k : ℕ) : (ZigzagIso.truncate C p).m k = p + k := rfl

@[simp, grind =]
lemma truncate_n (C : InverseSeq.{u}) (p k : ℕ) : (ZigzagIso.truncate C p).n k = k := rfl

@[simp, grind =]
lemma truncate_d (C : InverseSeq.{u}) (p k : ℕ) (x : C.obj (p + k)) :
    (ZigzagIso.truncate C p).d k x = x := rfl

@[simp, grind =]
lemma truncate_u (C : InverseSeq.{u}) (p k : ℕ) (y : C.obj (p + (k + 1))) :
    (ZigzagIso.truncate C p).u k y = C.bond (p + k) y := rfl

/-- Canonical zigzag pro-isomorphism between an inverse sequence `C` and its telescoping
`C.telescope m hm` along a strictly increasing map `m`. -/
def telescope (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) :
    ZigzagIso C (C.telescope m hm) where
  m := m
  n k := k
  d _ := id
  u k := C.bondingMap (m k) (m (k + 1)) (le_of_lt (hm (Nat.lt_succ_self k)))
  strictMono_m := hm
  strictMono_n := strictMono_id
  u_comp_d _ _ := rfl
  d_comp_u k y := ((C.telescope m hm).bondingMap_succ k y).symm

/-- Definitional unfolding of `Topology.ZigzagIso.telescope`. -/
lemma telescope_def (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) :
    ZigzagIso.telescope C m hm =
      { m := m
        n := fun k ↦ k
        d := fun _ ↦ id
        u := fun k ↦ C.bondingMap (m k) (m (k + 1)) (le_of_lt (hm (Nat.lt_succ_self k)))
        strictMono_m := hm
        strictMono_n := strictMono_id
        u_comp_d := fun _ _ ↦ rfl
        d_comp_u := fun k y ↦ ((C.telescope m hm).bondingMap_succ k y).symm } := rfl

@[simp, grind =]
lemma telescope_m (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) (k : ℕ) :
    (ZigzagIso.telescope C m hm).m k = m k := rfl

@[simp, grind =]
lemma telescope_n (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) (k : ℕ) :
    (ZigzagIso.telescope C m hm).n k = k := rfl

@[simp, grind =]
lemma telescope_d (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) (k : ℕ)
    (x : C.obj (m k)) :
    (ZigzagIso.telescope C m hm).d k x = x := rfl

@[simp, grind =]
lemma telescope_u (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) (k : ℕ)
    (y : C.obj (m (k + 1))) :
    (ZigzagIso.telescope C m hm).u k y =
      C.bondingMap (m k) (m (k + 1)) (le_of_lt (hm (Nat.lt_succ_self k))) y := rfl

end Operations

section Continuous

variable {C : InverseSeq.{u}} {D : InverseSeq.{v}} {E : InverseSeq.{w}}
  [∀ n, TopologicalSpace (C.obj n)]
  [∀ n, TopologicalSpace (D.obj n)]
  [∀ n, TopologicalSpace (E.obj n)]

/-- A zigzag pro-isomorphism `Z : ZigzagIso C D` between topological inverse sequences is
continuous if all single-step bonding maps of `C` and `D` and all downwards and upwards level maps
of `Z` are continuous. -/
def IsContinuous (Z : ZigzagIso C D) : Prop :=
  (∀ n, Continuous (C.bond n)) ∧ (∀ n, Continuous (D.bond n)) ∧
    (∀ k, Continuous (Z.d k)) ∧ (∀ k, Continuous (Z.u k))

@[simp, grind =]
lemma isContinuous_iff (Z : ZigzagIso C D) :
    Z.IsContinuous ↔
      (∀ n, Continuous (C.bond n)) ∧ (∀ n, Continuous (D.bond n)) ∧
        (∀ k, Continuous (Z.d k)) ∧ (∀ k, Continuous (Z.u k)) := Iff.rfl

/-- Downwards maps of `Z.symm` inherit continuity from the upwards maps of `Z`. -/
lemma continuous_symm_d (Z : ZigzagIso C D) (hu : ∀ k, Continuous (Z.u k)) (k : ℕ) :
    Continuous (Z.symm.d k) :=
  hu k

/-- Upwards maps of `Z.symm` inherit continuity from the downwards maps of `Z`. -/
lemma continuous_symm_u (Z : ZigzagIso C D) (hd : ∀ k, Continuous (Z.d k)) (k : ℕ) :
    Continuous (Z.symm.u k) :=
  hd (k + 1)

/-- Downwards maps of `Z₁.trans Z₂` are continuous when `D` has continuous bonding maps and `Z₁`,
`Z₂` have continuous downwards maps. -/
lemma continuous_trans_d (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E)
    (hD : ∀ n, Continuous (D.bond n)) (hd₁ : ∀ k, Continuous (Z₁.d k))
    (hd₂ : ∀ k, Continuous (Z₂.d k)) (k : ℕ) :
    Continuous ((Z₁.trans Z₂).d k) :=
  (hd₂ _).comp ((D.continuous_bondingMap hD (Z₁.strictMono_n.id_le _)).comp (hd₁ _))

/-- Upwards maps of `Z₁.trans Z₂` are continuous when `D` has continuous bonding maps and `Z₁`,
`Z₂` have continuous upwards maps. -/
lemma continuous_trans_u (Z₁ : ZigzagIso C D) (Z₂ : ZigzagIso D E)
    (hD : ∀ n, Continuous (D.bond n)) (hu₁ : ∀ k, Continuous (Z₁.u k))
    (hu₂ : ∀ k, Continuous (Z₂.u k)) (k : ℕ) :
    Continuous ((Z₁.trans Z₂).u k) :=
  (hu₁ _).comp ((D.continuous_bondingMap hD (Z₂.strictMono_m.id_le _)).comp (hu₂ _))

/-- The reflexive zigzag pro-isomorphism on a continuous inverse sequence `C` is continuous. -/
lemma isContinuous_refl (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) :
    (ZigzagIso.refl C).IsContinuous :=
  ⟨hC, hC, fun _ ↦ continuous_id, hC⟩

/-- The shifted dual `Z.symm` of a continuous zigzag pro-isomorphism `Z` is continuous. -/
lemma isContinuous_symm {Z : ZigzagIso C D} (hZ : Z.IsContinuous) :
    Z.symm.IsContinuous :=
  ⟨hZ.2.1, hZ.1, Z.continuous_symm_d hZ.2.2.2, Z.continuous_symm_u hZ.2.2.1⟩

/-- The interleaved composite `Z₁.trans Z₂` of continuous zigzag pro-isomorphisms is continuous. -/
lemma isContinuous_trans {Z₁ : ZigzagIso C D} {Z₂ : ZigzagIso D E}
    (hZ₁ : Z₁.IsContinuous) (hZ₂ : Z₂.IsContinuous) :
    (Z₁.trans Z₂).IsContinuous :=
  ⟨hZ₁.1, hZ₂.2.1, Z₁.continuous_trans_d Z₂ hZ₁.2.1 hZ₁.2.2.1 hZ₂.2.2.1,
    Z₁.continuous_trans_u Z₂ hZ₁.2.1 hZ₁.2.2.2 hZ₂.2.2.2⟩

/-- The canonical $p$-truncation zigzag on a continuous inverse sequence `C` is continuous. -/
lemma isContinuous_truncate (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (p : ℕ) :
    (ZigzagIso.truncate C p).IsContinuous :=
  ⟨hC, C.continuous_truncate_bond hC p, fun _ ↦ continuous_id, fun k ↦ hC (p + k)⟩

/-- The canonical telescoping zigzag on a continuous inverse sequence `C` is continuous. -/
lemma isContinuous_telescope (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (m : ℕ → ℕ) (hm : StrictMono m) :
    (ZigzagIso.telescope C m hm).IsContinuous :=
  ⟨hC, C.continuous_telescope_bond hC m hm, fun _ ↦ continuous_id,
    fun k ↦ C.continuous_bondingMap hC (le_of_lt (hm (Nat.lt_succ_self k)))⟩

end Continuous

end ZigzagIso

end Basic

namespace ZigzagIso

section ProIso

universe u

variable {C D : InverseSeq.{u}}

private lemma comp_symm_level (Z : ZigzagIso C D) (i : ℕ) (x : C.obj (Z.m (Z.n (i + 1)))) :
    C.bondingMap i (Z.m i) (Z.strictMono_m.id_le i)
        (Z.u i (D.bondingMap (Z.n (i + 1)) (Z.n (Z.n (i + 1)))
          (Z.strictMono_n.id_le (Z.n (i + 1))) (Z.d (Z.n (i + 1)) x))) =
      C.bondingMap i (Z.m (Z.n (i + 1)))
        (le_trans (Z.strictMono_m.id_le i)
          (le_trans (le_of_lt (Z.strictMono_m (Nat.lt_succ_self i)))
            (Z.strictMono_m.monotone (Z.strictMono_n.id_le (i + 1))))) x := by
  have hi_mi : i ≤ Z.m i := Z.strictMono_m.id_le i
  have hmi_mi1 : Z.m i ≤ Z.m (i + 1) := le_of_lt (Z.strictMono_m (Nat.lt_succ_self i))
  have hi1_a : i + 1 ≤ Z.n (i + 1) := Z.strictMono_n.id_le (i + 1)
  rw [← Z.d_comp_bondingMap hi1_a x, Z.u_comp_d i,
    C.bondingMap_comp hi_mi hmi_mi1, C.bondingMap_comp]

private lemma symm_comp_level (Z : ZigzagIso C D) (j : ℕ) (y : D.obj (Z.n (Z.m j + 1))) :
    D.bondingMap j (Z.n j) (Z.strictMono_n.id_le j)
        (Z.d j (C.bondingMap (Z.m j) (Z.m (Z.m j))
          (Z.strictMono_m.id_le (Z.m j)) (Z.u (Z.m j) y))) =
      D.bondingMap j (Z.n (Z.m j + 1))
        (le_trans (Z.strictMono_n.id_le j)
          (le_trans (Z.strictMono_n.monotone (Z.strictMono_m.id_le j))
            (le_of_lt (Z.strictMono_n (Nat.lt_succ_self (Z.m j)))))) y := by
  have hj_nj : j ≤ Z.n j := Z.strictMono_n.id_le j
  have hj_b : j ≤ Z.m j := Z.strictMono_m.id_le j
  have hnj_nb : Z.n j ≤ Z.n (Z.m j) := Z.strictMono_n.monotone hj_b
  rw [Z.d_comp_bondingMap hj_b (Z.u (Z.m j) y), Z.d_comp_u (Z.m j) y,
    D.bondingMap_comp hj_nj hnj_nb, D.bondingMap_comp]

/-- Left-right inverse law `[L_Z] ≫ [L_{Z.symm}] = 𝟙 C.toProType` in `TauCeti.Pro (Type u)`. -/
lemma toProTypeHom_comp_symm (Z : ZigzagIso C D) :
    Z.toLadderHom.toProTypeHom ≫ Z.symm.toLadderHom.toProTypeHom = 𝟙 C.toProType := by
  refine TauCeti.Pro.hom_ext fun j ↦ ?_
  obtain ⟨⟨i⟩⟩ := j
  change (Z.toLadderHom.toProTypeHom ≫ Z.symm.toLadderHom.toProTypeHom) ≫
      TauCeti.Pro.π C.smallTypeDiagram (AsSmall.up.obj (Opposite.op i)) =
    𝟙 C.toProType ≫ TauCeti.Pro.π C.smallTypeDiagram (AsSmall.up.obj (Opposite.op i))
  have hi_ma : i ≤ Z.m (Z.n (i + 1)) :=
    le_trans (Z.strictMono_m.id_le i)
      (le_trans (le_of_lt (Z.strictMono_m (Nat.lt_succ_self i)))
        (Z.strictMono_m.monotone (Z.strictMono_n.id_le (i + 1))))
  let j₀ : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op i)
  let u_a : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (Z.m (Z.n (i + 1))))
  let v_a : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (Z.n (i + 1)))
  let φ : u_a ⟶ j₀ := AsSmall.up.map (homOfLE hi_ma).op
  let f₁ : C.smallTypeDiagram.obj u_a ⟶ D.smallTypeDiagram.obj v_a :=
    TypeCat.ofHom fun x ↦
      D.bondingMap (Z.n (i + 1)) (Z.n (Z.n (i + 1)))
        (Z.toLadderHom.id_le_n (Z.n (i + 1))) (Z.d (Z.n (i + 1)) x)
  let f₂ : D.smallTypeDiagram.obj v_a ⟶ C.smallTypeDiagram.obj j₀ :=
    TypeCat.ofHom fun y ↦ C.bondingMap i (Z.m i) (Z.strictMono_m.id_le i) (Z.u i y)
  have hf : f₁ ≫ f₂ = C.smallTypeDiagram.map φ := by
    ext x
    exact Z.comp_symm_level i x
  rw [Category.assoc, Z.symm.toLadderHom.toProTypeHom_π i]
  change Z.toLadderHom.toProTypeHom ≫
      (TauCeti.Pro.π D.smallTypeDiagram v_a ≫ TauCeti.Pro.const.map f₂) = _
  rw [Z.toLadderHom.toProTypeHom_π_assoc (Z.n (i + 1))]
  change (TauCeti.Pro.π C.smallTypeDiagram u_a ≫ TauCeti.Pro.const.map f₁) ≫
      TauCeti.Pro.const.map f₂ = _
  rw [Category.assoc, ← TauCeti.Pro.const.map_comp, hf,
    TauCeti.Pro.π_naturality, Category.id_comp]

/-- Right-left inverse law `[L_{Z.symm}] ≫ [L_Z] = 𝟙 D.toProType` in `TauCeti.Pro (Type u)`. -/
lemma symm_comp_toProTypeHom (Z : ZigzagIso C D) :
    Z.symm.toLadderHom.toProTypeHom ≫ Z.toLadderHom.toProTypeHom = 𝟙 D.toProType := by
  refine TauCeti.Pro.hom_ext fun k ↦ ?_
  obtain ⟨⟨j⟩⟩ := k
  change (Z.symm.toLadderHom.toProTypeHom ≫ Z.toLadderHom.toProTypeHom) ≫
      TauCeti.Pro.π D.smallTypeDiagram (AsSmall.up.obj (Opposite.op j)) =
    𝟙 D.toProType ≫ TauCeti.Pro.π D.smallTypeDiagram (AsSmall.up.obj (Opposite.op j))
  have hj_nb1 : j ≤ Z.n (Z.m j + 1) :=
    le_trans (Z.strictMono_n.id_le j)
      (le_trans (Z.strictMono_n.monotone (Z.strictMono_m.id_le j))
        (le_of_lt (Z.strictMono_n (Nat.lt_succ_self (Z.m j)))))
  let k₀ : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op j)
  let v_b : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (Z.n (Z.m j + 1)))
  let u_b : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (Z.m j))
  let ψ : v_b ⟶ k₀ := AsSmall.up.map (homOfLE hj_nb1).op
  let g₁ : D.smallTypeDiagram.obj v_b ⟶ C.smallTypeDiagram.obj u_b :=
    TypeCat.ofHom fun y ↦
      C.bondingMap (Z.m j) (Z.m (Z.m j)) (Z.symm.toLadderHom.id_le_n (Z.m j)) (Z.u (Z.m j) y)
  let g₂ : C.smallTypeDiagram.obj u_b ⟶ D.smallTypeDiagram.obj k₀ :=
    TypeCat.ofHom fun x ↦ D.bondingMap j (Z.n j) (Z.strictMono_n.id_le j) (Z.d j x)
  have hg : g₁ ≫ g₂ = D.smallTypeDiagram.map ψ := by
    ext y
    exact Z.symm_comp_level j y
  rw [Category.assoc, Z.toLadderHom.toProTypeHom_π j]
  change Z.symm.toLadderHom.toProTypeHom ≫
      (TauCeti.Pro.π C.smallTypeDiagram u_b ≫ TauCeti.Pro.const.map g₂) = _
  rw [Z.symm.toLadderHom.toProTypeHom_π_assoc (Z.m j)]
  change (TauCeti.Pro.π D.smallTypeDiagram v_b ≫ TauCeti.Pro.const.map g₁) ≫
      TauCeti.Pro.const.map g₂ = _
  rw [Category.assoc, ← TauCeti.Pro.const.map_comp, hg,
    TauCeti.Pro.π_naturality, Category.id_comp]

/-- Canonical categorical isomorphism `C.toProType ≅ D.toProType` in `TauCeti.Pro (Type u)`
induced by a Morita zigzag pro-isomorphism `Z : ZigzagIso C D`. -/
noncomputable def proTypeIso (Z : ZigzagIso C D) : C.toProType ≅ D.toProType where
  hom := Z.toLadderHom.toProTypeHom
  inv := Z.symm.toLadderHom.toProTypeHom
  hom_inv_id := Z.toProTypeHom_comp_symm
  inv_hom_id := Z.symm_comp_toProTypeHom

@[simp, grind =]
lemma proTypeIso_hom (Z : ZigzagIso C D) :
    Z.proTypeIso.hom = Z.toLadderHom.toProTypeHom := rfl

@[simp, grind =]
lemma proTypeIso_inv (Z : ZigzagIso C D) :
    Z.proTypeIso.inv = Z.symm.toLadderHom.toProTypeHom := rfl

/-- Definitional unfolding of `Topology.ZigzagIso.proTypeIso`. -/
lemma proTypeIso_def (Z : ZigzagIso C D) :
    Z.proTypeIso =
      { hom := Z.toLadderHom.toProTypeHom
        inv := Z.symm.toLadderHom.toProTypeHom
        hom_inv_id := Z.toProTypeHom_comp_symm
        inv_hom_id := Z.symm_comp_toProTypeHom } := rfl

/-- Left-right inverse law `[L_Z]ₜₒₚ ≫ [L_{Z.symm}]ₜₒₚ = 𝟙 (C.toProTop hC)` in
`TauCeti.Pro TopCat.{u}`. -/
lemma toProTopHom_comp_symm [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (Z.d k)) (hu : ∀ k, Continuous (Z.u k)) :
    Z.toLadderHom.toProTopHom hC hD hd ≫ Z.symm.toLadderHom.toProTopHom hD hC hu =
      𝟙 (C.toProTop hC) := by
  refine TauCeti.Pro.hom_ext fun j ↦ ?_
  obtain ⟨⟨i⟩⟩ := j
  change (Z.toLadderHom.toProTopHom hC hD hd ≫ Z.symm.toLadderHom.toProTopHom hD hC hu) ≫
      TauCeti.Pro.π (C.smallTopDiagram hC) (AsSmall.up.obj (Opposite.op i)) =
    𝟙 (C.toProTop hC) ≫ TauCeti.Pro.π (C.smallTopDiagram hC) (AsSmall.up.obj (Opposite.op i))
  have hi_ma : i ≤ Z.m (Z.n (i + 1)) :=
    le_trans (Z.strictMono_m.id_le i)
      (le_trans (le_of_lt (Z.strictMono_m (Nat.lt_succ_self i)))
        (Z.strictMono_m.monotone (Z.strictMono_n.id_le (i + 1))))
  let j₀ : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op i)
  let u_a : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (Z.m (Z.n (i + 1))))
  let v_a : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (Z.n (i + 1)))
  let φ : u_a ⟶ j₀ := AsSmall.up.map (homOfLE hi_ma).op
  let f₁ : (C.smallTopDiagram hC).obj u_a ⟶ (D.smallTopDiagram hD).obj v_a :=
    TopCat.ofHom
      ⟨fun x ↦ D.bondingMap (Z.n (i + 1)) (Z.n (Z.n (i + 1)))
          (Z.toLadderHom.id_le_n (Z.n (i + 1))) (Z.d (Z.n (i + 1)) x),
        (D.continuous_bondingMap hD (Z.toLadderHom.id_le_n (Z.n (i + 1)))).comp
          (hd (Z.n (i + 1)))⟩
  let f₂ : (D.smallTopDiagram hD).obj v_a ⟶ (C.smallTopDiagram hC).obj j₀ :=
    TopCat.ofHom
      ⟨fun y ↦ C.bondingMap i (Z.m i) (Z.strictMono_m.id_le i) (Z.u i y),
        (C.continuous_bondingMap hC (Z.strictMono_m.id_le i)).comp (hu i)⟩
  have hf : f₁ ≫ f₂ = (C.smallTopDiagram hC).map φ := by
    ext x
    exact Z.comp_symm_level i x
  rw [Category.assoc, Z.symm.toLadderHom.toProTopHom_π hD hC hu i]
  change Z.toLadderHom.toProTopHom hC hD hd ≫
      (TauCeti.Pro.π (D.smallTopDiagram hD) v_a ≫ TauCeti.Pro.const.map f₂) = _
  rw [Z.toLadderHom.toProTopHom_π_assoc hC hD hd (Z.n (i + 1))]
  change (TauCeti.Pro.π (C.smallTopDiagram hC) u_a ≫ TauCeti.Pro.const.map f₁) ≫
      TauCeti.Pro.const.map f₂ = _
  rw [Category.assoc, ← TauCeti.Pro.const.map_comp, hf,
    TauCeti.Pro.π_naturality, Category.id_comp]

/-- Right-left inverse law `[L_{Z.symm}]ₜₒₚ ≫ [L_Z]ₜₒₚ = 𝟙 (D.toProTop hD)` in
`TauCeti.Pro TopCat.{u}`. -/
lemma symm_comp_toProTopHom [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (Z.d k)) (hu : ∀ k, Continuous (Z.u k)) :
    Z.symm.toLadderHom.toProTopHom hD hC hu ≫ Z.toLadderHom.toProTopHom hC hD hd =
      𝟙 (D.toProTop hD) := by
  refine TauCeti.Pro.hom_ext fun k ↦ ?_
  obtain ⟨⟨j⟩⟩ := k
  change (Z.symm.toLadderHom.toProTopHom hD hC hu ≫ Z.toLadderHom.toProTopHom hC hD hd) ≫
      TauCeti.Pro.π (D.smallTopDiagram hD) (AsSmall.up.obj (Opposite.op j)) =
    𝟙 (D.toProTop hD) ≫ TauCeti.Pro.π (D.smallTopDiagram hD) (AsSmall.up.obj (Opposite.op j))
  have hj_nb1 : j ≤ Z.n (Z.m j + 1) :=
    le_trans (Z.strictMono_n.id_le j)
      (le_trans (Z.strictMono_n.monotone (Z.strictMono_m.id_le j))
        (le_of_lt (Z.strictMono_n (Nat.lt_succ_self (Z.m j)))))
  let k₀ : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op j)
  let v_b : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (Z.n (Z.m j + 1)))
  let u_b : AsSmall.{u} ℕᵒᵖ := AsSmall.up.obj (Opposite.op (Z.m j))
  let ψ : v_b ⟶ k₀ := AsSmall.up.map (homOfLE hj_nb1).op
  let g₁ : (D.smallTopDiagram hD).obj v_b ⟶ (C.smallTopDiagram hC).obj u_b :=
    TopCat.ofHom
      ⟨fun y ↦ C.bondingMap (Z.m j) (Z.m (Z.m j))
          (Z.symm.toLadderHom.id_le_n (Z.m j)) (Z.u (Z.m j) y),
        (C.continuous_bondingMap hC (Z.symm.toLadderHom.id_le_n (Z.m j))).comp (hu (Z.m j))⟩
  let g₂ : (C.smallTopDiagram hC).obj u_b ⟶ (D.smallTopDiagram hD).obj k₀ :=
    TopCat.ofHom
      ⟨fun x ↦ D.bondingMap j (Z.n j) (Z.strictMono_n.id_le j) (Z.d j x),
        (D.continuous_bondingMap hD (Z.strictMono_n.id_le j)).comp (hd j)⟩
  have hg : g₁ ≫ g₂ = (D.smallTopDiagram hD).map ψ := by
    ext y
    exact Z.symm_comp_level j y
  rw [Category.assoc, Z.toLadderHom.toProTopHom_π hC hD hd j]
  change Z.symm.toLadderHom.toProTopHom hD hC hu ≫
      (TauCeti.Pro.π (C.smallTopDiagram hC) u_b ≫ TauCeti.Pro.const.map g₂) = _
  rw [Z.symm.toLadderHom.toProTopHom_π_assoc hD hC hu (Z.m j)]
  change (TauCeti.Pro.π (D.smallTopDiagram hD) v_b ≫ TauCeti.Pro.const.map g₁) ≫
      TauCeti.Pro.const.map g₂ = _
  rw [Category.assoc, ← TauCeti.Pro.const.map_comp, hg,
    TauCeti.Pro.π_naturality, Category.id_comp]

/-- Canonical categorical isomorphism `C.toProTop hC ≅ D.toProTop hD` in `TauCeti.Pro TopCat.{u}`
induced by a continuous Morita zigzag pro-isomorphism `Z : ZigzagIso C D`. -/
noncomputable def proTopIso [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (Z.d k)) (hu : ∀ k, Continuous (Z.u k)) :
    C.toProTop hC ≅ D.toProTop hD where
  hom := Z.toLadderHom.toProTopHom hC hD hd
  inv := Z.symm.toLadderHom.toProTopHom hD hC hu
  hom_inv_id := Z.toProTopHom_comp_symm hC hD hd hu
  inv_hom_id := Z.symm_comp_toProTopHom hC hD hd hu

@[simp, grind =]
lemma proTopIso_hom [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (Z.d k)) (hu : ∀ k, Continuous (Z.u k)) :
    (Z.proTopIso hC hD hd hu).hom = Z.toLadderHom.toProTopHom hC hD hd := rfl

@[simp, grind =]
lemma proTopIso_inv [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (Z.d k)) (hu : ∀ k, Continuous (Z.u k)) :
    (Z.proTopIso hC hD hd hu).inv = Z.symm.toLadderHom.toProTopHom hD hC hu := rfl

/-- Definitional unfolding of `Topology.ZigzagIso.proTopIso`. -/
lemma proTopIso_def [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (Z : ZigzagIso C D) (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (hd : ∀ k, Continuous (Z.d k)) (hu : ∀ k, Continuous (Z.u k)) :
    Z.proTopIso hC hD hd hu =
      { hom := Z.toLadderHom.toProTopHom hC hD hd
        inv := Z.symm.toLadderHom.toProTopHom hD hC hu
        hom_inv_id := Z.toProTopHom_comp_symm hC hD hd hu
        inv_hom_id := Z.symm_comp_toProTopHom hC hD hd hu } := rfl

end ProIso

end ZigzagIso

section Relations

universe u v w

/-- Two inverse sequences `C` and `D` are pro-isomorphic (`Topology.IsProIso`) if there exists a
Morita zigzag pro-isomorphism between them. -/
def IsProIso (C : InverseSeq.{u}) (D : InverseSeq.{v}) : Prop :=
  Nonempty (ZigzagIso C D)

@[simp, grind =]
lemma isProIso_iff {C : InverseSeq.{u}} {D : InverseSeq.{v}} :
    IsProIso C D ↔ Nonempty (ZigzagIso C D) := Iff.rfl

/-- Pro-isomorphism of inverse sequences is reflexive. -/
@[refl]
lemma IsProIso.refl (C : InverseSeq.{u}) : IsProIso C C :=
  ⟨ZigzagIso.refl C⟩

/-- Pro-isomorphism of inverse sequences is symmetric. -/
@[symm]
lemma IsProIso.symm {C : InverseSeq.{u}} {D : InverseSeq.{v}} (h : IsProIso C D) :
    IsProIso D C := by
  obtain ⟨Z⟩ := h
  exact ⟨Z.symm⟩

/-- Pro-isomorphism of inverse sequences is transitive. -/
@[trans]
lemma IsProIso.trans {C : InverseSeq.{u}} {D : InverseSeq.{v}} {E : InverseSeq.{w}}
    (h₁ : IsProIso C D) (h₂ : IsProIso D E) : IsProIso C E := by
  obtain ⟨Z₁⟩ := h₁
  obtain ⟨Z₂⟩ := h₂
  exact ⟨Z₁.trans Z₂⟩

/-- `Topology.IsProIso` is an equivalence relation on `Topology.InverseSeq.{u}`. -/
lemma InverseSeq.isProIso_equivalence :
    Equivalence (IsProIso : InverseSeq.{u} → InverseSeq.{u} → Prop) :=
  ⟨IsProIso.refl, IsProIso.symm, IsProIso.trans⟩

/-- Pro-isomorphic inverse sequences `C` and `D` in the same universe determine isomorphic objects
in `TauCeti.Pro (Type u)`. -/
theorem IsProIso.nonempty_proTypeIso {C D : InverseSeq.{u}} (h : IsProIso C D) :
    Nonempty (C.toProType ≅ D.toProType) := by
  obtain ⟨Z⟩ := h
  exact ⟨Z.proTypeIso⟩

/-- Every inverse sequence `C` is pro-isomorphic to its $p$-truncation `C.truncate p`. -/
lemma InverseSeq.isProIso_truncate (C : InverseSeq.{u}) (p : ℕ) :
    IsProIso C (C.truncate p) :=
  ⟨ZigzagIso.truncate C p⟩

/-- Every inverse sequence `C` is pro-isomorphic to any telescoping `C.telescope m hm`. -/
lemma InverseSeq.isProIso_telescope (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) :
    IsProIso C (C.telescope m hm) :=
  ⟨ZigzagIso.telescope C m hm⟩

/-- Two topological inverse sequences `C` and `D` are topologically pro-isomorphic
(`Topology.IsTopProIso`) if there exists a continuous Morita zigzag pro-isomorphism between them. -/
def IsTopProIso (C : InverseSeq.{u}) (D : InverseSeq.{v})
    [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)] : Prop :=
  ∃ Z : ZigzagIso C D, Z.IsContinuous

@[simp, grind =]
lemma isTopProIso_iff {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)] :
    IsTopProIso C D ↔ ∃ Z : ZigzagIso C D, Z.IsContinuous := Iff.rfl

/-- Topological pro-isomorphism implies set-theoretic pro-isomorphism. -/
lemma IsTopProIso.to_isProIso {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (h : IsTopProIso C D) : IsProIso C D := by
  obtain ⟨Z, -⟩ := h
  exact ⟨Z⟩

/-- Topological pro-isomorphism is reflexive on any continuous inverse sequence `C`. -/
lemma IsTopProIso.refl (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) : IsTopProIso C C :=
  ⟨ZigzagIso.refl C, ZigzagIso.isContinuous_refl C hC⟩

/-- Topological pro-isomorphism of inverse sequences is symmetric. -/
@[symm]
lemma IsTopProIso.symm {C : InverseSeq.{u}} {D : InverseSeq.{v}}
    [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (h : IsTopProIso C D) : IsTopProIso D C := by
  obtain ⟨Z, hZ⟩ := h
  exact ⟨Z.symm, Z.isContinuous_symm hZ⟩

/-- Topological pro-isomorphism of inverse sequences is transitive. -/
@[trans]
lemma IsTopProIso.trans {C : InverseSeq.{u}} {D : InverseSeq.{v}} {E : InverseSeq.{w}}
    [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    [∀ n, TopologicalSpace (E.obj n)]
    (h₁ : IsTopProIso C D) (h₂ : IsTopProIso D E) : IsTopProIso C E := by
  obtain ⟨Z₁, hZ₁⟩ := h₁
  obtain ⟨Z₂, hZ₂⟩ := h₂
  exact ⟨Z₁.trans Z₂, Z₁.isContinuous_trans hZ₁ hZ₂⟩

/-- Topologically pro-isomorphic continuous inverse sequences `C` and `D` in the same universe
determine isomorphic objects in `TauCeti.Pro TopCat.{u}`. -/
theorem IsTopProIso.nonempty_proTopIso {C D : InverseSeq.{u}}
    [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (hD : ∀ n, Continuous (D.bond n))
    (h : IsTopProIso C D) :
    Nonempty (C.toProTop hC ≅ D.toProTop hD) := by
  obtain ⟨Z, -, -, hd, hu⟩ := h
  exact ⟨Z.proTopIso hC hD hd hu⟩

/-- Every continuous inverse sequence `C` is topologically pro-isomorphic to its $p$-truncation
`C.truncate p`. -/
lemma InverseSeq.isTopProIso_truncate (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (p : ℕ) :
    IsTopProIso C (C.truncate p) :=
  ⟨ZigzagIso.truncate C p, ZigzagIso.isContinuous_truncate C hC p⟩

/-- Every continuous inverse sequence `C` is topologically pro-isomorphic to any telescoping
`C.telescope m hm`. -/
lemma InverseSeq.isTopProIso_telescope (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (m : ℕ → ℕ) (hm : StrictMono m) :
    IsTopProIso C (C.telescope m hm) :=
  ⟨ZigzagIso.telescope C m hm, ZigzagIso.isContinuous_telescope C hC m hm⟩

end Relations

end Topology
