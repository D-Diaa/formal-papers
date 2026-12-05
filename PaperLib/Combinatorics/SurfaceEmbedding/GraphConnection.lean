/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.PlanarTriangulationDual

import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Group-Valued Graph Connections and Global Flatness on Genus-0 Surface Embeddings

This module develops group-valued graph connections (`IsGraphConnection`), walk holonomy
(`walkHolonomy`), gauge transformations (`gaugeTransform`), flat connections (`IsFlatConnection`),
tree gauge trivialization, unique covariant sections, and the global flatness theorem on genus-0
closed 2-cell surface embeddings:

1. **Graph connections and holonomy**: `IsGraphConnection`, `walkHolonomy`, `walkHolonomy_reverse`,
   `gaugeTransform`, `isGraphConnection_gaugeTransform`, `walkHolonomy_gaugeTransform`,
   `IsFlatConnection`, and `isFlatConnection_gaugeTransform_iff`.
2. **Covariant sections and tree gauge trivialization**:
   `existsUnique_covariant_section_of_isFlatConnection` (for `H`-valued sections),
   `existsUnique_covariant_action_section_of_isFlatConnection` (for any right `H`-action
   `[MulAction Hᵐᵒᵖ X]`), and `exists_gaugeTransform_eq_one_on_tree`.
3. **Global flatness on genus-0 surface embeddings**:
   `SurfaceEmbedding.isFlatConnection_of_forall_vertexLink_holonomy_eq_one` and
   `SurfaceEmbedding.IsOrientedPlanarTriangulation.isFlatConnection_of_four_le_card`: for any
   group `H`, an `H`-connection on `Φ.dualGraph` (`Φ.eulerChar = 2`) with trivial holonomy around
   every primal vertex link (`Φ.vertexLinkDualWalk`) is globally flat, proved combinatorially via
   primal/dual spanning-tree duality, tree gauge trivialization, and forest leaf peeling.
4. **Concrete examples on $K_4$**: positive and negative `ℤˣ`-connection witnesses on an
   explicit oriented planar triangulation of $K_4$.

## Main declarations

* `SimpleGraph.IsGraphConnection`, `SimpleGraph.walkHolonomy`, `SimpleGraph.gaugeTransform`,
  `SimpleGraph.IsFlatConnection`.
* `SimpleGraph.existsUnique_covariant_section_of_isFlatConnection`,
  `SimpleGraph.existsUnique_covariant_action_section_of_isFlatConnection`,
  `SimpleGraph.exists_gaugeTransform_eq_one_on_tree`.
* `SimpleGraph.SurfaceEmbedding.isFlatConnection_of_forall_vertexLink_holonomy_eq_one`,
  `SimpleGraph.SurfaceEmbedding.IsOrientedPlanarTriangulation.isFlatConnection_of_four_le_card`.
* `SimpleGraph.exists_k4_orientedPlanarTriangulation_connection_witnesses`.
-/

public section

universe u w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

section GraphConnections

variable {U : Type*} {D : SimpleGraph U} {H : Type*} [Group H]

/-- A map `Υ : D.Dart → H` is a *graph connection* if `Υ d.symm = (Υ d)⁻¹` for every dart `d`. -/
def IsGraphConnection (D : SimpleGraph U) (Υ : D.Dart → H) : Prop :=
  ∀ d : D.Dart, Υ d.symm = (Υ d)⁻¹

theorem isGraphConnection_def (D : SimpleGraph U) (Υ : D.Dart → H) :
    IsGraphConnection D Υ = (∀ d : D.Dart, Υ d.symm = (Υ d)⁻¹) := by rfl

theorem isGraphConnection_iff (D : SimpleGraph U) (Υ : D.Dart → H) :
    IsGraphConnection D Υ ↔ ∀ d : D.Dart, Υ d.symm = (Υ d)⁻¹ := Iff.rfl

/-- The ordered product (holonomy / parallel transport) of `Υ : D.Dart → H` along a walk `p`. -/
def walkHolonomy (Υ : D.Dart → H) : ∀ {a b : U}, D.Walk a b → H
  | _, _, .nil => 1
  | _, _, .cons h p => Υ ⟨(_, _), h⟩ * walkHolonomy Υ p

@[simp, grind =] theorem walkHolonomy_nil (Υ : D.Dart → H) (a : U) :
    walkHolonomy Υ (Walk.nil : D.Walk a a) = 1 := by rfl

@[simp, grind =] theorem walkHolonomy_cons (Υ : D.Dart → H) {a b c : U} (h : D.Adj a b)
    (p : D.Walk b c) : walkHolonomy Υ (Walk.cons h p) = Υ ⟨(a, b), h⟩ * walkHolonomy Υ p := by rfl

@[simp] theorem walkHolonomy_copy (Υ : D.Dart → H) {a b a' b' : U} (p : D.Walk a b)
    (ha : a = a') (hb : b = b') : walkHolonomy Υ (p.copy ha hb) = walkHolonomy Υ p := by
  subst ha; subst hb; rfl

@[simp, grind =] theorem walkHolonomy_append (Υ : D.Dart → H) {a b c : U} (p : D.Walk a b)
    (q : D.Walk b c) : walkHolonomy Υ (p.append q) = walkHolonomy Υ p * walkHolonomy Υ q := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, mul_assoc]

/-- The holonomy of a walk equals the list product of `Υ` mapped across `p.darts`. -/
theorem walkHolonomy_eq_prod_map_darts (Υ : D.Dart → H) {a b : U} (p : D.Walk a b) :
    walkHolonomy Υ p = (p.darts.map Υ).prod := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

/-- Reversing a walk inverts its holonomy under any graph connection. -/
theorem walkHolonomy_reverse {Υ : D.Dart → H} (hΥ : IsGraphConnection D Υ)
    {a b : U} (p : D.Walk a b) : walkHolonomy Υ p.reverse = (walkHolonomy Υ p)⁻¹ := by
  induction p with
  | nil => simp
  | @cons x y _ h q ih =>
    rw [Walk.reverse_cons, walkHolonomy_append, ih, walkHolonomy_cons, walkHolonomy_nil, mul_one,
      show Υ ⟨(y, x), h.symm⟩ = (Υ ⟨(x, y), h⟩)⁻¹ from hΥ ⟨(x, y), h⟩,
      walkHolonomy_cons, mul_inv_rev]

/-- Traversing a walk followed by its reversal has trivial holonomy under any graph connection. -/
@[grind =] theorem walkHolonomy_of_append_reverse {Υ : D.Dart → H}
    (hΥ : IsGraphConnection D Υ) {a b : U} (p : D.Walk a b) :
    walkHolonomy Υ (p.append p.reverse) = 1 := by
  rw [walkHolonomy_append, walkHolonomy_reverse hΥ, mul_inv_cancel]

/-- Gauge transformation `gaugeTransform g Υ d = g d.fst * Υ d * (g d.snd)⁻¹`. -/
def gaugeTransform (g : U → H) (Υ : D.Dart → H) : D.Dart → H :=
  fun d ↦ g d.fst * Υ d * (g d.snd)⁻¹

theorem gaugeTransform_def (g : U → H) (Υ : D.Dart → H) :
    gaugeTransform g Υ = fun d ↦ g d.fst * Υ d * (g d.snd)⁻¹ := by rfl

@[simp, grind =] theorem gaugeTransform_apply (g : U → H) (Υ : D.Dart → H) (d : D.Dart) :
    gaugeTransform g Υ d = g d.fst * Υ d * (g d.snd)⁻¹ := by rfl

/-- Gauge transformations preserve `IsGraphConnection`. -/
theorem isGraphConnection_gaugeTransform {Υ : D.Dart → H} (hΥ : IsGraphConnection D Υ)
    (g : U → H) : IsGraphConnection D (gaugeTransform g Υ) := fun d ↦ by
  have h1 : d.symm.fst = d.snd := rfl; have h2 : d.symm.snd = d.fst := rfl
  simp only [gaugeTransform_apply, h1, h2, hΥ d]; group

/-- Gauge transformation conjugates walk holonomy by the endpoint gauge values. -/
theorem walkHolonomy_gaugeTransform (g : U → H) (Υ : D.Dart → H) {a b : U} (p : D.Walk a b) :
    walkHolonomy (gaugeTransform g Υ) p = g a * walkHolonomy Υ p * (g b)⁻¹ := by
  induction p with
  | nil => simp
  | @cons _ _ _ _ _ ih => rw [walkHolonomy_cons, walkHolonomy_cons, gaugeTransform_apply, ih]; group

/-- Gauge transformation preserves triviality of closed-walk holonomy. -/
theorem walkHolonomy_gaugeTransform_closed_eq_one_iff (g : U → H) (Υ : D.Dart → H)
    {a : U} (p : D.Walk a a) :
    walkHolonomy (gaugeTransform g Υ) p = 1 ↔ walkHolonomy Υ p = 1 := by
  rw [walkHolonomy_gaugeTransform]
  exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun x ↦ (g a)⁻¹ * x * g a) h,
    fun h ↦ by simp [h]⟩

/-- A graph connection `Υ : D.Dart → H` is *flat* if every closed walk has trivial holonomy. -/
def IsFlatConnection (D : SimpleGraph U) (Υ : D.Dart → H) : Prop :=
  IsGraphConnection D Υ ∧ ∀ {a : U} (p : D.Walk a a), walkHolonomy Υ p = 1

theorem isFlatConnection_def (D : SimpleGraph U) (Υ : D.Dart → H) : IsFlatConnection D Υ =
    (IsGraphConnection D Υ ∧ ∀ {a : U} (p : D.Walk a a), walkHolonomy Υ p = 1) := by rfl

theorem isFlatConnection_iff (D : SimpleGraph U) (Υ : D.Dart → H) :
    IsFlatConnection D Υ ↔
      IsGraphConnection D Υ ∧ ∀ {a : U} (p : D.Walk a a), walkHolonomy Υ p = 1 := Iff.rfl

/-- Gauge transformation preserves flatness of graph connections. -/
theorem isFlatConnection_gaugeTransform_iff (g : U → H) (Υ : D.Dart → H) :
    IsFlatConnection D (gaugeTransform g Υ) ↔ IsFlatConnection D Υ := by
  refine ⟨fun ⟨hconn, hflat⟩ ↦ ⟨fun d ↦ ?_, fun p ↦
      (walkHolonomy_gaugeTransform_closed_eq_one_iff g Υ p).mp (hflat p)⟩,
    fun ⟨hconn, hflat⟩ ↦ ⟨isGraphConnection_gaugeTransform hconn g, fun p ↦
      (walkHolonomy_gaugeTransform_closed_eq_one_iff g Υ p).mpr (hflat p)⟩⟩
  have h := hconn d; have h1 : d.symm.fst = d.snd := rfl; have h2 : d.symm.snd = d.fst := rfl
  simp only [gaugeTransform_apply, h1, h2] at h
  simpa [mul_assoc, mul_inv_rev] using congrArg (fun x ↦ (g d.snd)⁻¹ * x * g d.fst) h

/-- Under a flat connection, any two walks with the same endpoints have equal holonomy. -/
theorem walkHolonomy_eq_of_isFlatConnection {Υ : D.Dart → H} (hflat : IsFlatConnection D Υ)
    {a b : U} (p q : D.Walk a b) : walkHolonomy Υ p = walkHolonomy Υ q := by
  have h := hflat.2 (p.append q.reverse)
  rw [walkHolonomy_append, walkHolonomy_reverse hflat.1, mul_inv_eq_one] at h; exact h

/-- **Existence and uniqueness of group-valued covariant sections**: on a connected graph `D`,
every flat `H`-connection `Υ` admits a unique section `ξ : U → H` with `ξ u₀ = h₀` satisfying
`ξ d.snd = ξ d.fst * Υ d` along every dart `d`. -/
theorem existsUnique_covariant_section_of_isFlatConnection {Υ : D.Dart → H}
    (hconn : D.Connected) (hflat : IsFlatConnection D Υ) (u₀ : U) (h₀ : H) :
    ∃! ξ : U → H, ξ u₀ = h₀ ∧ ∀ d : D.Dart, ξ d.snd = ξ d.fst * Υ d := by
  let ξ : U → H := fun u ↦ h₀ * walkHolonomy Υ (hconn.preconnected u₀ u).some
  have hξ_walk : ∀ {ξ' : U → H}, (∀ d : D.Dart, ξ' d.snd = ξ' d.fst * Υ d) →
      ∀ {a b : U} (p : D.Walk a b), ξ' b = ξ' a * walkHolonomy Υ p := by
    intro ξ' hcov a b p; induction p with
    | nil => simp
    | @cons x y _ h _ ih => rw [ih, hcov ⟨(x, y), h⟩, walkHolonomy_cons, mul_assoc]
  refine ⟨ξ, ⟨?_, fun d ↦ ?_⟩, fun ξ' ⟨h0', hcov'⟩ ↦ funext fun u ↦ ?_⟩
  · dsimp only [ξ]
    rw [walkHolonomy_eq_of_isFlatConnection hflat (hconn.preconnected u₀ u₀).some Walk.nil,
      walkHolonomy_nil, mul_one]
  · dsimp only [ξ]
    rw [walkHolonomy_eq_of_isFlatConnection hflat (hconn.preconnected u₀ d.snd).some
      ((hconn.preconnected u₀ d.fst).some.append (Walk.cons d.adj Walk.nil)),
      walkHolonomy_append, walkHolonomy_cons, walkHolonomy_nil, mul_one, mul_assoc]
  · rw [hξ_walk hcov' (hconn.preconnected u₀ u).some, h0']

/-- **Existence and uniqueness of covariant sections for right `H`-actions**: on a connected graph
`D`, for any `[MulAction Hᵐᵒᵖ X]` and `ξ₀ : X`, a flat `H`-connection `Υ` admits a unique
covariant section `ξ : U → X` with `ξ u₀ = ξ₀` and `ξ d.snd = MulOpposite.op (Υ d) • ξ d.fst`. -/
theorem existsUnique_covariant_action_section_of_isFlatConnection {X : Type*} [MulAction Hᵐᵒᵖ X]
    {Υ : D.Dart → H} (hconn : D.Connected) (hflat : IsFlatConnection D Υ) (u₀ : U) (ξ₀ : X) :
    ∃! ξ : U → X, ξ u₀ = ξ₀ ∧ ∀ d : D.Dart, ξ d.snd = MulOpposite.op (Υ d) • ξ d.fst := by
  obtain ⟨g, ⟨hg0, hgcov⟩, _⟩ :=
    existsUnique_covariant_section_of_isFlatConnection hconn hflat u₀ (1 : H)
  have hwalk : ∀ {ξ' : U → X}, (∀ d : D.Dart, ξ' d.snd = MulOpposite.op (Υ d) • ξ' d.fst) →
      ∀ {a b : U} (p : D.Walk a b), ξ' b = MulOpposite.op (walkHolonomy Υ p) • ξ' a := by
    intro ξ' hcov a b p; induction p with
    | nil => simp
    | @cons x y _ h _ ih =>
      rw [ih, hcov ⟨(x, y), h⟩, walkHolonomy_cons, MulOpposite.op_mul, mul_smul]
  have hg_walk : ∀ {a b : U} (p : D.Walk a b), g b = g a * walkHolonomy Υ p := by
    intro a b p; induction p with
    | nil => simp
    | @cons x y _ h _ ih => rw [ih, hgcov ⟨(x, y), h⟩, walkHolonomy_cons, mul_assoc]
  refine ⟨fun u ↦ MulOpposite.op (g u) • ξ₀, ⟨by simp [hg0], fun d ↦ ?_⟩,
    fun ξ' ⟨h0', hcov'⟩ ↦ funext fun u ↦ ?_⟩
  · dsimp only; rw [hgcov d, MulOpposite.op_mul, mul_smul]
  · obtain ⟨p⟩ := hconn.preconnected u₀ u; rw [hwalk hcov' p, h0', hg_walk p, hg0, one_mul]

/-- **Tree gauge trivialization**: any graph connection `Υ` on `D` can be gauge-transformed to
equal `1` along every dart of any spanning tree `T ≤ D`. -/
theorem exists_gaugeTransform_eq_one_on_tree {T : SimpleGraph U} (hT_le : T ≤ D)
    (hT : T.IsTree) {Υ : D.Dart → H} (hΥ : IsGraphConnection D Υ) :
    ∃ g : U → H, ∀ d : D.Dart, T.Adj d.fst d.snd → gaugeTransform g Υ d = 1 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  have hex : ∀ a : U, ∃ p : T.Walk r a, p.IsPath := fun a ↦
    let ⟨q⟩ := hT.connected.preconnected r a; ⟨q.toPath, q.toPath.2⟩
  have huniq : ∀ {a b : U} {p q : T.Walk a b}, p.IsPath → q.IsPath → p = q := fun hp hq ↦
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp⟩ ⟨_, hq⟩)
  let g : U → H := fun a ↦ walkHolonomy Υ ((hex a).choose.mapLe hT_le)
  have hmc : ∀ {a b c : U} (p : T.Walk a b) (hab : T.Adj b c),
      walkHolonomy Υ ((p.concat hab).mapLe hT_le) =
        walkHolonomy Υ (p.mapLe hT_le) * Υ ⟨(b, c), hT_le hab⟩ := fun p hab ↦ by
    rw [Walk.concat_eq_append, Walk.mapLe_append, walkHolonomy_append]; simp [Walk.mapLe]
  refine ⟨g, fun d hadj ↦ ?_⟩
  let pa := (hex d.fst).choose; have hpa : pa.IsPath := (hex d.fst).choose_spec
  let pb := (hex d.snd).choose; have hpb : pb.IsPath := (hex d.snd).choose_spec
  by_cases hb : d.snd ∈ pa.support
  · have hpb_eq : pb = pa.takeUntil d.snd hb := huniq hpb (hpa.takeUntil hb)
    have ha_not : d.fst ∉ pb.support := by
      rw [hpb_eq]; intro ha
      have hnodup := hpa.support_nodup; rw [← pa.take_spec hb, Walk.support_append] at hnodup
      have hcons : ∀ {x y : U} (q : T.Walk x y), x ≠ y → y ∈ q.support.tail := fun q hne ↦ by
        cases q with | nil => exact (hne rfl).elim | cons _ q' => simp [Walk.support_cons]
      exact (List.nodup_append.mp hnodup).2.2 d.fst ha d.fst
        (hcons (pa.dropUntil d.snd hb) hadj.ne.symm) rfl
    have hpa_eq : pa = pb.concat hadj.symm := huniq hpa (hpb.concat ha_not hadj.symm)
    rw [gaugeTransform_apply]
    change walkHolonomy Υ (pa.mapLe hT_le) * Υ d * (walkHolonomy Υ (pb.mapLe hT_le))⁻¹ = 1
    rw [hpa_eq, hmc, show Υ ⟨(d.snd, d.fst), hT_le hadj.symm⟩ = (Υ d)⁻¹ from hΥ d]; group
  · have hpb_eq : pb = pa.concat hadj := huniq hpb (hpa.concat hb hadj)
    rw [gaugeTransform_apply]
    change walkHolonomy Υ (pa.mapLe hT_le) * Υ d * (walkHolonomy Υ (pb.mapLe hT_le))⁻¹ = 1
    rw [hpb_eq, hmc]; group

end GraphConnections

section GlobalFlatness

private lemma exists_leaf_of_isAcyclic {V : Type*} [Fintype V]
    {K : SimpleGraph V} [DecidableRel K.Adj] (hacyc : K.IsAcyclic) (hne : K.edgeSet.Nonempty) :
    ∃ v : V, K.degree v = 1 := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    have hab : K.Adj a b := K.mem_edgeSet.mp he
    let C : Set V := {v | K.Reachable a v}; let KC : SimpleGraph C := K.induce C
    have hKC_conn : KC.Connected := (SimpleGraph.connected_iff KC).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      obtain ⟨p⟩ := hx.symm.trans hy
      have hlift : ∀ {u w : V} (q : K.Walk u w) (hu : u ∈ C),
          KC.Reachable ⟨u, hu⟩ ⟨w, hu.trans q.reachable⟩ := by
        intro u w q; induction q with
        | nil => intro _; exact Reachable.refl _
        | @cons u' v' _ hadj _ ih =>
          intro hu; have hc : KC.Adj ⟨u', hu⟩ ⟨v', hu.trans hadj.reachable⟩ := hadj
          exact hc.reachable.trans (ih (hu.trans hadj.reachable))
      exact hlift p hx, ⟨⟨a, Reachable.refl a⟩⟩⟩
    have hKC_acyc : KC.IsAcyclic := fun _ p hp ↦
      hacyc (p.map (Embedding.induce (G := K) C).toHom)
        (hp.map (Embedding.induce (G := K) C).injective)
    have _ : Nontrivial C := ⟨⟨⟨a, Reachable.refl a⟩, ⟨b, hab.reachable⟩,
      fun h ↦ hab.ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨⟨v, hv⟩, hv1⟩ := IsTree.exists_vert_degree_one_of_nontrivial ⟨hKC_conn, hKC_acyc⟩
    refine ⟨v, hv1 ▸ Finset.card_bij
      (fun w hw ↦ ⟨w, hv.trans ((K.mem_neighborFinset v w).mp hw).reachable⟩)
      (fun w hw ↦ (KC.mem_neighborFinset ⟨v, hv⟩ _).mpr ((K.mem_neighborFinset v w).mp hw))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨w, _⟩ hw ↦
        ⟨w, (K.mem_neighborFinset v w).mpr ((KC.mem_neighborFinset ⟨v, hv⟩ _).mp hw), rfl⟩)⟩

private lemma bool_cycle_eq_of_forall_ne {n : ℕ} (hn : 0 < n) (f : Fin n → Bool) (m₀ : Fin n)
    (h : ∀ m : Fin n, m ≠ m₀ → f (finRotate n m) = f m) : f (finRotate n m₀) = f m₀ := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have hpow : ∀ (k : ℕ) (x : Fin n), (((finRotate n) ^ k) x : ℕ) = (x.1 + k) % n := fun k ↦ by
    induction k with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.2]
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one',
        Nat.add_mod_mod, ih x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hstep : ∀ k : ℕ, k < n → f (((finRotate n) ^ k) (finRotate n m₀)) = f (finRotate n m₀) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hne : ((finRotate n) ^ k) (finRotate n m₀) ≠ m₀ := fun heq ↦ by
        have hv := congrArg Fin.val heq
        rw [hpow, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
          add_assoc] at hv; have hm0 := m₀.2
        by_cases hlt : m₀.1 + (1 + k) < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show m₀.1 + (1 + k) = (m₀.1 + (1 + k) - n) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      rw [pow_succ', Equiv.Perm.mul_apply, h _ hne, ih (by omega)]
  have hend : ((finRotate n) ^ (n - 1)) (finRotate n m₀) = m₀ := Fin.ext <| by
    rw [hpow, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
      show m₀.1 + 1 + (n - 1) = m₀.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt m₀.2]
  exact (hend ▸ hstep (n - 1) (by omega)).symm

private lemma list_ofFn_prod_eq_of_forall_ne_eq_one {H : Type*} [Monoid H] :
    ∀ {n : ℕ} (f : Fin n → H) (m₀ : Fin n), (∀ m, m ≠ m₀ → f m = 1) → (List.ofFn f).prod = f m₀
  | 0, _, m₀, _ => m₀.elim0
  | n + 1, f, m₀, h => by
    rw [List.ofFn_succ, List.prod_cons]
    cases m₀ using Fin.cases with
    | zero =>
      rw [List.prod_eq_one fun x hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact h i.succ (Fin.succ_ne_zero i), mul_one]
    | succ j =>
      rw [h 0 (Fin.succ_ne_zero j).symm, one_mul]
      exact list_ofFn_prod_eq_of_forall_ne_eq_one (fun i ↦ f i.succ) j
        fun i hi ↦ h i.succ (fun heq ↦ hi (Fin.succ_injective _ heq))

private lemma exists_unique_leaf_dart_of_subforest {V : Type*} [Finite V] {G T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (P : G.Dart → Prop)
    (hPsymm : ∀ d : G.Dart, P d.symm ↔ P d)
    (hPsub : ∀ d : G.Dart, P d → d.edge ∈ T.edgeSet) (hPne : ∃ d : G.Dart, P d) :
    ∃ (v : V) (d₀ : G.Dart), d₀.fst = v ∧ P d₀ ∧ ∀ d : G.Dart, d.fst = v → P d → d = d₀ := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let B : SimpleGraph V :=
    { Adj := fun a b ↦ ∃ h : T.Adj a b, P ⟨(a, b), hT_le h⟩
      symm := ⟨fun a b ⟨h, hP⟩ ↦ ⟨h.symm, (hPsymm ⟨(a, b), hT_le h⟩).mpr hP⟩⟩
      loopless := ⟨fun a ⟨h, _⟩ ↦ T.loopless.irrefl a h⟩ }
  have hB_le : B ≤ T := fun _ _ h ↦ h.1
  have hB_acyc : B.IsAcyclic := fun _ p hp ↦ hT_acyc (p.mapLe hB_le) (hp.mapLe hB_le)
  have hB_ne : B.edgeSet.Nonempty := by
    obtain ⟨d, hdP⟩ := hPne; exact ⟨d.edge, T.mem_edgeSet.mp (hPsub d hdP), hdP⟩
  obtain ⟨v, hv1⟩ := exists_leaf_of_isAcyclic hB_acyc hB_ne
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv1
  have hvw : B.Adj v w :=
    (B.mem_neighborFinset v w).mp (by rw [hw]; exact Finset.mem_singleton_self w)
  refine ⟨v, ⟨(v, w), hT_le hvw.1⟩, rfl, hvw.2, fun d hfst hdP ↦ ?_⟩
  have hTadj : T.Adj v d.snd := by rw [← hfst]; exact T.mem_edgeSet.mp (hPsub d hdP)
  have hBadj : B.Adj v d.snd := ⟨hTadj, by
    rwa [show (⟨(v, d.snd), hT_le hTadj⟩ : G.Dart) = d from Dart.ext _ _ (Prod.ext hfst.symm rfl)]⟩
  exact Dart.ext _ _ (Prod.ext hfst
    (Finset.mem_singleton.mp (hw ▸ (B.mem_neighborFinset v d.snd).mpr hBadj)))

namespace SurfaceEmbedding

private def dualComplGraph {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    (T : SimpleGraph V) : SimpleGraph Φ.Face where
  Adj a b := ∃ h : Φ.dualGraph.Adj a b,
    (Φ.dualDartEquiv hstr ho hsd ⟨(a, b), h⟩).edge ∉ T.edgeSet
  symm := ⟨fun a b ⟨h, hnot⟩ ↦ ⟨h.symm, by
    have hs : (Φ.dualDartEquiv hstr ho hsd ⟨(b, a), h.symm⟩).edge =
        (Φ.dualDartEquiv hstr ho hsd ⟨(a, b), h⟩).edge := by
      change (Φ.dualDartEquiv hstr ho hsd (⟨(a, b), h⟩ : Φ.dualGraph.Dart).symm).edge = _
      rw [Φ.dualDartEquiv_map_symm]; exact Dart.edge_symm _
    rwa [hs]⟩⟩
  loopless := ⟨fun a ⟨h, _⟩ ↦ Φ.dualGraph.loopless.irrefl a h⟩

private lemma dualComplGraph_le {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    (T : SimpleGraph V) : Φ.dualComplGraph hstr ho hsd T ≤ Φ.dualGraph := fun _ _ h ↦ h.1

private lemma dualComplGraph_preconnected {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) {T : SimpleGraph V} (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) :
    (Φ.dualComplGraph hstr ho hsd T).Preconnected := by
  classical
  have _ : Finite V := Φ.finite_vertex; let Dcompl := Φ.dualComplGraph hstr ho hsd T
  by_contra hnot; unfold Preconnected at hnot; push Not at hnot
  obtain ⟨f₀, f₁, hnotreach⟩ := hnot
  let A : Set Φ.Face := {f | Dcompl.Reachable f₀ f}
  let Pcut : G.Dart → Prop := fun d ↦ ¬ (Φ.faceOfDart ho d ∈ A ↔ Φ.faceOfDart ho d.symm ∈ A)
  have hPcut_symm : ∀ d : G.Dart, Pcut d.symm ↔ Pcut d := fun d ↦ by
    simp only [Pcut, Dart.symm_symm, iff_comm]
  have hPcut_sub : ∀ d : G.Dart, Pcut d → d.edge ∈ T.edgeSet := fun d hd ↦ by
    by_contra hnotT
    have hadj : Dcompl.Adj (Φ.faceOfDart ho d) (Φ.faceOfDart ho d.symm) := by
      refine ⟨(Φ.dualGraph_adj_iff_exists_dart ho).mpr
        ⟨Φ.faceOfDart_ne_faceOfDart_symm hstr ho d, d, rfl, rfl⟩, ?_⟩
      have hdeq : Φ.dualDartEquiv hstr ho hsd ⟨(Φ.faceOfDart ho d, Φ.faceOfDart ho d.symm),
          (Φ.dualGraph_adj_iff_exists_dart ho).mpr
            ⟨Φ.faceOfDart_ne_faceOfDart_symm hstr ho d, d, rfl, rfl⟩⟩ = d := by
        apply (Φ.dualDartEquiv hstr ho hsd).symm.injective
        rw [Equiv.symm_apply_apply]; ext <;> simp
      rwa [hdeq]
    exact hd ⟨fun h1 ↦ h1.trans hadj.reachable, fun h2 ↦ h2.trans hadj.symm.reachable⟩
  have hPcut_ne : ∃ d : G.Dart, Pcut d := by
    obtain ⟨p⟩ := Φ.dualGraph_connected.preconnected f₀ f₁
    have hex : ∀ {a b : Φ.Face} (q : Φ.dualGraph.Walk a b),
        a ∈ A → b ∉ A → ∃ x y : Φ.Face, Φ.dualGraph.Adj x y ∧ x ∈ A ∧ y ∉ A := by
      intro a b q; induction q with
      | nil => intro ha hna; exact absurd ha hna
      | @cons a m _ hadj _ ih =>
        intro ha hnb; by_cases hm : m ∈ A
        · exact ih hm hnb
        · exact ⟨a, m, hadj, ha, hm⟩
    obtain ⟨x, y, hxy, hxA, hynA⟩ := hex p (Reachable.refl f₀) hnotreach
    refine ⟨Φ.dualDartEquiv hstr ho hsd ⟨(x, y), hxy⟩, ?_⟩
    dsimp only [Pcut]; rw [Φ.faceOfDart_dualDartEquiv, Φ.faceOfDart_dualDartEquiv_symm]
    exact fun h ↦ hynA (h.mp hxA)
  obtain ⟨v, d₀, hd₀_fst, hd₀_cut, hd₀_uniq⟩ :=
    exists_unique_leaf_dart_of_subforest hT_le hT_acyc Pcut hPcut_symm hPcut_sub hPcut_ne
  obtain ⟨m₀, hm₀⟩ := (Φ.vertexLinkDart_bijective ho v).2 ⟨d₀, hd₀_fst⟩
  have hm₀_val : Φ.vertexLinkDart ho v m₀ = d₀ := congrArg Subtype.val hm₀
  have hcycle := bool_cycle_eq_of_forall_ne (Φ.linkLen_pos v)
    (fun m ↦ decide (Φ.vertexLinkFaces ho v m ∈ A)) m₀ fun m hm ↦ by
      rw [Φ.vertexLinkFaces_finRotate ho v m, Φ.vertexLinkFaces_def]
      have hnotcut : ¬ Pcut (Φ.vertexLinkDart ho v m) := fun hcut ↦
        hm ((Φ.vertexLinkDart_bijective ho v).1
          (Subtype.ext ((hd₀_uniq _ (Φ.vertexLinkDart_fst ho v m) hcut).trans hm₀_val.symm)))
      simp only [Pcut, not_not] at hnotcut; simp [hnotcut]
  rw [Φ.vertexLinkFaces_finRotate ho v m₀, Φ.vertexLinkFaces_def, hm₀_val] at hcycle
  exact hd₀_cut ⟨fun h ↦ of_decide_eq_true (hcycle.trans (decide_eq_true h)),
    fun h ↦ of_decide_eq_true (hcycle.symm.trans (decide_eq_true h))⟩

private lemma dualComplGraph_isTree {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (hT_reach : T.Reachable = G.Reachable) :
    (Φ.dualComplGraph hstr ho hsd T).IsTree := by
  classical
  have _ : Finite V := Φ.finite_vertex; let Dcompl := Φ.dualComplGraph hstr ho hsd T
  have hG_conn : G.Connected := connected_of_toSerreGraph_connected Φ.connected
  have hT_comp : Nat.card T.ConnectedComponent = 1 := by
    rw [Nat.card_congr (T.connectedComponentEquivOfReachableEq hT_reach)]
    have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hG_conn.nonempty.some⟩
    have _ : Subsingleton G.ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ c₁.ind fun v₁ ↦ c₂.ind fun v₂ ↦
        ConnectedComponent.sound (hG_conn.preconnected v₁ v₂)⟩
    exact Nat.card_unique
  have hT_edges : T.edgeSet.ncard + 1 = Nat.card V := by
    have h := hT_acyc.ncard_edgeSet_add_card_connectedComponent; rwa [hT_comp] at h
  have hcompl_card : (G.edgeSet \ T.edgeSet).ncard + 1 = Nat.card Φ.Face := by
    have hdiff :=
      Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hT_le) (Set.toFinite _)
    have hE := natCard_geomEdge_eq_ncard_edgeSet G
    rw [Φ.eulerChar_def, PolygonalComplex.eulerChar_def] at hχ
    change (Nat.card V : ℤ) - Nat.card G.toSerreGraph.GeomEdge + Nat.card Φ.Face = 2 at hχ; omega
  have hDcompl_edges : Dcompl.edgeSet.ncard = (G.edgeSet \ T.edgeSet).ncard := by
    let dOf : (G.edgeSet \ T.edgeSet : Set (Sym2 V)) → G.Dart := fun ⟨e, he⟩ ↦
      ⟨Quot.out e, G.mem_edgeSet.mp
        (by rw [show s((Quot.out e).1, (Quot.out e).2) = e from Quot.out_eq e]; exact he.1)⟩
    have hdOf_e : ∀ e, (dOf e).edge = e.1 := fun ⟨e, _⟩ ↦ Quot.out_eq e
    let φ : (G.edgeSet \ T.edgeSet : Set (Sym2 V)) → Dcompl.edgeSet := fun e ↦
      ⟨s(Φ.faceOfDart ho (dOf e), Φ.faceOfDart ho (dOf e).symm), by
        have hadj : Φ.dualGraph.Adj (Φ.faceOfDart ho (dOf e)) (Φ.faceOfDart ho (dOf e).symm) :=
          (Φ.dualGraph_adj_iff_exists_dart ho).mpr
            ⟨Φ.faceOfDart_ne_faceOfDart_symm hstr ho _, dOf e, rfl, rfl⟩
        refine ⟨hadj, ?_⟩
        have heq : Φ.dualDartEquiv hstr ho hsd
            ⟨(Φ.faceOfDart ho (dOf e), Φ.faceOfDart ho (dOf e).symm), hadj⟩ = dOf e := by
          apply (Φ.dualDartEquiv hstr ho hsd).symm.injective
          rw [Equiv.symm_apply_apply]; ext <;> simp
        have hedge : (Φ.dualDartEquiv hstr ho hsd
            ⟨(Φ.faceOfDart ho (dOf e), Φ.faceOfDart ho (dOf e).symm), hadj⟩).edge = e.1 :=
          (congrArg Dart.edge heq).trans (hdOf_e e)
        exact hedge.symm ▸ e.2.2⟩
    have hφ_inj : Function.Injective φ := fun e₁ e₂ heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd := Φ.dart_eq_of_faceOfDart_eq hstr ho hsd h1 h2
        exact Subtype.ext ((hdOf_e e₁).symm.trans ((congrArg Dart.edge hd).trans (hdOf_e e₂)))
      · have hd := Φ.dart_eq_of_faceOfDart_eq hstr ho hsd h1 (by simpa using h2)
        exact Subtype.ext ((hdOf_e e₁).symm.trans
          ((congrArg Dart.edge hd).trans ((Dart.edge_symm _).trans (hdOf_e e₂))))
    have hφ_surj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
      induction q using Sym2.ind with
      | _ a b =>
        obtain ⟨hadj, hnotT⟩ := Dcompl.mem_edgeSet.mp hq
        let d := Φ.dualDartEquiv hstr ho hsd ⟨(a, b), hadj⟩
        let e : (G.edgeSet \ T.edgeSet : Set (Sym2 V)) := ⟨d.edge, d.edge_mem, hnotT⟩
        refine ⟨e, Subtype.ext ?_⟩
        change s(Φ.faceOfDart ho (dOf e), Φ.faceOfDart ho (dOf e).symm) = s(a, b)
        rcases Sym2.eq_iff.mp (hdOf_e e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hd : dOf e = d := Dart.ext _ _ (Prod.ext h1 h2)
          rw [hd, Φ.faceOfDart_dualDartEquiv, Φ.faceOfDart_dualDartEquiv_symm]
        · have hd : dOf e = d.symm := Dart.ext _ _ (Prod.ext h1 h2)
          rw [hd, Dart.symm_symm, Φ.faceOfDart_dualDartEquiv, Φ.faceOfDart_dualDartEquiv_symm,
            Sym2.eq_swap]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)).symm
  have hpre := Φ.dualComplGraph_preconnected hstr ho hsd hT_le hT_acyc
  have hconn : Dcompl.Connected :=
    (SimpleGraph.connected_iff Dcompl).mpr ⟨hpre, Φ.dualGraph_connected.nonempty⟩
  obtain ⟨DT, hDT_le, hDT_acyc, hDT_reach⟩ := Dcompl.exists_isAcyclic_reachable_eq_le
  have hDT_comp : Nat.card DT.ConnectedComponent = 1 := by
    rw [Nat.card_congr (DT.connectedComponentEquivOfReachableEq hDT_reach)]
    have _ : Nonempty Dcompl.ConnectedComponent := ⟨Dcompl.connectedComponentMk hconn.nonempty.some⟩
    have _ : Subsingleton Dcompl.ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ c₁.ind fun a ↦ c₂.ind fun b ↦ ConnectedComponent.sound (hpre a b)⟩
    exact Nat.card_unique
  have hDT_edges : DT.edgeSet.ncard + 1 = Nat.card Φ.Face := by
    have h := hDT_acyc.ncard_edgeSet_add_card_connectedComponent; rwa [hDT_comp] at h
  have hDT_eq : DT = Dcompl := SimpleGraph.edgeSet_injective <|
    Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hDT_le) (by omega) (Set.toFinite _)
  have hDcompl_acyc : Dcompl.IsAcyclic := by rwa [← hDT_eq]
  exact ⟨hconn, hDcompl_acyc⟩

/-- **Global flatness from local vertex-link flatness on genus-0 surface embeddings**:
for any strong, consistently oriented, simple-dual closed 2-cell surface embedding `Φ` with
`Φ.eulerChar = 2` and any group `H`, an `H`-connection `Υ` on `Φ.dualGraph` whose holonomy around
every primal vertex link equals `1` is globally flat (`IsFlatConnection Φ.dualGraph Υ`). -/
theorem isFlatConnection_of_forall_vertexLink_holonomy_eq_one
    {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {H : Type*} [Group H] {Υ : Φ.dualGraph.Dart → H}
    (hΥ : IsGraphConnection Φ.dualGraph Υ)
    (hloc : ∀ v : V, walkHolonomy Υ (Φ.vertexLinkDualWalk hstr ho hsd v) = 1) :
    IsFlatConnection Φ.dualGraph Υ := by
  classical
  have _ : Finite V := Φ.finite_vertex
  obtain ⟨T, hT_le, hT_acyc, hT_reach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hDcompl_tree := Φ.dualComplGraph_isTree hstr ho hχ hsd hT_le hT_acyc hT_reach
  obtain ⟨g, hg⟩ :=
    exists_gaugeTransform_eq_one_on_tree (Φ.dualComplGraph_le hstr ho hsd T) hDcompl_tree hΥ
  let Υ' : Φ.dualGraph.Dart → H := gaugeTransform g Υ
  have hΥ'_conn : IsGraphConnection Φ.dualGraph Υ' := isGraphConnection_gaugeTransform hΥ g
  have hΥ'_eq_one : ∀ e : Φ.dualGraph.Dart, Υ' e = 1 := by
    by_contra hbad; push Not at hbad
    let Pbad : G.Dart → Prop := fun d ↦ Υ' ((Φ.dualDartEquiv hstr ho hsd).symm d) ≠ 1
    have hPbad_symm : ∀ d : G.Dart, Pbad d.symm ↔ Pbad d := fun d ↦ by
      dsimp only [Pbad]
      rw [Φ.dualDartEquiv_symm_map_symm, hΥ'_conn, ne_eq, inv_eq_one]
    have hPbad_sub : ∀ d : G.Dart, Pbad d → d.edge ∈ T.edgeSet := fun d hd ↦ by
      by_contra hnotT
      let e := (Φ.dualDartEquiv hstr ho hsd).symm d
      have hadj : (Φ.dualComplGraph hstr ho hsd T).Adj e.fst e.snd := ⟨e.adj, by
        have heq : Φ.dualDartEquiv hstr ho hsd ⟨(e.fst, e.snd), e.adj⟩ = d :=
          (Φ.dualDartEquiv hstr ho hsd).apply_symm_apply d
        rwa [heq]⟩
      exact hd (hg e hadj)
    have hPbad_ne : ∃ d : G.Dart, Pbad d := by
      obtain ⟨e, he⟩ := hbad; exact ⟨Φ.dualDartEquiv hstr ho hsd e, by simpa [Pbad] using he⟩
    obtain ⟨v, d₀, hd₀_fst, hd₀_bad, hd₀_uniq⟩ :=
      exists_unique_leaf_dart_of_subforest hT_le hT_acyc Pbad hPbad_symm hPbad_sub hPbad_ne
    obtain ⟨m₀, hm₀⟩ := (Φ.vertexLinkDart_bijective ho v).2 ⟨d₀, hd₀_fst⟩
    have hm₀_val : Φ.vertexLinkDart ho v m₀ = d₀ := congrArg Subtype.val hm₀
    have hhol := (walkHolonomy_gaugeTransform_closed_eq_one_iff g Υ _).mpr (hloc v)
    rw [walkHolonomy_eq_prod_map_darts, Φ.darts_vertexLinkDualWalk, List.map_ofFn] at hhol
    have hprod := list_ofFn_prod_eq_of_forall_ne_eq_one
      (fun m : Fin (Φ.linkLen v) ↦
        Υ' ((Φ.dualDartEquiv hstr ho hsd).symm (Φ.vertexLinkDart ho v m))) m₀ fun m hm ↦ by
        by_contra hne1
        exact hm ((Φ.vertexLinkDart_bijective ho v).1
          (Subtype.ext ((hd₀_uniq _ (Φ.vertexLinkDart_fst ho v m) hne1).trans hm₀_val.symm)))
    change (List.ofFn fun m : Fin (Φ.linkLen v) ↦
      Υ' ((Φ.dualDartEquiv hstr ho hsd).symm (Φ.vertexLinkDart ho v m))).prod = 1 at hhol
    rw [hprod, hm₀_val] at hhol; exact hd₀_bad hhol
  refine (isFlatConnection_gaugeTransform_iff g Υ).mp ⟨hΥ'_conn, fun p ↦ ?_⟩
  rw [walkHolonomy_eq_prod_map_darts]
  exact List.prod_eq_one fun x hx ↦ by obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx; exact hΥ'_eq_one e

/-- **Global flatness for oriented planar triangulations on at least `4` vertices**: every
`H`-connection on `Φ.dualGraph` with trivial holonomy around every primal vertex link is globally
flat. -/
theorem IsOrientedPlanarTriangulation.isFlatConnection_of_four_le_card
    {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
    (htri : Φ.IsOrientedPlanarTriangulation) (hcard : 4 ≤ Nat.card V)
    {H : Type*} [Group H] {Υ : Φ.dualGraph.Dart → H}
    (hΥ : IsGraphConnection Φ.dualGraph Υ)
    (hloc : ∀ v : V, walkHolonomy Υ (Φ.vertexLinkDualWalk
      (Φ.isTriangulation_iff.mp (Φ.isOrientedPlanarTriangulation_iff.mp htri).1).1
      (Φ.isOrientedPlanarTriangulation_iff.mp htri).2.1
      (Φ.isSimpleDual_of_four_le_card
        (Φ.isOrientedPlanarTriangulation_iff.mp htri).1 hcard) v) = 1) :
    IsFlatConnection Φ.dualGraph Υ := by
  obtain ⟨ht, ho, hχ⟩ := Φ.isOrientedPlanarTriangulation_iff.mp htri
  exact Φ.isFlatConnection_of_forall_vertexLink_holonomy_eq_one
    (Φ.isTriangulation_iff.mp ht).1 ho hχ
    (Φ.isSimpleDual_of_four_le_card ht hcard) hΥ hloc

end SurfaceEmbedding

end GlobalFlatness

section ConcreteWitnesses

/-- Positive and negative connection witnesses on $K_4$: an oriented planar triangulation of
$K_4$ with simple dual graph admitting a non-constant flat `ℤˣ`-connection (certified via
vertex-link flatness), a non-flat `ℤˣ`-connection, and a dart map failing `IsGraphConnection`. -/
theorem exists_k4_orientedPlanarTriangulation_connection_witnesses :
    ∃ Φ : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0},
      Φ.IsOrientedPlanarTriangulation ∧ Φ.IsSimpleDual ∧
      (∃ Υ : Φ.dualGraph.Dart → ℤˣ, (∃ d, Υ d ≠ 1) ∧ IsFlatConnection Φ.dualGraph Υ) ∧
      (∃ Υ : Φ.dualGraph.Dart → ℤˣ,
        IsGraphConnection Φ.dualGraph Υ ∧ ¬ IsFlatConnection Φ.dualGraph Υ) ∧
      (∃ Υ : Φ.dualGraph.Dart → ℤˣ, ¬ IsGraphConnection Φ.dualGraph Υ) := by
  let mkD (a b : Fin 4) (h : a ≠ b) : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(a, b), h⟩
  let sideFn : Fin 4 → Fin 3 → (⊤ : SimpleGraph (Fin 4)).Dart
    | 0, 0 => mkD 1 2 (by decide) | 0, 1 => mkD 2 3 (by decide) | 0, 2 => mkD 3 1 (by decide)
    | 1, 0 => mkD 0 3 (by decide) | 1, 1 => mkD 3 2 (by decide) | 1, 2 => mkD 2 0 (by decide)
    | 2, 0 => mkD 0 1 (by decide) | 2, 1 => mkD 1 3 (by decide) | 2, 2 => mkD 3 0 (by decide)
    | 3, 0 => mkD 0 2 (by decide) | 3, 1 => mkD 2 1 (by decide) | 3, 2 => mkD 1 0 (by decide)
  let C : PolygonalComplex.{0, 0, 0} :=
    { graph := (⊤ : SimpleGraph (Fin 4)).toSerreGraph, Face := Fin 4, sides := fun _ ↦ 3,
      sides_pos := fun _ ↦ by decide, side := sideFn,
      tgt_side := fun f k ↦ by fin_cases f <;> fin_cases k <;> rfl }
  have hbij : Function.Bijective C.outgoing := by
    let mk (a : Fin 4) (b : Fin 3) : C.Corner := ⟨a, b⟩
    let inv : (⊤ : SimpleGraph (Fin 4)).Dart → C.Corner
      | ⟨(1, 2), _⟩ => mk 0 0 | ⟨(2, 3), _⟩ => mk 0 1 | ⟨(3, 1), _⟩ => mk 0 2
      | ⟨(0, 3), _⟩ => mk 1 0 | ⟨(3, 2), _⟩ => mk 1 1 | ⟨(2, 0), _⟩ => mk 1 2
      | ⟨(0, 1), _⟩ => mk 2 0 | ⟨(1, 3), _⟩ => mk 2 1 | ⟨(3, 0), _⟩ => mk 2 2
      | ⟨(0, 2), _⟩ => mk 3 0 | ⟨(2, 1), _⟩ => mk 3 1 | ⟨(1, 0), _⟩ => mk 3 2
      | ⟨(0, 0), h⟩ | ⟨(1, 1), h⟩ | ⟨(2, 2), h⟩ | ⟨(3, 3), h⟩ => (h rfl).elim
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · rintro ⟨(f : Fin 4), (k : Fin 3)⟩; rw [C.outgoing_def]
      match f, k with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
    · rintro ⟨⟨(u : Fin 4), (w : Fin 4)⟩, hne⟩; rw [C.outgoing_def]
      match u, w with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hne rfl).elim
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => rfl
  have _ : Finite C.Face := inferInstanceAs (Finite (Fin 4))
  have _ : Finite C.Corner := inferInstance
  have hsc : ∀ e : C.graph.E, C.sideCount e = 1 := fun e ↦ by
    rw [C.sideCount_def]; obtain ⟨c, hc⟩ := hbij.2 e
    have _ : Unique {x : C.Corner // C.outgoing x = e} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (hbij.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  let Φ : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0} :=
    { Face := Fin 4, sides := fun _ ↦ 3, sides_pos := fun _ ↦ by decide, side := sideFn,
      tgt_side := fun f k ↦ by fin_cases f <;> fin_cases k <;> rfl,
      connected := completeGraphFin4SurfaceEmbedding.connected,
      hasSurfaceLink := fun v ↦ by
        let v' : C.graph.V := v; change C.HasSurfaceLink v'; rw [C.hasSurfaceLink_iff]
        refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
          rw [C.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc]⟩
        have step {x : Fin 4} {a b : (C.vertexLink x).V} (f : Fin 4) (k : Fin 3)
            (hc : (sideFn f k).fst = x) (ha : a.1 = sideFn f k)
            (hb : b.1 = (sideFn f ((finRotate 3).symm k)).symm) :
            Nonempty ((C.vertexLink x).Path a b) :=
          C.nonempty_vertexLink_path ⟨⟨f, k⟩, (C.src_outgoing ⟨f, k⟩).symm.trans
            ((congrArg C.graph.src (C.outgoing_def ⟨f, k⟩)).trans hc)⟩
            (ha.trans (C.outgoing_def ⟨f, k⟩).symm)
            (hb.trans (congrArg C.graph.rev (C.incoming_def ⟨f, k⟩).symm))
        have mkC (x : Fin 4) (a : (C.vertexLink x).V)
            (h : ∀ b, Nonempty ((C.vertexLink x).Path a b)) : (C.vertexLink x).Connected :=
          (C.vertexLink x).connected_iff.mpr
            ⟨⟨a⟩, (C.vertexLink x).preconnected_of_forall_nonempty_path a h⟩
        have rp {x : Fin 4} (a : (C.vertexLink x).V) : Nonempty ((C.vertexLink x).Path a a) :=
          ⟨@Quiver.Path.nil _ (C.vertexLink x).toQuiver a⟩
        let vf : Fin 4 := v'; change (C.vertexLink vf).Connected
        match vf with
        | 0 => refine mkC 0 ⟨mkD 0 1 (by decide), rfl⟩ fun ⟨⟨⟨u, w⟩, hne⟩, hu⟩ ↦ ?_
               have : u = 0 := hu; subst this; match w with
               | 0 => exact (hne rfl).elim | 1 => exact rp _ | 3 => exact step 2 0 rfl rfl rfl
               | 2 => exact ⟨(step (b := ⟨mkD 0 3 (by decide), rfl⟩) 2 0 rfl rfl rfl).some.comp
                   (step 1 0 rfl rfl rfl).some⟩
        | 1 => refine mkC 1 ⟨mkD 1 2 (by decide), rfl⟩ fun ⟨⟨⟨u, w⟩, hne⟩, hu⟩ ↦ ?_
               have : u = 1 := hu; subst this; match w with
               | 1 => exact (hne rfl).elim | 2 => exact rp _ | 3 => exact step 0 0 rfl rfl rfl
               | 0 => exact ⟨(step (b := ⟨mkD 1 3 (by decide), rfl⟩) 0 0 rfl rfl rfl).some.comp
                   (step 2 1 rfl rfl rfl).some⟩
        | 2 => refine mkC 2 ⟨mkD 2 3 (by decide), rfl⟩ fun ⟨⟨⟨u, w⟩, hne⟩, hu⟩ ↦ ?_
               have : u = 2 := hu; subst this; match w with
               | 1 => exact step 0 1 rfl rfl rfl | 2 => exact (hne rfl).elim | 3 => exact rp _
               | 0 => exact ⟨(step (b := ⟨mkD 2 1 (by decide), rfl⟩) 0 1 rfl rfl rfl).some.comp
                   (step 3 1 rfl rfl rfl).some⟩
        | 3 => refine mkC 3 ⟨mkD 3 1 (by decide), rfl⟩ fun ⟨⟨⟨u, w⟩, hne⟩, hu⟩ ↦ ?_
               have : u = 3 := hu; subst this; match w with
               | 1 => exact rp _ | 2 => exact step 0 2 rfl rfl rfl | 3 => exact (hne rfl).elim
               | 0 => exact ⟨(step (b := ⟨mkD 3 2 (by decide), rfl⟩) 0 2 rfl rfl rfl).some.comp
                   (step 1 1 rfl rfl rfl).some⟩
      isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun e ↦ by
        let e' : C.graph.E := e; change C.linkDegree e' = 2
        rw [C.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc] }
  have htri : Φ.IsTriangulation := Φ.isTriangulation_iff.mpr
    ⟨Φ.isStrong_iff.mpr fun (f : Fin 4) ↦ ⟨le_rfl, fun (i j : Fin 3) hij ↦ by
      have h : (sideFn f i).fst = (sideFn f j).fst := hij
      fin_cases f <;> fin_cases i <;> fin_cases j <;> first | rfl | cases h⟩, fun _ ↦ rfl⟩
  have hco : Φ.IsConsistentOrientation := Φ.isConsistentOrientation_iff.mpr <| by
    rintro ⟨(f₁ : Fin 4), (k₁ : Fin 3)⟩ ⟨(f₂ : Fin 4), (k₂ : Fin 3)⟩ hne hgeom
    let e₁ : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E := Φ.toSurfaceModel.outgoing ⟨f₁, k₁⟩
    let e₂ : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E := Φ.toSurfaceModel.outgoing ⟨f₂, k₂⟩
    have hg : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toGeomEdge e₁ =
        (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toGeomEdge e₂ := hgeom
    rcases (SerreGraph.toGeomEdge_eq_toGeomEdge_iff _).mp hg with heq | hrev
    · have h1 : (e₁ : (⊤ : SimpleGraph (Fin 4)).Dart) = sideFn f₁ k₁ :=
        Φ.toSurfaceModel.outgoing_def _
      have h2 : (e₂ : (⊤ : SimpleGraph (Fin 4)).Dart) = sideFn f₂ k₂ :=
        Φ.toSurfaceModel.outgoing_def _
      have hc : C.outgoing ⟨f₁, k₁⟩ = C.outgoing ⟨f₂, k₂⟩ := by
        rw [C.outgoing_def, C.outgoing_def]
        exact h1.symm.trans (heq.symm.trans h2)
      exact (hne (hbij.1 hc)).elim
    · exact hrev
  have hχ : Φ.eulerChar = 2 := by
    rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
    have hV : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V = 4 := Nat.card_fin 4
    have hF : Nat.card Φ.Face = 4 := Nat.card_fin 4
    have hE : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge = 6 := by
      rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet, ← SimpleGraph.coe_edgeFinset,
        Set.ncard_coe_finset]; decide
    change (Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V : ℤ) -
      Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge + Nat.card Φ.Face = 2
    rw [hV, hE, hF]; decide
  have hopt : Φ.IsOrientedPlanarTriangulation :=
    Φ.isOrientedPlanarTriangulation_iff.mpr ⟨htri, hco, hχ⟩
  have hsd : Φ.IsSimpleDual := Φ.isSimpleDual_of_four_le_card htri (by rw [Nat.card_fin])
  have mkAdj : ∀ (a b : Fin 4) (ka kb : Fin 3), a ≠ b →
      (sideFn a ka).edge = (sideFn b kb).edge → Φ.dualGraph.Adj a b := fun a b ka kb hne he ↦
    (Φ.dualGraph_adj_iff).mpr ⟨hne, ⟨a, ka⟩, ⟨b, kb⟩, rfl, rfl, by
      let e₁ : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E := Φ.toSurfaceModel.outgoing ⟨a, ka⟩
      let e₂ : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E := Φ.toSurfaceModel.outgoing ⟨b, kb⟩
      change (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toGeomEdge e₁ =
        (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toGeomEdge e₂
      rw [SerreGraph.toGeomEdge_eq_toGeomEdge_iff]
      have h1 : (e₁ : (⊤ : SimpleGraph (Fin 4)).Dart) = sideFn a ka :=
        Φ.toSurfaceModel.outgoing_def _
      have h2 : (e₂ : (⊤ : SimpleGraph (Fin 4)).Dart) = sideFn b kb :=
        Φ.toSurfaceModel.outgoing_def _
      have hside : ((sideFn a ka : (⊤ : SimpleGraph (Fin 4)).Dart).fst =
          (sideFn b kb).fst ∧ (sideFn a ka).snd = (sideFn b kb).snd) ∨
          ((sideFn a ka).fst = (sideFn b kb).snd ∧ (sideFn a ka).snd = (sideFn b kb).fst) :=
        Sym2.eq_iff.mp he
      rcases hside with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · left; exact Dart.ext _ _ (by rw [h2, h1]; exact Prod.ext ha1.symm ha2.symm)
      · right; exact Dart.ext _ _ (by rw [h2, h1]; exact Prod.ext ha2.symm ha1.symm)⟩
  let f0 : Φ.Face := (0 : Fin 4); let f1 : Φ.Face := (1 : Fin 4); let f2 : Φ.Face := (2 : Fin 4)
  have h01ne : f0 ≠ f1 := by change (0 : Fin 4) ≠ 1; decide
  have h12ne : f1 ≠ f2 := by change (1 : Fin 4) ≠ 2; decide
  have h20ne : f2 ≠ f0 := by change (2 : Fin 4) ≠ 0; decide
  have h01 : Φ.dualGraph.Adj f0 f1 := mkAdj 0 1 1 1 h01ne (by decide)
  have h12 : Φ.dualGraph.Adj f1 f2 := mkAdj 1 2 0 2 h12ne (by decide)
  have h20 : Φ.dualGraph.Adj f2 f0 := mkAdj 2 0 1 2 h20ne (by decide)
  classical
  let g : Φ.Face → ℤˣ := fun f ↦ if f = f0 then -1 else 1
  let Υ₀ : Φ.dualGraph.Dart → ℤˣ := gaugeTransform g (fun _ ↦ 1)
  have hΥ₀_flat : IsFlatConnection Φ.dualGraph Υ₀ :=
    hopt.isFlatConnection_of_four_le_card (by rw [Nat.card_fin])
      (isGraphConnection_gaugeTransform (fun _ ↦ by simp) g) fun v ↦ by
        rw [walkHolonomy_gaugeTransform_closed_eq_one_iff, walkHolonomy_eq_prod_map_darts]
        exact List.prod_eq_one fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  let Υ₁ : Φ.dualGraph.Dart → ℤˣ := fun d ↦
    if (d.fst = f0 ∧ d.snd = f1) ∨ (d.fst = f1 ∧ d.snd = f0) then -1 else 1
  let Υ₂ : Φ.dualGraph.Dart → ℤˣ := fun d ↦ if d.fst = f0 ∧ d.snd = f1 then -1 else 1
  refine ⟨Φ, hopt, hsd, ⟨Υ₀, ⟨⟨(f0, f1), h01⟩, by simp [Υ₀, g, h01ne.symm]⟩, hΥ₀_flat⟩,
    ⟨Υ₁, fun d ↦ ?_, fun hfl ↦ ?_⟩, ⟨Υ₂, fun hcn ↦ ?_⟩⟩
  · dsimp only [Υ₁]
    have hiff : ((d.symm.fst = f0 ∧ d.symm.snd = f1) ∨ (d.symm.fst = f1 ∧ d.symm.snd = f0)) ↔
        ((d.fst = f0 ∧ d.snd = f1) ∨ (d.fst = f1 ∧ d.snd = f0)) := by
      change ((d.snd = f0 ∧ d.fst = f1) ∨ (d.snd = f1 ∧ d.fst = f0)) ↔ _; tauto
    by_cases h : (d.fst = f0 ∧ d.snd = f1) ∨ (d.fst = f1 ∧ d.snd = f0)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; rfl
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; rfl
  · have h1 := hfl.2 (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil)))
    simp [Υ₁, h01ne, h20ne, h01ne.symm, h12ne.symm] at h1
  · have h := hcn ⟨(f0, f1), h01⟩; simp [Υ₂, h01ne.symm] at h

end ConcreteWitnesses

end SimpleGraph
