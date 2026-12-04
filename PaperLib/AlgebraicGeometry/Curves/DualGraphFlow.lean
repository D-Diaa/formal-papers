/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.DualGraphBridge
public import PaperLib.AlgebraicGeometry.Moduli.StableCurve

import Mathlib.Tactic.Abel
import TauCeti.Data.Fin.Rev

/-!
# Abelian-Group Flows, Divisor Maps, and Edge-Contraction Lifting on Dual Graphs

Develops `A`-valued divisors, `A`-flows (`Flow G A`), Kirchhoff homology `Flow.kerDiv G A`,
smoothing pushforwards, half-edge isomorphisms (`HalfEdgeIso G H`), and `HalfEdgeAut G` actions on
`TauCeti.DualGraph`. Oriented half-edges are `(e, i) : G.Edge × Fin 2` with opposite orientation
`(e, i.rev)`, source `G.endpoint e i`, and target `G.endpoint e i.rev`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.DualGraph.divDegOf`, `TauCeti.DualGraph.divDegOfHom`,
  `TauCeti.DualGraph.smoothingVertexFactor`, `TauCeti.DualGraph.smoothingDivisorPushforward`:
  `A`-valued divisors, total degree, and smoothing divisor pushforward.
* `TauCeti.DualGraph.Flow`, `TauCeti.DualGraph.Flow.map`, `TauCeti.DualGraph.Flow.div`,
  `TauCeti.DualGraph.Flow.divHom`, `TauCeti.DualGraph.Flow.kerDiv`: `A`-flows, the flow
  divergence map, and Kirchhoff cycle homology $H_1(G, A) = \ker(\mathrm{div})$.
* `TauCeti.DualGraph.Flow.smoothingPushforward`,
  `TauCeti.DualGraph.Flow.smoothingPushforwardHom`,
  `TauCeti.DualGraph.Flow.smoothingPushforwardKerDiv`: edge-contraction flow pushforwards.
* `TauCeti.DualGraph.HalfEdgeIso`, `TauCeti.DualGraph.HalfEdgeIso.mapFlow`,
  `TauCeti.DualGraph.HalfEdgeAut.instDistribMulActionFlow`: half-edge isomorphisms, flow
  transport, and the distributive action of `HalfEdgeAut G` on `Flow G A`.

## Main results

* `TauCeti.DualGraph.divDegOf_smoothingDivisorPushforward`,
  `TauCeti.DualGraph.smoothingDivisorPushforward_surjective`,
  `TauCeti.DualGraph.sum_smoothingDivisorPushforward_of_subset`: degree preservation, surjectivity,
  and functoriality of smoothing divisor pushforward.
* `TauCeti.DualGraph.Flow.equivFunOfOrientation`, `TauCeti.DualGraph.Flow.card_flow`,
  `TauCeti.DualGraph.Flow.divDegOf_div`, `TauCeti.DualGraph.Flow.sum_div_eq_sum_cut`,
  `TauCeti.DualGraph.Flow.apply_zero_eq_sum_div_of_isBridge`,
  `TauCeti.DualGraph.Flow.apply_eq_zero_of_isBridge_of_mem_kerDiv`: orientation trivialization,
  degree-zero divergence, cut-flow conservation, and bridge vanishing of Kirchhoff flows.
* `TauCeti.DualGraph.firstBetti_eq_zero_iff_forall_isBridge`,
  `TauCeti.DualGraph.firstBetti_smoothing_loopFinset_eq_zero_iff`,
  `TauCeti.DualGraph.Flow.eq_of_div_eq_of_not_isLoop`,
  `TauCeti.DualGraph.firstBetti_eq_firstBetti_smoothing_add_sum`,
  `TauCeti.DualGraph.firstBetti_smoothing_eq_iff`: tree/tree-like characterizations and Betti number
  decomposition under edge smoothing.
* `TauCeti.DualGraph.Flow.div_smoothingPushforward`, `TauCeti.DualGraph.Flow.exists_flow_div_eq`,
  `TauCeti.DualGraph.Flow.nonempty_kerDiv_addEquiv_fun`, `TauCeti.DualGraph.Flow.card_kerDiv`,
  `TauCeti.DualGraph.Flow.card_fiber_div_eq`,
  `TauCeti.DualGraph.Flow.surjective_smoothingPushforward_fiber`,
  `TauCeti.DualGraph.Flow.bijective_smoothingPushforward_fiber_of_firstBetti_eq`,
  `TauCeti.DualGraph.Flow.surjective_smoothingPushforwardKerDiv`,
  `TauCeti.DualGraph.Flow.bijective_smoothingPushforwardKerDiv_of_firstBetti_eq`: surjectivity onto
  degree-zero divisors, homology rank isomorphism $H_1(G, A) \simeq A^{b_1(G)}$, fiber cardinality,
  and edge-contraction lifting.
* `TauCeti.DualGraph.HalfEdgeIso.surjective_toIso`, `TauCeti.DualGraph.HalfEdgeIso.div_mapFlow`:
  lifting graph isomorphisms to half-edge isomorphisms and divisor equivariance.

## References

* M. H. Baker and S. Norine, *Riemann–Roch and Abel–Jacobi theory on a finite graph*,
  Adv. Math. 215 (2007), no. 2, 766–788, `doi:10.1016/j.aim.2007.04.012`.
* N. L. Biggs, *Chip-firing and the critical group of a graph*,
  J. Algebraic Combin. 9 (1999), no. 1, 25–45, `doi:10.1023/A:1018611014097`.
* R. Cori and D. Rossin, *On the sandpile group of dual graphs*,
  European J. Combin. 21 (2000), no. 4, 447–459, `doi:10.1006/eujc.1999.0366`.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris,
  *Geometry of Algebraic Curves: Volume I*, Springer-Verlag, New York, 1985,
  `doi:10.1007/978-1-4757-5323-3`.
-/

public section
namespace TauCeti
namespace DualGraph
open Finset
universe u u' u'' v w

private lemma sum_fiber_mem {α β M : Type*} [Fintype α] [DecidableEq β] [AddCommMonoid M]
    (g : α → β) (t : Finset β) (f : α → M) :
    (∑ b ∈ t, ∑ a with g a = b, f a) = ∑ a with g a ∈ t, f a := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases ha : g a ∈ t <;> simp [ha, sum_ite_eq]

/-! ### 1. Abelian-group divisors and smoothing pushforward -/

section AbelianDivisors
variable {V : Type*} [Fintype V]

/-- Total degree $\deg(D) = \sum_{v \in V} D(v) \in A$ of an `A`-valued divisor `D : V → A`. -/
@[expose] def divDegOf {A : Type*} [AddCommMonoid A] (D : V → A) : A := ∑ v, D v

lemma divDegOf_def {A : Type*} [AddCommMonoid A] (D : V → A) : divDegOf D = ∑ v, D v := rfl

@[simp, grind =] lemma divDegOf_zero {A : Type*} [AddCommMonoid A] :
    divDegOf (0 : V → A) = 0 := by simp [divDegOf]

@[simp, grind =] lemma divDegOf_add {A : Type*} [AddCommMonoid A] (D₁ D₂ : V → A) :
    divDegOf (D₁ + D₂) = divDegOf D₁ + divDegOf D₂ := by simp [divDegOf, sum_add_distrib]

@[simp, grind =] lemma divDegOf_nsmul {A : Type*} [AddCommMonoid A] (n : ℕ) (D : V → A) :
    divDegOf (n • D) = n • divDegOf D := by simp [divDegOf, smul_sum]

@[simp, grind =] lemma divDegOf_single {A : Type*} [AddCommMonoid A] [DecidableEq V]
    (v : V) (a : A) : divDegOf (Pi.single v a) = a := by simp [divDegOf]

@[simp, grind =] lemma divDegOf_neg {A : Type*} [AddCommGroup A] (D : V → A) :
    divDegOf (-D) = -divDegOf D := by simp [divDegOf, sum_neg_distrib]

@[simp, grind =] lemma divDegOf_sub {A : Type*} [AddCommGroup A] (D₁ D₂ : V → A) :
    divDegOf (D₁ - D₂) = divDegOf D₁ - divDegOf D₂ := by simp [divDegOf, sum_sub_distrib]

@[simp, grind =] lemma divDegOf_zsmul {A : Type*} [AddCommGroup A] (n : ℤ) (D : V → A) :
    divDegOf (n • D) = n • divDegOf D := by simp [divDegOf, smul_sum]

lemma divDegOf_eq_divDeg (D : V → ℤ) : divDegOf D = divDeg D := rfl

end AbelianDivisors

/-- Total `A`-divisor degree bundled as an additive monoid homomorphism `(V → A) →+ A`. -/
@[expose] def divDegOfHom (V : Type*) [Fintype V] (A : Type*) [AddCommMonoid A] :
    (V → A) →+ A :=
  ⟨⟨divDegOf, divDegOf_zero⟩, divDegOf_add⟩

@[simp, grind =] lemma divDegOfHom_apply {V : Type*} [Fintype V] (A : Type*) [AddCommMonoid A]
    (D : V → A) : divDegOfHom V A D = divDegOf D := rfl

section DivisorPushforward
variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Canonical quotient map `(G.smoothing S₁).Vertex → (G.smoothing S₂).Vertex` for `S₁ ⊆ S₂`. -/
@[expose] def smoothingVertexFactor {S₁ S₂ : Finset G.Edge} (h : S₁ ⊆ S₂) :
    (G.smoothing S₁).Vertex → (G.smoothing S₂).Vertex :=
  G.smoothingVertexLift (G.smoothingVertex S₂) fun _ he ↦ G.smoothingVertex_endpoint S₂ (h he) 0 1

@[simp, grind =] lemma smoothingVertexFactor_smoothingVertex {S₁ S₂ : Finset G.Edge}
    (h : S₁ ⊆ S₂) (v : G.Vertex) :
    G.smoothingVertexFactor h (G.smoothingVertex S₁ v) = G.smoothingVertex S₂ v :=
  smoothingVertexLift_smoothingVertex _ _ v

/-- Smoothing divisor pushforward $(\pi_S)_* : (V(G) \to A) \to_+ (V(G/S) \to A)$. -/
@[expose] noncomputable def smoothingDivisorPushforward {A : Type w} [AddCommMonoid A]
    (S : Finset G.Edge) : (G.Vertex → A) →+ ((G.smoothing S).Vertex → A) :=
  ⟨⟨fun D x ↦ ∑ v with G.smoothingVertex S v = x, D v, by ext x; simp⟩,
    fun _ _ ↦ by ext x; simp [sum_add_distrib]⟩

lemma smoothingDivisorPushforward_def {A : Type w} [AddCommMonoid A] (S : Finset G.Edge)
    (D : G.Vertex → A) :
    G.smoothingDivisorPushforward S D = fun x ↦ ∑ v with G.smoothingVertex S v = x, D v := rfl

@[simp, grind =] lemma smoothingDivisorPushforward_apply {A : Type w} [AddCommMonoid A]
    (S : Finset G.Edge) (D : G.Vertex → A) (x : (G.smoothing S).Vertex) :
    G.smoothingDivisorPushforward S D x = ∑ v with G.smoothingVertex S v = x, D v := rfl

/-- Smoothing divisor pushforward preserves total `A`-divisor degree. -/
@[simp, grind =] theorem divDegOf_smoothingDivisorPushforward {A : Type w} [AddCommMonoid A]
    (S : Finset G.Edge) (D : G.Vertex → A) :
    divDegOf (G.smoothingDivisorPushforward S D) = divDegOf D :=
  (sum_congr rfl fun x _ ↦ G.smoothingDivisorPushforward_apply S D x).trans
    (sum_fiberwise (s := univ) (g := G.smoothingVertex S) (f := D))

@[simp, grind =] lemma smoothingDivisorPushforward_single {A : Type w} [AddCommMonoid A]
    (S : Finset G.Edge) (v : G.Vertex) (a : A) :
    G.smoothingDivisorPushforward S (Pi.single v a) = Pi.single (G.smoothingVertex S v) a := by
  ext x
  rw [G.smoothingDivisorPushforward_apply, sum_filter,
    sum_eq_single v (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]) (by simp)]
  by_cases hx : G.smoothingVertex S v = x <;> simp [hx, Ne.symm]

/-- Smoothing divisor pushforward is surjective for every `AddCommMonoid A`. -/
theorem smoothingDivisorPushforward_surjective {A : Type w} [AddCommMonoid A]
    (S : Finset G.Edge) : Function.Surjective (G.smoothingDivisorPushforward (A := A) S) := by
  intro E
  refine ⟨∑ x, Pi.single (G.smoothingVertex_surjective S x).choose (E x), ?_⟩
  rw [map_sum]
  ext y
  rw [Finset.sum_apply, sum_eq_single y (fun x _ hxy ↦ by
    rw [G.smoothingDivisorPushforward_single, (G.smoothingVertex_surjective S x).choose_spec,
      Pi.single_eq_of_ne (Ne.symm hxy)]) (by simp)]
  rw [G.smoothingDivisorPushforward_single, (G.smoothingVertex_surjective S y).choose_spec,
    Pi.single_eq_same]

lemma smoothingDivisorPushforward_eq_smoothingPushforward (S : Finset G.Edge)
    (D : G.Vertex → ℤ) : G.smoothingDivisorPushforward S D = G.smoothingPushforward S D := rfl

/-- Composition of smoothing divisor pushforwards along an inclusion `S₁ ⊆ S₂`. -/
theorem sum_smoothingDivisorPushforward_of_subset {A : Type w} [AddCommMonoid A]
    {S₁ S₂ : Finset G.Edge} (h : S₁ ⊆ S₂) (D : G.Vertex → A) (y : (G.smoothing S₂).Vertex) :
    (∑ x with G.smoothingVertexFactor h x = y, G.smoothingDivisorPushforward S₁ D x) =
      G.smoothingDivisorPushforward S₂ D y := by
  simp only [G.smoothingDivisorPushforward_apply]
  rw [sum_fiber_mem (G.smoothingVertex S₁) (univ.filter fun x ↦ G.smoothingVertexFactor h x = y) D]
  exact sum_congr (by ext v; simp [G.smoothingVertexFactor_smoothingVertex h]) fun _ _ ↦ rfl

end DivisorPushforward

/-! ### 2. Abelian-group flows on dual graphs -/

/-- An `A`-flow on `G` assigns `φ (e, i) : A` to each oriented half-edge `(e, i) : G.Edge × Fin 2`
(source `G.endpoint e i`, target `G.endpoint e i.rev`) with `φ (e, i) + φ (e, i.rev) = 0`. -/
structure Flow {ι : Type v} (G : DualGraph.{u, v} ι) (A : Type w) [AddCommGroup A] where
  /-- The underlying function on oriented half-edges `G.Edge × Fin 2`. -/
  toFun : G.Edge × Fin 2 → A
  /-- Antisymmetry under reversing the orientation of a half-edge. -/
  add_rev' (e : G.Edge) (i : Fin 2) : toFun (e, i) + toFun (e, i.rev) = 0

namespace Flow
section Basic
variable {ι : Type v} {G : DualGraph.{u, v} ι} {A : Type w} [AddCommGroup A]

/-- Coercion from `Flow G A` to functions `G.Edge × Fin 2 → A`. -/
instance instFunLike : FunLike (Flow G A) (G.Edge × Fin 2) A where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[simp] lemma coe_mk (f : G.Edge × Fin 2 → A) (hf : ∀ e i, f (e, i) + f (e, i.rev) = 0)
    (p : G.Edge × Fin 2) : (⟨f, hf⟩ : Flow G A) p = f p := rfl

/-- Two `A`-flows are equal iff they agree on every oriented half-edge. -/
@[ext] theorem ext {φ ψ : Flow G A} (h : ∀ p : G.Edge × Fin 2, φ p = ψ p) : φ = ψ :=
  DFunLike.ext φ ψ h

lemma add_rev (φ : Flow G A) (e : G.Edge) (i : Fin 2) : φ (e, i) + φ (e, i.rev) = 0 :=
  φ.add_rev' e i

@[simp, grind =] lemma apply_rev (φ : Flow G A) (e : G.Edge) (i : Fin 2) :
    φ (e, i.rev) = -φ (e, i) := eq_neg_of_add_eq_zero_right (φ.add_rev e i)

/-- Zero `A`-flow on `G`. -/
instance instZero : Zero (Flow G A) := ⟨⟨0, fun _ _ ↦ add_zero 0⟩⟩

/-- Pointwise addition of `A`-flows on `G`. -/
instance instAdd : Add (Flow G A) := ⟨fun φ ψ ↦ ⟨fun p ↦ φ p + ψ p,
  fun e i ↦ by rw [add_add_add_comm, φ.add_rev, ψ.add_rev, add_zero]⟩⟩

/-- Pointwise negation of an `A`-flow on `G`. -/
instance instNeg : Neg (Flow G A) :=
  ⟨fun φ ↦ ⟨fun p ↦ -φ p, fun e i ↦ by rw [← neg_add, φ.add_rev, neg_zero]⟩⟩

/-- Pointwise subtraction of `A`-flows on `G`. -/
instance instSub : Sub (Flow G A) := ⟨fun φ ψ ↦ ⟨fun p ↦ φ p - ψ p,
  fun e i ↦ by rw [sub_add_sub_comm, φ.add_rev, ψ.add_rev, sub_zero]⟩⟩

/-- Pointwise `ℕ`-scalar multiplication on `Flow G A`. -/
instance instSMulNat : SMul ℕ (Flow G A) :=
  ⟨fun n φ ↦ ⟨fun p ↦ n • φ p, fun e i ↦ by rw [← smul_add, φ.add_rev, smul_zero]⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `Flow G A`. -/
instance instSMulInt : SMul ℤ (Flow G A) :=
  ⟨fun n φ ↦ ⟨fun p ↦ n • φ p, fun e i ↦ by rw [← smul_add, φ.add_rev, smul_zero]⟩⟩

@[simp, grind =] lemma zero_apply (p : G.Edge × Fin 2) : (0 : Flow G A) p = 0 := rfl

@[simp, grind =] lemma add_apply (φ ψ : Flow G A) (p : G.Edge × Fin 2) :
    (φ + ψ) p = φ p + ψ p := rfl

@[simp, grind =] lemma neg_apply (φ : Flow G A) (p : G.Edge × Fin 2) : (-φ) p = -φ p := rfl

@[simp, grind =] lemma sub_apply (φ ψ : Flow G A) (p : G.Edge × Fin 2) :
    (φ - ψ) p = φ p - ψ p := rfl

@[simp, grind =] lemma nsmul_apply (n : ℕ) (φ : Flow G A) (p : G.Edge × Fin 2) :
    (n • φ) p = n • φ p := rfl

@[simp, grind =] lemma zsmul_apply (n : ℤ) (φ : Flow G A) (p : G.Edge × Fin 2) :
    (n • φ) p = n • φ p := rfl

/-- Pointwise additive commutative group structure on `Flow G A`. -/
instance instAddCommGroup : AddCommGroup (Flow G A) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `R`-scalar multiplication on `Flow G A`. -/
instance instSMul {R : Type*} [Semiring R] [Module R A] : SMul R (Flow G A) :=
  ⟨fun r φ ↦ ⟨fun p ↦ r • (φ p), fun e i ↦ by rw [← smul_add, φ.add_rev, smul_zero]⟩⟩

@[simp, grind =] lemma smul_apply {R : Type*} [Semiring R] [Module R A] (r : R) (φ : Flow G A)
    (p : G.Edge × Fin 2) : (r • φ) p = r • (φ p) := rfl

/-- Pointwise `R`-module structure on `Flow G A`. -/
instance instModule {R : Type*} [Semiring R] [Module R A] : Module R (Flow G A) :=
  DFunLike.coe_injective.module R ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Postcomposition of an `A`-flow with an additive group homomorphism `f : A →+ B`. -/
@[expose] def map {B : Type*} [AddCommGroup B] (f : A →+ B) : Flow G A →+ Flow G B :=
  ⟨⟨fun φ ↦ ⟨fun p ↦ f (φ p), fun e i ↦ by rw [← map_add, φ.add_rev, map_zero]⟩,
    by ext p; exact map_zero f⟩, fun _ _ ↦ by ext p; exact map_add f _ _⟩

@[simp, grind =] lemma map_apply {B : Type*} [AddCommGroup B] (f : A →+ B) (φ : Flow G A)
    (p : G.Edge × Fin 2) : map f φ p = f (φ p) := rfl

/-- Postcomposition with an injective additive homomorphism is injective on `Flow G A`. -/
theorem injective_map {B : Type*} [AddCommGroup B] {f : A →+ B} (hf : Function.Injective f) :
    Function.Injective (map (G := G) f) := fun _ _ h ↦ by
  ext p
  exact hf (DFunLike.congr_fun h p)

variable (G A)

/-- Choosing branch `0` as positive orientation identifies `G.Edge → A` with `Flow G A`. -/
@[expose] def equivFunOfOrientation : (G.Edge → A) ≃+ Flow G A where
  toFun c := ⟨fun p ↦ if p.2 = 0 then c p.1 else -c p.1, fun e i ↦ by fin_cases i <;> simp⟩
  invFun φ e := φ (e, 0)
  left_inv c := by ext e; simp
  right_inv φ := by ext ⟨e, i⟩; fin_cases i <;> simp [← φ.apply_rev e 0]
  map_add' c₁ c₂ := by ext ⟨e, i⟩; fin_cases i <;> simp; abel

@[simp, grind =] lemma equivFunOfOrientation_apply_zero (c : G.Edge → A) (e : G.Edge) :
    equivFunOfOrientation G A c (e, 0) = c e := rfl

@[simp, grind =] lemma equivFunOfOrientation_apply_one (c : G.Edge → A) (e : G.Edge) :
    equivFunOfOrientation G A c (e, 1) = -c e := rfl

@[simp, grind =] lemma equivFunOfOrientation_symm_apply (φ : Flow G A) (e : G.Edge) :
    (equivFunOfOrientation G A).symm φ e = φ (e, 0) := rfl

/-- Finiteness of `Flow G A` for finite `A`. -/
instance instFinite [Finite A] : Finite (Flow G A) :=
  Finite.of_equiv (G.Edge → A) (equivFunOfOrientation G A).toEquiv

/-- Cardinality of `Flow G A` equals `Nat.card A ^ Fintype.card G.Edge`. -/
theorem card_flow : Nat.card (Flow G A) = Nat.card A ^ Fintype.card G.Edge := by
  rw [Nat.card_congr (equivFunOfOrientation G A).toEquiv.symm, Nat.card_fun,
    Nat.card_eq_fintype_card (α := G.Edge)]

end Basic

/-! ### 3. Divisor of a flow, cut-flow conservation, and Kirchhoff flows -/

section FlowDiv
variable {ι : Type v} {G : DualGraph.{u, v} ι} {A : Type w} [AddCommGroup A]

/-- The `A`-divisor $\mathrm{div}(\varphi)(v) = \sum_{\tau(h) = v} \varphi(h)$ of a flow `φ`. -/
@[expose] def div (φ : Flow G A) (v : G.Vertex) : A :=
  ∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2.rev = v, φ h

lemma div_def (φ : Flow G A) (v : G.Vertex) :
    φ.div v = ∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2.rev = v, φ h := rfl

/-- Source-sum formula: $\mathrm{div}(\varphi)(v) = \sum_{\sigma(h) = v} -\varphi(h)$. -/
theorem div_eq_sum_neg_source (φ : Flow G A) (v : G.Vertex) :
    φ.div v = ∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2 = v, -φ h := by
  rw [div_def, sum_filter, sum_filter]
  exact Fintype.sum_equiv (Equiv.prodCongr (.refl G.Edge) Fin.revPerm) _ _ fun ⟨e, i⟩ ↦ by simp

/-- Negated source-sum formula: $\mathrm{div}(\varphi)(v) = -\sum_{\sigma(h) = v} \varphi(h)$. -/
theorem div_eq_neg_sum_source (φ : Flow G A) (v : G.Vertex) :
    φ.div v = -∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2 = v, φ h := by
  rw [div_eq_sum_neg_source, sum_neg_distrib]

variable (G A)

/-- The flow-to-divisor additive group homomorphism `Flow G A →+ (G.Vertex → A)`. -/
@[expose] def divHom : Flow G A →+ (G.Vertex → A) :=
  ⟨⟨div, by ext v; simp [div_def]⟩, fun _ _ ↦ by ext v; simp [div_def, sum_add_distrib]⟩

variable {G A}

@[simp, grind =] lemma divHom_apply (φ : Flow G A) : divHom G A φ = φ.div := rfl

@[simp, grind =] lemma div_map {B : Type*} [AddCommGroup B] (f : A →+ B) (φ : Flow G A)
    (v : G.Vertex) : (φ.map f).div v = f (φ.div v) := by simp [div_def, map_sum]

/-- Every `A`-flow has divisor of total degree `0`. -/
@[simp, grind =] theorem divDegOf_div (φ : Flow G A) : divDegOf φ.div = 0 := by
  rw [divDegOf_def]
  simp_rw [div_def, sum_filter]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_eq_zero fun e _ ↦ ?_
  simp only [Fin.sum_univ_two, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  exact φ.add_rev e 0

/-- **Cut-flow conservation:** `∑ v ∈ Z, φ.div v` equals the net flow entering `Z`. -/
theorem sum_div_eq_sum_cut (φ : Flow G A) (Z : Finset G.Vertex) :
    ∑ v ∈ Z, φ.div v =
      ∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2 ∉ Z ∧ G.endpoint h.1 h.2.rev ∈ Z, φ h := by
  simp_rw [div_def]
  rw [sum_fiber_mem (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2.rev) Z φ,
    sum_filter, Fintype.sum_prod_type, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ ↦ ?_
  have h01 : (0 : Fin 2).rev = 1 := rfl
  have h10 : (1 : Fin 2).rev = 0 := rfl
  have har : φ (e, 0) + φ (e, 1) = 0 := φ.add_rev e 0
  simp only [Fin.sum_univ_two]
  by_cases h0 : G.endpoint e 0 ∈ Z <;> by_cases h1 : G.endpoint e 1 ∈ Z <;>
    simp [h01, h10, h0, h1, har]

variable (G A)

/-- The subgroup $H_1(G, A) = \ker(\mathrm{div})$ of Kirchhoff `A`-flows on `G`. -/
@[expose] def kerDiv : AddSubgroup (Flow G A) := (divHom G A).ker

variable {G A}

@[simp, grind =] lemma mem_kerDiv_iff {φ : Flow G A} :
    φ ∈ kerDiv G A ↔ φ.div = 0 := by simp [kerDiv]

/-- For a bridge `e`, `φ (e, 0)` equals the sum of `φ.div` over the `1`-side of `G / {e}ᶜ`. -/
theorem apply_zero_eq_sum_div_of_isBridge (φ : Flow G A) {e : G.Edge} (he : G.IsBridge e) :
    φ (e, 0) = ∑ v with G.smoothingVertex ({e}ᶜ : Finset G.Edge) v =
      G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1), φ.div v := by
  let Z : Finset G.Vertex := {v | G.smoothingVertex ({e}ᶜ : Finset G.Edge) v =
    G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1)}
  rw [φ.sum_div_eq_sum_cut Z]
  refine (sum_eq_single (e, 0) ?_ ?_).symm
  · rintro ⟨e', i⟩ hmem hne
    rcases (mem_filter.mp hmem).2 with ⟨hnot, hin⟩
    by_cases he' : e' = e
    · subst he'
      fin_cases i
      exacts [(hne rfl).elim, (hnot (mem_filter.mpr ⟨mem_univ _, rfl⟩)).elim]
    · have heq := G.smoothingVertex_endpoint ({e}ᶜ : Finset G.Edge)
        (mem_compl.mpr (mt mem_singleton.mp he')) i i.rev
      simp only [Z, mem_filter, mem_univ, true_and] at hnot hin
      exact (hnot (heq.trans hin)).elim
  · exact fun hnot ↦ False.elim (hnot (mem_filter.mpr ⟨mem_univ _,
      by simpa [Z] using he.smoothingVertex_ne, by simp [Z]⟩))

/-- Every Kirchhoff flow vanishes on every bridge edge. -/
theorem apply_eq_zero_of_isBridge_of_mem_kerDiv {φ : Flow G A} (hφ : φ ∈ kerDiv G A)
    {e : G.Edge} (he : G.IsBridge e) (i : Fin 2) : φ (e, i) = 0 := by
  have h0 : φ (e, 0) = 0 := (φ.apply_zero_eq_sum_div_of_isBridge he).trans
    (sum_eq_zero fun v _ ↦ congr_fun (mem_kerDiv_iff.mp hφ) v)
  fin_cases i
  exacts [h0, (φ.apply_rev e 0).trans (by rw [h0, neg_zero])]

/-- Two flows with the same divisor agree on every bridge edge. -/
theorem eq_of_div_eq_of_isBridge {φ₁ φ₂ : Flow G A} (hdiv : φ₁.div = φ₂.div)
    {e : G.Edge} (he : G.IsBridge e) (i : Fin 2) : φ₁ (e, i) = φ₂ (e, i) := by
  have hsub : φ₁ - φ₂ ∈ kerDiv G A := mem_kerDiv_iff.mpr
    (by rw [← divHom_apply, map_sub, divHom_apply, divHom_apply, hdiv, sub_self])
  exact sub_eq_zero.mp (apply_eq_zero_of_isBridge_of_mem_kerDiv hsub he i)

end FlowDiv
end Flow

/-! ### 4. Trees, tree-like dual graphs, and smoothing Betti decomposition -/

section TreeAndSmoothing
variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Every edge of a tree (`G.firstBetti = 0`) is a bridge. -/
theorem isBridge_of_firstBetti_eq_zero (htree : G.firstBetti = 0) (e : G.Edge) : G.IsBridge e := by
  have hconn := G.firstBetti_add_card_vertex
  rw [htree, zero_add] at hconn
  rw [G.isBridge_iff_smoothingVertex_ne e]
  intro heq
  -- Step 1: If contracting `{e}ᶜ` identifies the endpoints of `e`, it collapses all vertices.
  have hall : ∀ v w, G.smoothingVertex ({e}ᶜ) v = G.smoothingVertex ({e}ᶜ) w := fun v w ↦ by
    induction G.connected v w with
    | refl => rfl
    | @tail _ _ _ hab ih =>
      refine ih.trans ?_
      obtain ⟨e', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab <;> by_cases he' : e' = e
      · exact he' ▸ heq
      · exact G.smoothingVertex_endpoint ({e}ᶜ) (mem_compl.mpr (mt mem_singleton.mp he')) 0 1
      · exact he' ▸ heq.symm
      · exact G.smoothingVertex_endpoint ({e}ᶜ) (mem_compl.mpr (mt mem_singleton.mp he')) 1 0
  -- Step 2: Deleting `e` leaves a connected graph `H` on `|V|` vertices and `|E| - 1` edges.
  let R (v w : G.Vertex) : Prop := ∃ e' : {e' // e' ≠ e},
    G.endpoint e'.1 0 = v ∧ G.endpoint e'.1 1 = w ∨ G.endpoint e'.1 0 = w ∧ G.endpoint e'.1 1 = v
  have hsymm : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head ⟨h.choose, h.choose_spec.symm⟩ ih
  let H : DualGraph.{u, v} ι :=
    { Vertex := G.Vertex
      Edge := {e' // e' ≠ e}
      endpoint := fun e' i ↦ G.endpoint e'.1 i
      genus := G.genus
      marking := G.marking
      connected := fun v w ↦ by
        induction (G.smoothingVertex_eq_smoothingVertex_iff ({e}ᶜ)).mp (hall v w) with
        | rel _ _ hab =>
          rw [smoothingRel_iff] at hab
          obtain ⟨e', he', rfl, rfl⟩ := hab
          exact .single ⟨⟨e', by simpa using he'⟩, .inl ⟨rfl, rfl⟩⟩
        | refl => exact .refl
        | symm _ _ _ ih => exact hsymm ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂ }
  -- Step 3: Connectedness of `H` contradicts `|V| = |E| + 1`.
  have hH : Fintype.card G.Vertex ≤ Fintype.card H.Edge + 1 := H.card_vertex_le_card_edge_add_one
  have hE := G.card_edge_smoothing {e}
  have heq' : Fintype.card H.Edge = Fintype.card (G.smoothing {e}).Edge :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_singleton.symm.not)
  rw [card_singleton] at hE
  omega

private theorem firstBetti_eq_zero_of_forall_isBridge_aux :
    ∀ (n : ℕ) {κ : Type 0} (H : DualGraph.{u, 0} κ), Fintype.card H.Edge = n →
      (∀ e : H.Edge, H.IsBridge e) → H.firstBetti = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ H hn hbr
    rcases isEmpty_or_nonempty H.Edge with hE | ⟨⟨e⟩⟩
    · have := H.card_vertex_le_card_edge_add_one
      have : 0 < Fintype.card H.Vertex := Fintype.card_pos
      rw [firstBetti_def, Fintype.card_eq_zero]
      omega
    · have φ := H.bridgeClutchIso (hbr e)
      have hE : Fintype.card H.Edge =
          Fintype.card (H.bridgeLeft e).Edge + Fintype.card (H.bridgeRight e).Edge + 1 := by
        simpa [Fintype.card_option, Fintype.card_sum] using φ.card_edge_eq
      have hbL := ih _ (by omega) (H.bridgeLeft e) rfl fun e₁ ↦ by
        rw [← (H.bridgeLeft e).isBridge_clutch_some_inl_iff (H.bridgeRight e),
          ← ((H.bridgeLeft e).clutch (H.bridgeRight e)).isBridge_reindex_iff PEmpty.elim,
          ← φ.symm.isBridge_edgeEquiv_iff, H.isBridge_reindex_iff PEmpty.elim]
        exact hbr _
      have hbR := ih _ (by omega) (H.bridgeRight e) rfl fun e₂ ↦ by
        rw [← (H.bridgeLeft e).isBridge_clutch_some_inr_iff (H.bridgeRight e),
          ← ((H.bridgeLeft e).clutch (H.bridgeRight e)).isBridge_reindex_iff PEmpty.elim,
          ← φ.symm.isBridge_edgeEquiv_iff, H.isBridge_reindex_iff PEmpty.elim]
        exact hbr _
      have hb : H.forgetMarkings.firstBetti = H.firstBetti := by rw [firstBetti_def, firstBetti_def]
      have hcl : (((H.bridgeLeft e).clutch (H.bridgeRight e)).reindex PEmpty.elim).firstBetti =
          ((H.bridgeLeft e).clutch (H.bridgeRight e)).firstBetti := by
        rw [firstBetti_def, firstBetti_def]
      rw [← hb, φ.firstBetti_eq, hcl, firstBetti_clutch, hbL, hbR]

/-- A connected dual graph is a tree (`G.firstBetti = 0`) if and only if every edge is a bridge. -/
theorem firstBetti_eq_zero_iff_forall_isBridge :
    G.firstBetti = 0 ↔ ∀ e : G.Edge, G.IsBridge e :=
  ⟨G.isBridge_of_firstBetti_eq_zero, fun hbr ↦ by
    simpa [firstBetti_def] using firstBetti_eq_zero_of_forall_isBridge_aux
      (Fintype.card G.forgetMarkings.Edge) G.forgetMarkings rfl fun e ↦
        (G.isBridge_reindex_iff PEmpty.elim e).mpr (hbr e)⟩

/-- On a tree (`G.firstBetti = 0`), the only Kirchhoff flow is `0`. -/
theorem Flow.subsingleton_kerDiv_of_firstBetti_eq_zero {A : Type w} [AddCommGroup A]
    (htree : G.firstBetti = 0) : Subsingleton (Flow.kerDiv G A) :=
  ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext <| Flow.ext fun ⟨e, i⟩ ↦ by
    have hbr := G.isBridge_of_firstBetti_eq_zero htree e
    rw [Flow.apply_eq_zero_of_isBridge_of_mem_kerDiv h₁ hbr i,
      Flow.apply_eq_zero_of_isBridge_of_mem_kerDiv h₂ hbr i]⟩

/-- An edge of `G.smoothing G.loopFinset` is a bridge iff the underlying edge is a bridge in `G`. -/
lemma isBridge_smoothing_loopFinset_iff (e : (G.smoothing G.loopFinset).Edge) :
    (G.smoothing G.loopFinset).IsBridge e ↔ G.IsBridge e.1 := by
  rw [(G.smoothing G.loopFinset).isBridge_iff_exists_sep e, G.isBridge_iff_exists_sep e.1]
  refine ⟨fun ⟨f, hsep, hconst⟩ ↦ ⟨f ∘ G.smoothingVertex G.loopFinset,
      by simpa [endpoint_smoothing] using hsep, fun e' he' ↦ ?_⟩,
    fun ⟨f, hsep, hconst⟩ ↦ ⟨G.smoothingVertexLift f
      (fun _ he' ↦ by rw [G.mem_loopFinset_iff.mp he']),
      by simpa [endpoint_smoothing, smoothingVertexLift_smoothingVertex] using hsep, ?_⟩⟩
  · by_cases hloop : e' ∈ G.loopFinset
    · exact congrArg f (G.smoothingVertex_endpoint G.loopFinset hloop 0 1)
    · simpa [endpoint_smoothing] using hconst ⟨e', hloop⟩ (fun h ↦ he' (congrArg Subtype.val h))
  · intro e' he'
    simpa [endpoint_smoothing, smoothingVertexLift_smoothingVertex] using
      hconst e'.1 (fun h ↦ he' (Subtype.ext h))

/-- A dual graph is tree-like (`(G.smoothing G.loopFinset).firstBetti = 0`) iff every non-loop edge
is a bridge. -/
theorem firstBetti_smoothing_loopFinset_eq_zero_iff :
    (G.smoothing G.loopFinset).firstBetti = 0 ↔ ∀ e : G.Edge, ¬ G.IsLoop e → G.IsBridge e := by
  rw [(G.smoothing G.loopFinset).firstBetti_eq_zero_iff_forall_isBridge]
  exact ⟨fun h e he ↦ (G.isBridge_smoothing_loopFinset_iff ⟨e, by simpa using he⟩).mp (h _),
    fun h e ↦ (G.isBridge_smoothing_loopFinset_iff e).mpr (h e.1 (by simpa using e.2))⟩

/-- **Tree-like flow uniqueness:** on a tree-like dual graph, any two `A`-flows with the same
divisor agree on every non-loop edge. -/
theorem Flow.eq_of_div_eq_of_not_isLoop {A : Type w} [AddCommGroup A]
    (htl : (G.smoothing G.loopFinset).firstBetti = 0) {φ₁ φ₂ : Flow G A}
    (hdiv : φ₁.div = φ₂.div) {e : G.Edge} (he : ¬ G.IsLoop e) (i : Fin 2) :
    φ₁ (e, i) = φ₂ (e, i) :=
  Flow.eq_of_div_eq_of_isBridge hdiv ((G.firstBetti_smoothing_loopFinset_eq_zero_iff.mp htl) e he) i

/-- **Betti decomposition under smoothing:**
$b_1(G) = b_1(G / S) + \sum_{x \in V(G / S)} b_1(C_S(x))$. -/
theorem firstBetti_eq_firstBetti_smoothing_add_sum (S : Finset G.Edge) :
    G.firstBetti = (G.smoothing S).firstBetti +
      ∑ x : (G.smoothing S).Vertex, (G.smoothingComponent S x).firstBetti := by
  have hV : ∑ x : (G.smoothing S).Vertex, Fintype.card (G.smoothingComponent S x).Vertex =
      Fintype.card G.Vertex := by
    simp_rw [Fintype.card_subtype]
    exact (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := G.smoothingVertex S)
      (by simp)).symm.trans card_univ
  have hE : ∑ x : (G.smoothing S).Vertex, Fintype.card (G.smoothingComponent S x).Edge = #S := by
    simp_rw [Fintype.card_subtype]
    exact (sum_congr rfl fun _ _ ↦ congrArg card (by ext e; simp)).trans
      (card_eq_sum_card_fiberwise (s := S) (t := univ)
        (f := fun e ↦ G.smoothingVertex S (G.endpoint e 0)) (by simp)).symm
  have hcomp : ∑ x : (G.smoothing S).Vertex,
      ((G.smoothingComponent S x).firstBetti + Fintype.card (G.smoothingComponent S x).Vertex) =
      ∑ x : (G.smoothing S).Vertex, (Fintype.card (G.smoothingComponent S x).Edge + 1) :=
    sum_congr rfl fun x _ ↦ (G.smoothingComponent S x).firstBetti_add_card_vertex
  rw [sum_add_distrib, sum_add_distrib, hV, hE, sum_const, card_univ, smul_eq_mul, mul_one] at hcomp
  have := G.firstBetti_add_card_vertex
  have := (G.smoothing S).firstBetti_add_card_vertex
  have := G.card_edge_smoothing S
  omega

/-- Smoothing preserves the first Betti number iff every smoothed component is a tree. -/
theorem firstBetti_smoothing_eq_iff (S : Finset G.Edge) :
    (G.smoothing S).firstBetti = G.firstBetti ↔
      ∀ x : (G.smoothing S).Vertex, (G.smoothingComponent S x).firstBetti = 0 := by
  have h := G.firstBetti_eq_firstBetti_smoothing_add_sum S
  exact ⟨fun heq x ↦ (sum_eq_zero_iff.mp (by omega :
      ∑ y : (G.smoothing S).Vertex, (G.smoothingComponent S y).firstBetti = 0)) x (mem_univ x),
    fun hall ↦ (by rw [sum_eq_zero fun x _ ↦ hall x, add_zero] at h; exact h.symm)⟩

end TreeAndSmoothing

/-! ### 5. Smoothing flow pushforward, surjectivity, and homology rank -/

namespace Flow
section SmoothingPushforward
variable {ι : Type v} {G : DualGraph.{u, v} ι} {A : Type w} [AddCommGroup A]

/-- Smoothing flow pushforward restricting `φ : Flow G A` to `G.Edge \ S`. -/
@[expose] def smoothingPushforward (φ : Flow G A) (S : Finset G.Edge) : Flow (G.smoothing S) A where
  toFun p := φ (p.1.1, p.2)
  add_rev' e i := φ.add_rev e.1 i

/-- Smoothing flow pushforward bundled as an additive group homomorphism. -/
@[expose] def smoothingPushforwardHom (S : Finset G.Edge) : Flow G A →+ Flow (G.smoothing S) A :=
  ⟨⟨fun φ ↦ φ.smoothingPushforward S, by ext p; rfl⟩, fun _ _ ↦ by ext p; rfl⟩

@[simp, grind =] lemma smoothingPushforward_apply (φ : Flow G A) (S : Finset G.Edge)
    (e : (G.smoothing S).Edge) (i : Fin 2) : φ.smoothingPushforward S (e, i) = φ (e.1, i) := rfl

@[simp, grind =] lemma smoothingPushforwardHom_apply (S : Finset G.Edge) (φ : Flow G A) :
    smoothingPushforwardHom S φ = φ.smoothingPushforward S := rfl

/-- Divisor compatibility under smoothing:
$\mathrm{div}(\pi_{S*}(\varphi)) = (\pi_S)_*(\mathrm{div}(\varphi))$. -/
@[simp, grind =] theorem div_smoothingPushforward (S : Finset G.Edge) (φ : Flow G A) :
    (φ.smoothingPushforward S).div = G.smoothingDivisorPushforward S φ.div := by
  ext x
  rw [div_def, G.smoothingDivisorPushforward_apply]
  simp_rw [div_def]
  rw [sum_fiber_mem (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2.rev)
    (univ.filter fun v ↦ G.smoothingVertex S v = x) φ]
  simp only [mem_filter, mem_univ, true_and, sum_filter, Fintype.sum_prod_type]
  change (∑ e : {e : G.Edge // e ∉ S}, ∑ i : Fin 2,
    if G.smoothingVertex S (G.endpoint e.1 i.rev) = x then φ (e.1, i) else 0) = _
  rw [← sum_subtype (univ.filter fun e ↦ e ∉ S) (fun _ ↦ by simp)
    (fun e ↦ ∑ i : Fin 2, if G.smoothingVertex S (G.endpoint e i.rev) = x then φ (e, i) else 0),
    sum_filter]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases heS : e ∈ S
  · have h01 : (0 : Fin 2).rev = 1 := rfl
    have h10 : (1 : Fin 2).rev = 0 := rfl
    simp only [heS, not_true_eq_false, ↓reduceIte, Fin.sum_univ_two]
    by_cases hx : G.smoothingVertex S (G.endpoint e 0) = x
    · have hx1 := (G.smoothingVertex_endpoint S heS 1 0).trans hx
      simp only [h01, h10, hx, hx1, ↓reduceIte]
      exact (φ.add_rev e 0).symm
    · have hx1 : G.smoothingVertex S (G.endpoint e 1) ≠ x :=
        fun h ↦ hx ((G.smoothingVertex_endpoint S heS 0 1).trans h)
      simp [h01, h10, hx, hx1]
  · simp [heS]

end SmoothingPushforward

section RankAndSurjectivity
variable {ι : Type v} {G : DualGraph.{u, v} ι} {A : Type w} [AddCommGroup A]

private lemma firstBetti_smoothing_singleton_of_ne {e : G.Edge}
    (hne : G.endpoint e 0 ≠ G.endpoint e 1) : (G.smoothing {e}).firstBetti = G.firstBetti := by
  rw [G.firstBetti_smoothing_eq_iff {e}]
  intro x
  let C := G.smoothingComponent {e} x
  have hneC : Nonempty C.Vertex := C.vertexNonempty
  have hposV : 0 < Fintype.card C.Vertex := Fintype.card_pos
  have hEC : Fintype.card C.Edge ≤ 1 := by
    rw [Fintype.card_subtype, ← card_singleton e]
    exact card_le_card fun e' he' ↦ (mem_filter.mp he').2.1
  rcases Nat.eq_zero_or_pos (Fintype.card C.Edge) with h0 | hpos
  · rw [firstBetti_def]
    change Fintype.card C.Edge + 1 - Fintype.card C.Vertex = 0
    omega
  · have hx : x = G.smoothingVertex {e} (G.endpoint e 0) := by
      obtain ⟨⟨e', he', hx'⟩⟩ := Fintype.card_pos_iff.mp hpos
      exact (mem_singleton.mp he' ▸ hx').symm
    have hV2 : 2 ≤ Fintype.card C.Vertex := by
      rw [Fintype.card_subtype, ← card_pair hne]
      refine card_le_card fun v hv ↦ mem_filter.mpr ⟨mem_univ v, ?_⟩
      rcases mem_insert.mp hv with rfl | hv1
      · exact hx.symm
      · rw [mem_singleton.mp hv1, hx]
        exact G.smoothingVertex_endpoint {e} (mem_singleton_self e) 1 0
    have hc := C.firstBetti_add_card_vertex
    change C.firstBetti = 0
    omega

private lemma card_vertex_smoothing_singleton_of_ne {e : G.Edge}
    (hne : G.endpoint e 0 ≠ G.endpoint e 1) :
    Fintype.card (G.smoothing {e}).Vertex + 1 = Fintype.card G.Vertex := by
  have hb := firstBetti_smoothing_singleton_of_ne hne
  have hE := G.card_edge_smoothing {e}
  rw [card_singleton] at hE
  have := G.firstBetti_add_card_vertex
  have := (G.smoothing {e}).firstBetti_add_card_vertex
  omega

private def restrictComponent (S : Finset G.Edge) (x : (G.smoothing S).Vertex)
    (φ : Flow G A) : Flow (G.smoothingComponent S x) A where
  toFun p := φ (p.1.1, p.2)
  add_rev' e i := φ.add_rev e.1 i

private lemma div_eq_restrictComponent_add_smoothingPushforward (S : Finset G.Edge)
    (φ : Flow G A) (v : G.Vertex) :
    φ.div v = (restrictComponent S (G.smoothingVertex S v) φ).div ⟨v, rfl⟩ +
      ∑ h : (G.smoothing S).Edge × Fin 2 with G.endpoint h.1.1 h.2.rev = v,
        φ.smoothingPushforward S h := by
  rw [div_def, ← sum_filter_add_sum_filter_not
    (univ.filter fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2.rev = v) (fun h ↦ h.1 ∈ S),
    filter_filter, filter_filter, div_def]
  congr 1
  · refine (sum_bij (fun p _ ↦ (p.1.1, p.2)) (fun ⟨⟨e, he⟩, i⟩ hp ↦
        mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (mem_filter.mp hp).2, he.1⟩)
      (fun _ _ _ _ h ↦ by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (Subtype.ext h1) h2)
      (fun ⟨e, i⟩ hh ↦ ⟨(⟨e, (mem_filter.mp hh).2.2,
        (G.smoothingVertex_endpoint S (mem_filter.mp hh).2.2 0 i.rev).trans
          (congrArg (G.smoothingVertex S) (mem_filter.mp hh).2.1)⟩, i),
        mem_filter.mpr ⟨mem_univ _, Subtype.ext (mem_filter.mp hh).2.1⟩, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  · refine (sum_bij (fun p _ ↦ (p.1.1, p.2))
      (fun ⟨⟨e, he⟩, i⟩ hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2, he⟩)
      (fun _ _ _ _ h ↦ by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (Subtype.ext h1) h2)
      (fun ⟨e, i⟩ hh ↦ ⟨(⟨e, (mem_filter.mp hh).2.2⟩, i),
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hh).2.1⟩, rfl⟩) (fun _ _ ↦ rfl)).symm

private lemma div_restrictComponent (S : Finset G.Edge) (φ : Flow G A)
    (x : (G.smoothing S).Vertex) (v : (G.smoothingComponent S x).Vertex) :
    (restrictComponent S x φ).div v = φ.div v.1 -
      ∑ h : (G.smoothing S).Edge × Fin 2 with G.endpoint h.1.1 h.2.rev = v.1,
        φ.smoothingPushforward S h := by
  rcases v with ⟨v, rfl⟩
  exact eq_sub_of_add_eq (div_eq_restrictComponent_add_smoothingPushforward S φ v).symm

private lemma singleton_pushforward_bijective_of_ne {e : G.Edge}
    (hne : G.endpoint e 0 ≠ G.endpoint e 1) (D : G.Vertex → A) :
    Function.Bijective (fun φ : {φ : Flow G A // φ.div = D} ↦
      (⟨φ.1.smoothingPushforward {e}, by simp [φ.2]⟩ :
        {φ' : Flow (G.smoothing {e}) A // φ'.div = G.smoothingDivisorPushforward {e} D})) := by
  have h10 : (1 : Fin 2).rev = 0 := rfl
  -- Step 1: On the contracted component of `e`, internal divergence at `end(e, 0)` is `ψ(e, 1)`.
  have hrc0 : ∀ ψ : Flow G A,
      (restrictComponent {e} (G.smoothingVertex {e} (G.endpoint e 0)) ψ).div
        ⟨G.endpoint e 0, rfl⟩ = ψ (e, 1) := fun ψ ↦ by
    rw [div_def, sum_eq_single (⟨e, mem_singleton_self e, rfl⟩, 1)]
    · rfl
    · rintro ⟨⟨e', he', _⟩, i⟩ hm hne'
      rcases mem_singleton.mp he' with rfl
      fin_cases i
      exacts [absurd (congrArg Subtype.val (mem_filter.mp hm).2) hne.symm, False.elim (hne' rfl)]
    · exact fun hm ↦ False.elim (hm (mem_filter.mpr ⟨mem_univ _, rfl⟩))
  refine ⟨fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq ↦ Subtype.ext (Flow.ext fun ⟨e', i⟩ ↦ ?_), fun ⟨φ', hφ'⟩ ↦ ?_⟩
  -- Step 2: Injectivity; matching divisors at `end(e, 0)` pins down the value on `e`.
  · have hpush : φ₁.smoothingPushforward {e} = φ₂.smoothingPushforward {e} :=
      congrArg Subtype.val heq
    by_cases he' : e' = e
    · subst he'
      have hdiv0 := congr_fun (h₁.trans h₂.symm) (G.endpoint e' 0)
      rw [div_eq_restrictComponent_add_smoothingPushforward {e'},
        div_eq_restrictComponent_add_smoothingPushforward {e'}, hrc0, hrc0, hpush] at hdiv0
      have h1 : φ₁ (e', 1) = φ₂ (e', 1) := add_right_cancel hdiv0
      fin_cases i
      · change φ₁ (e', 0) = φ₂ (e', 0)
        rw [← h10, φ₁.apply_rev, φ₂.apply_rev, h1]
      · exact h1
    · exact congrArg (fun ψ : Flow (G.smoothing {e}) A ↦ ψ (⟨e', mt mem_singleton.mp he'⟩, i)) hpush
  -- Step 3: Surjectivity; solve for `ψ(e, 1)` at `end(e, 0)` and deduce `end(e, 1)` from total deg.
  · let val1 := D (G.endpoint e 0) -
      ∑ h : (G.smoothing {e}).Edge × Fin 2 with G.endpoint h.1.1 h.2.rev = G.endpoint e 0, φ' h
    let ψ : Flow G A :=
      { toFun := fun p ↦ if hp : p.1 = e then (if p.2 = 1 then val1 else -val1)
          else φ' (⟨p.1, mt mem_singleton.mp hp⟩, p.2)
        add_rev' := fun e' i ↦ by
          by_cases he' : e' = e
          · subst he'; fin_cases i <;> simp
          · simp only [he', ↓reduceDIte]; exact φ'.add_rev ⟨e', mt mem_singleton.mp he'⟩ i }
    have hpush : ψ.smoothingPushforward {e} = φ' :=
      Flow.ext fun ⟨⟨_, he'⟩, _⟩ ↦ dite_eq_right fun h ↦ absurd (mem_singleton.mpr h) he'
    have h0 : ψ.div (G.endpoint e 0) = D (G.endpoint e 0) := by
      rw [div_eq_restrictComponent_add_smoothingPushforward {e}, hrc0, hpush]
      simp [ψ, val1]
    have hrest : ∀ v, v ≠ G.endpoint e 0 → v ≠ G.endpoint e 1 → ψ.div v = D v := fun v hv0 hv1 ↦ by
      have huniq : ∀ w, G.smoothingVertex {e} w = G.smoothingVertex {e} v ↔ w = v :=
        fun w ↦ G.smoothingVertex_eq_iff_of_forall_endpoint_ne {e} fun e' he' i ↦ by
          rw [mem_singleton.mp he']; fin_cases i; exacts [hv0.symm, hv1.symm]
      have hx := congr_fun (hpush ▸ hφ' : (ψ.smoothingPushforward {e}).div =
        G.smoothingDivisorPushforward {e} D) (G.smoothingVertex {e} v)
      have hs : ∀ F : G.Vertex → A,
          G.smoothingDivisorPushforward {e} F (G.smoothingVertex {e} v) = F v := fun F ↦
        sum_eq_single v (fun w hw hwv ↦ False.elim (hwv ((huniq w).mp (mem_filter.mp hw).2)))
          (fun hv ↦ False.elim (hv (mem_filter.mpr ⟨mem_univ v, rfl⟩)))
      rwa [div_smoothingPushforward, hs, hs] at hx
    have hdeg : ∑ w : G.Vertex, ψ.div w = ∑ w : G.Vertex, D w := by
      rw [← divDegOf_def, divDegOf_div, ← divDegOf_def,
        ← divDegOf_smoothingDivisorPushforward G {e} D, ← hφ', divDegOf_div]
    rw [← add_sum_erase _ _ (mem_univ (G.endpoint e 1)),
      ← add_sum_erase _ D (mem_univ (G.endpoint e 1))] at hdeg
    have h1 : ψ.div (G.endpoint e 1) = D (G.endpoint e 1) := add_right_cancel <| hdeg.trans <| by
      rw [sum_congr rfl fun w hw ↦
        if hw0 : w = G.endpoint e 0 then hw0 ▸ h0 else hrest w hw0 (mem_erase.mp hw).1]
    refine ⟨⟨ψ, funext fun v ↦ ?_⟩, Subtype.ext hpush⟩
    by_cases hv0 : v = G.endpoint e 0
    · exact hv0 ▸ h0
    · by_cases hv1 : v = G.endpoint e 1
      · exact hv1 ▸ h1
      · exact hrest v hv0 hv1

private def piEquivOfEquiv {α β : Type*} (e : α ≃ β) : (α → A) ≃+ (β → A) where
  toEquiv := Equiv.piCongrLeft' (fun _ ↦ A) e
  map_add' _ _ := rfl

private theorem exists_flow_div_eq_and_kerDiv_equiv_aux :
    ∀ (n : ℕ) {ι : Type v} (G : DualGraph.{u, v} ι) (A : Type w) [AddCommGroup A],
      Fintype.card G.Vertex = n →
      (∀ D : G.Vertex → A, divDegOf D = 0 → ∃ φ : Flow G A, φ.div = D) ∧
        Nonempty (kerDiv G A ≃+ (Fin G.firstBetti → A)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι G A _ hn
    have hpos : 0 < Fintype.card G.Vertex := Fintype.card_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hn ▸ hpos)) with h1 | hgt
    -- Step 1: Base case `|V(G)| = 1`; every flow is Kirchhoff and `Flow G A ≃+ (Fin b₁ → A)`.
    · have hsub : Subsingleton G.Vertex := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hdiv_zero : ∀ φ : Flow G A, φ.div = 0 := fun φ ↦ funext fun v ↦ by
        rw [← Fintype.sum_subsingleton φ.div v, ← divDegOf_def, divDegOf_div]
        rfl
      refine ⟨fun D hD ↦ ⟨0, funext fun v ↦ ?_⟩, ?_⟩
      · rw [← divHom_apply, map_zero, Pi.zero_apply, ← Fintype.sum_subsingleton D v,
          ← divDegOf_def, hD]
      · have hker := AddEquiv.ofBijective (kerDiv G A).subtype ⟨Subtype.coe_injective, fun φ ↦
          ⟨⟨φ, mem_kerDiv_iff.mpr (hdiv_zero φ)⟩, rfl⟩⟩
        have hbetti : Fintype.card G.Edge = G.firstBetti := by
          have := G.firstBetti_add_card_vertex
          omega
        exact ⟨hker.trans <| (equivFunOfOrientation G A).symm.trans <|
          piEquivOfEquiv ((Fintype.equivFin G.Edge).trans (finCongr hbetti))⟩
    -- Step 2: Inductive step `|V(G)| > 1`; contract a non-loop edge `e` and lift via bijection.
    · have ⟨e, hne⟩ : ∃ e : G.Edge, G.endpoint e 0 ≠ G.endpoint e 1 := by
        by_contra! hall
        obtain ⟨v₀⟩ := G.vertexNonempty
        have hs : ∀ w : G.Vertex, w = v₀ :=
          G.eq_of_forall_endpoint_zero_eq_iff fun e ↦ by rw [hall e]
        have := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ (hs x).trans (hs y).symm⟩
        omega
      let G' := G.smoothing {e}
      have hV' : Fintype.card G'.Vertex + 1 = Fintype.card G.Vertex :=
        card_vertex_smoothing_singleton_of_ne hne
      have hbetti : G'.firstBetti = G.firstBetti := firstBetti_smoothing_singleton_of_ne hne
      obtain ⟨hsurj', ⟨eKer'⟩⟩ := ih (Fintype.card G'.Vertex) (by omega) G' A rfl
      refine ⟨fun D hD ↦ ?_, ?_⟩
      · obtain ⟨φ', hφ'⟩ := hsurj' (G.smoothingDivisorPushforward {e} D)
          (by rw [divDegOf_smoothingDivisorPushforward, hD])
        exact ⟨((singleton_pushforward_bijective_of_ne hne D).2 ⟨φ', hφ'⟩).choose.1,
          ((singleton_pushforward_bijective_of_ne hne D).2 ⟨φ', hφ'⟩).choose.2⟩
      · let fHom : kerDiv G A →+ kerDiv G' A :=
          ⟨⟨fun φ ↦ ⟨φ.1.smoothingPushforward {e},
              mem_kerDiv_iff.mpr (by simp [mem_kerDiv_iff.mp φ.2])⟩,
            Subtype.ext (map_zero (smoothingPushforwardHom {e}))⟩,
            fun _ _ ↦ Subtype.ext (map_add (smoothingPushforwardHom {e}) _ _)⟩
        have ⟨hinj, hsurj⟩ := singleton_pushforward_bijective_of_ne (A := A) hne 0
        have hf_bij : Function.Bijective fHom :=
          ⟨fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq ↦ by
              have hval : φ₁.smoothingPushforward {e} = φ₂.smoothingPushforward {e} :=
                congrArg Subtype.val heq
              exact Subtype.ext (congrArg Subtype.val (@hinj ⟨φ₁, mem_kerDiv_iff.mp h₁⟩
                ⟨φ₂, mem_kerDiv_iff.mp h₂⟩ (Subtype.ext hval))),
            fun ⟨φ', hφ'⟩ ↦ by
              obtain ⟨⟨φ, hφ⟩, heq⟩ := hsurj ⟨φ', by simpa using mem_kerDiv_iff.mp hφ'⟩
              have hval : φ.smoothingPushforward {e} = φ' := congrArg Subtype.val heq
              exact ⟨⟨φ, mem_kerDiv_iff.mpr hφ⟩, Subtype.ext hval⟩⟩
        exact ⟨(AddEquiv.ofBijective fHom hf_bij).trans
          (eKer'.trans (piEquivOfEquiv (finCongr hbetti)))⟩

variable (G A)

/-- **Surjectivity onto degree-zero `A`-divisors:** an `A`-divisor `D` is `φ.div` for some
`φ : Flow G A` iff `divDegOf D = 0`. -/
theorem exists_flow_div_eq {D : G.Vertex → A} : (∃ φ : Flow G A, φ.div = D) ↔ divDegOf D = 0 :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ divDegOf_div φ,
    (exists_flow_div_eq_and_kerDiv_equiv_aux (Fintype.card G.Vertex) G A rfl).1 D⟩

/-- An `A`-divisor lies in `(Flow.divHom G A).range` iff its total degree is `0`. -/
theorem mem_range_divHom_iff {D : G.Vertex → A} : D ∈ (divHom G A).range ↔ divDegOf D = 0 :=
  exists_flow_div_eq G A

/-- **Homology rank isomorphism:** `Flow.kerDiv G A` is additively isomorphic to
`Fin G.firstBetti → A`. -/
theorem nonempty_kerDiv_addEquiv_fun : Nonempty (kerDiv G A ≃+ (Fin G.firstBetti → A)) :=
  (exists_flow_div_eq_and_kerDiv_equiv_aux (Fintype.card G.Vertex) G A rfl).2

/-- Cardinality of $H_1(G, A)$ equals `Nat.card A ^ G.firstBetti`. -/
theorem card_kerDiv : Nat.card (kerDiv G A) = Nat.card A ^ G.firstBetti := by
  obtain ⟨e⟩ := nonempty_kerDiv_addEquiv_fun G A
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]

/-- Every degree-zero `A`-divisor `D` has fiber cardinality `Nat.card A ^ G.firstBetti`. -/
theorem card_fiber_div_eq {D : G.Vertex → A} (hD : divDegOf D = 0) :
    Nat.card {φ : Flow G A // φ.div = D} = Nat.card A ^ G.firstBetti := by
  obtain ⟨φ₀, hφ₀⟩ := (exists_flow_div_eq G A).mpr hD
  refine (Nat.card_congr
    { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ - φ₀, mem_kerDiv_iff.mpr (by
        rw [← divHom_apply, map_sub, divHom_apply, divHom_apply, hφ, hφ₀, sub_self])⟩
      invFun := fun ⟨ψ, hψ⟩ ↦ ⟨ψ + φ₀, by
        rw [← divHom_apply, map_add, divHom_apply, divHom_apply, mem_kerDiv_iff.mp hψ,
          zero_add, hφ₀]⟩
      left_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (sub_add_cancel φ φ₀)
      right_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext (add_sub_cancel_right ψ φ₀) }).trans (card_kerDiv G A)

variable {G A}

/-- **Edge-contraction lifting:** `smoothingPushforward S` maps `{φ : Flow G A // φ.div = D}`
surjectively onto `{φ' : Flow (G.smoothing S) A // φ'.div = G.smoothingDivisorPushforward S D}`. -/
theorem surjective_smoothingPushforward_fiber (S : Finset G.Edge) (D : G.Vertex → A) :
    Function.Surjective (fun φ : {φ : Flow G A // φ.div = D} ↦
      (⟨φ.1.smoothingPushforward S, by simp [φ.2]⟩ :
        {φ' : Flow (G.smoothing S) A // φ'.div = G.smoothingDivisorPushforward S D})) := by
  rintro ⟨φ', hφ'⟩
  -- Step 1: On each contracted component `C_S(x)`, the residual divisor `R x` has degree `0`.
  let R (x : (G.smoothing S).Vertex) (v : (G.smoothingComponent S x).Vertex) : A :=
    D v.1 - ∑ h : (G.smoothing S).Edge × Fin 2 with G.endpoint h.1.1 h.2.rev = v.1, φ' h
  have hdegR : ∀ x : (G.smoothing S).Vertex, divDegOf (R x) = 0 := fun x ↦ by
    rw [divDegOf_def]
    simp_rw [R, sum_sub_distrib]
    have hD : (∑ v : (G.smoothingComponent S x).Vertex, D v.1) =
        G.smoothingDivisorPushforward S D x :=
      (sum_subtype {v | G.smoothingVertex S v = x} (fun _ ↦ by simp) D).symm
    have hφx : (∑ v : (G.smoothingComponent S x).Vertex,
        ∑ h : (G.smoothing S).Edge × Fin 2 with G.endpoint h.1.1 h.2.rev = v.1, φ' h) =
        φ'.div x := by
      rw [← sum_subtype {v | G.smoothingVertex S v = x} (fun _ ↦ by simp)
        (fun v ↦ ∑ h : (G.smoothing S).Edge × Fin 2 with G.endpoint h.1.1 h.2.rev = v, φ' h),
        sum_fiber_mem (fun h : (G.smoothing S).Edge × Fin 2 ↦ G.endpoint h.1.1 h.2.rev)
          (univ.filter fun v ↦ G.smoothingVertex S v = x) φ', div_def]
      exact sum_congr (by ext h; simp) fun _ _ ↦ rfl
    rw [hD, hφx, hφ', sub_self]
  -- Step 2: Realize each `R x` by a component flow `ψ x` and assemble the global lift `φ`.
  choose ψ hψ using fun x ↦ (exists_flow_div_eq (G.smoothingComponent S x) A).mpr (hdegR x)
  let φ : Flow G A :=
    { toFun := fun p ↦ if hp : p.1 ∈ S then
        ψ (G.smoothingVertex S (G.endpoint p.1 0)) (⟨p.1, hp, rfl⟩, p.2) else φ' (⟨p.1, hp⟩, p.2)
      add_rev' := fun e i ↦ by
        by_cases he : e ∈ S
        · simp only [he, ↓reduceDIte]
          exact (ψ (G.smoothingVertex S (G.endpoint e 0))).add_rev ⟨e, he, rfl⟩ i
        · simp only [he, ↓reduceDIte]
          exact φ'.add_rev ⟨e, he⟩ i }
  have hpush : φ.smoothingPushforward S = φ' := Flow.ext fun ⟨⟨e, he⟩, i⟩ ↦ dite_eq_right he
  -- Step 3: Verify `φ.div = D` via component-plus-pushforward divergence decomposition.
  refine ⟨⟨φ, funext fun v ↦ ?_⟩, Subtype.ext hpush⟩
  rw [div_eq_restrictComponent_add_smoothingPushforward S φ v, hpush]
  have hrc : restrictComponent S (G.smoothingVertex S v) φ = ψ (G.smoothingVertex S v) := by
    ext ⟨⟨e, he, hx⟩, i⟩
    change φ (e, i) = ψ (G.smoothingVertex S v) (⟨e, he, hx⟩, i)
    have hcompat : ∀ {x₁ x₂ : (G.smoothing S).Vertex}
        (hx₁ : G.smoothingVertex S (G.endpoint e 0) = x₁)
        (hx₂ : G.smoothingVertex S (G.endpoint e 0) = x₂), x₁ = x₂ →
        ψ x₁ (⟨e, he, hx₁⟩, i) = ψ x₂ (⟨e, he, hx₂⟩, i) := by rintro _ _ hx₁ hx₂ rfl; rfl
    exact (dite_eq_left he).trans (hcompat rfl hx hx)
  rw [hrc, hψ (G.smoothingVertex S v)]
  dsimp only [R]
  abel

/-- **Edge-contraction bijectivity:** if `(G.smoothing S).firstBetti = G.firstBetti`,
`Flow.smoothingPushforward S` restricts to a bijection on `{φ | φ.div = D}`. -/
theorem bijective_smoothingPushforward_fiber_of_firstBetti_eq (S : Finset G.Edge)
    (hbetti : (G.smoothing S).firstBetti = G.firstBetti) (D : G.Vertex → A) :
    Function.Bijective (fun φ : {φ : Flow G A // φ.div = D} ↦
      (⟨φ.1.smoothingPushforward S, by simp [φ.2]⟩ :
        {φ' : Flow (G.smoothing S) A // φ'.div = G.smoothingDivisorPushforward S D})) := by
  refine ⟨fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq ↦ Subtype.ext (Flow.ext fun ⟨e, i⟩ ↦ ?_),
    surjective_smoothingPushforward_fiber S D⟩
  have hpush : φ₁.smoothingPushforward S = φ₂.smoothingPushforward S := congrArg Subtype.val heq
  by_cases he : e ∈ S
  · let δ : Flow G A := φ₁ - φ₂
    have hδ_div : δ.div = 0 := by
      rw [← divHom_apply, map_sub, divHom_apply, divHom_apply, h₁, h₂, sub_self]
    have hδ_push : δ.smoothingPushforward S = 0 := by
      rw [← smoothingPushforwardHom_apply, map_sub, smoothingPushforwardHom_apply,
        smoothingPushforwardHom_apply, hpush, sub_self]
    let x := G.smoothingVertex S (G.endpoint e 0)
    have hδx_div : (restrictComponent S x δ).div = 0 := funext fun v ↦ by
      simp only [div_restrictComponent, hδ_div, hδ_push, Pi.zero_apply, zero_sub, neg_eq_zero]
      exact sum_eq_zero fun _ _ ↦ rfl
    have := subsingleton_kerDiv_of_firstBetti_eq_zero (G.smoothingComponent S x)
      ((G.firstBetti_smoothing_eq_iff S).mp hbetti x) (A := A)
    have hδx0 : (⟨restrictComponent S x δ, mem_kerDiv_iff.mpr hδx_div⟩ :
        kerDiv (G.smoothingComponent S x) A) = 0 := Subsingleton.elim _ _
    exact sub_eq_zero.mp (congrArg
      (fun z : kerDiv (G.smoothingComponent S x) A ↦ z.1 (⟨e, he, rfl⟩, i)) hδx0)
  · exact congrArg (fun ψ : Flow (G.smoothing S) A ↦ ψ (⟨e, he⟩, i)) hpush

variable (G A)

/-- Induced smoothing homomorphism on Kirchhoff flows
`Flow.kerDiv G A →+ Flow.kerDiv (G.smoothing S) A`. -/
@[expose] def smoothingPushforwardKerDiv (S : Finset G.Edge) :
    kerDiv G A →+ kerDiv (G.smoothing S) A :=
  ⟨⟨fun φ ↦ ⟨φ.1.smoothingPushforward S, mem_kerDiv_iff.mpr (by simp [mem_kerDiv_iff.mp φ.2])⟩,
    Subtype.ext (map_zero (smoothingPushforwardHom S))⟩,
    fun _ _ ↦ Subtype.ext (map_add (smoothingPushforwardHom S) _ _)⟩

variable {G A}

/-- Smoothing flow pushforward is surjective on Kirchhoff homology `Flow.kerDiv`. -/
theorem surjective_smoothingPushforwardKerDiv (S : Finset G.Edge) :
    Function.Surjective (smoothingPushforwardKerDiv G A S) := fun ⟨φ', hφ'⟩ ↦ by
  obtain ⟨⟨φ, hφ⟩, heq⟩ := surjective_smoothingPushforward_fiber S (0 : G.Vertex → A)
    ⟨φ', by simpa using mem_kerDiv_iff.mp hφ'⟩
  have hval : φ.smoothingPushforward S = φ' := congrArg Subtype.val heq
  exact ⟨⟨φ, mem_kerDiv_iff.mpr hφ⟩, Subtype.ext hval⟩

/-- Smoothing flow pushforward is bijective on `Flow.kerDiv` when `firstBetti` is preserved. -/
theorem bijective_smoothingPushforwardKerDiv_of_firstBetti_eq (S : Finset G.Edge)
    (hbetti : (G.smoothing S).firstBetti = G.firstBetti) :
    Function.Bijective (smoothingPushforwardKerDiv G A S) := by
  refine ⟨fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq ↦ ?_, surjective_smoothingPushforwardKerDiv S⟩
  have hval : φ₁.smoothingPushforward S = φ₂.smoothingPushforward S := congrArg Subtype.val heq
  exact Subtype.ext (congrArg Subtype.val
    ((bijective_smoothingPushforward_fiber_of_firstBetti_eq (A := A) S hbetti 0).1
      (a₁ := ⟨φ₁, mem_kerDiv_iff.mp h₁⟩) (a₂ := ⟨φ₂, mem_kerDiv_iff.mp h₂⟩) (Subtype.ext hval)))

end RankAndSurjectivity
end Flow

/-! ### 6. Half-edge isomorphisms, flow transport, and `HalfEdgeAut` action -/

section HalfEdgeIso
variable {ι : Type v}

/-- A **half-edge isomorphism** between dual graphs `G` and `H` consists of bijections of vertices
and edges with branch permutations intertwining `endpoint`, preserving genera and markings. -/
@[ext] structure HalfEdgeIso (G : DualGraph.{u, v} ι) (H : DualGraph.{u', v} ι) where
  /-- Bijection of vertex types. -/
  vertexEquiv : G.Vertex ≃ H.Vertex
  /-- Bijection of edge types. -/
  edgeEquiv : G.Edge ≃ H.Edge
  /-- Local branch permutation at each edge of `G`. -/
  branchPerm : G.Edge → Equiv.Perm (Fin 2)
  /-- Compatibility with `endpoint` along `edgeEquiv` and `branchPerm`. -/
  endpoint_edgeEquiv (e : G.Edge) (i : Fin 2) :
    H.endpoint (edgeEquiv e) (branchPerm e i) = vertexEquiv (G.endpoint e i)
  /-- Preservation of vertex genera. -/
  genus_vertexEquiv (v : G.Vertex) : H.genus (vertexEquiv v) = G.genus v
  /-- Preservation of marked legs. -/
  vertexEquiv_marking (a : ι) : vertexEquiv (G.marking a) = H.marking a

attribute [simp] HalfEdgeIso.endpoint_edgeEquiv HalfEdgeIso.genus_vertexEquiv
  HalfEdgeIso.vertexEquiv_marking

namespace HalfEdgeIso
variable {G : DualGraph.{u, v} ι} {H : DualGraph.{u', v} ι} {K : DualGraph.{u'', v} ι}

private lemma perm_fin_two_rev (τ : Equiv.Perm (Fin 2)) (i : Fin 2) : τ i.rev = (τ i).rev :=
  (Fin.fin_two_eq_or_eq_rev (τ i) (τ i.rev)).resolve_left
    (τ.injective.ne (by fin_cases i <;> decide))

/-- Identity half-edge isomorphism `HalfEdgeIso G G`. -/
@[expose, simps] def refl (G : DualGraph.{u, v} ι) : HalfEdgeIso G G :=
  ⟨.refl _, .refl _, fun _ ↦ 1, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inverse half-edge isomorphism. -/
@[expose, simps] def symm (f : HalfEdgeIso G H) : HalfEdgeIso H G :=
  ⟨f.vertexEquiv.symm, f.edgeEquiv.symm, fun e ↦ (f.branchPerm (f.edgeEquiv.symm e))⁻¹,
    fun e i ↦ f.vertexEquiv.injective <| by
      simpa using (f.endpoint_edgeEquiv (f.edgeEquiv.symm e)
        ((f.branchPerm (f.edgeEquiv.symm e))⁻¹ i)).symm,
    fun v ↦ by simpa using (f.genus_vertexEquiv (f.vertexEquiv.symm v)).symm,
    fun _ ↦ f.vertexEquiv.injective (by simp)⟩

/-- Composition of half-edge isomorphisms. -/
@[expose, simps] def trans (f : HalfEdgeIso G H) (g : HalfEdgeIso H K) : HalfEdgeIso G K :=
  ⟨f.vertexEquiv.trans g.vertexEquiv, f.edgeEquiv.trans g.edgeEquiv,
    fun e ↦ g.branchPerm (f.edgeEquiv e) * f.branchPerm e,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Forgetful map from `HalfEdgeIso G H` to `G.Iso H`. -/
@[expose] def toIso (f : HalfEdgeIso G H) : G.Iso H where
  vertexEquiv := f.vertexEquiv
  edgeEquiv := f.edgeEquiv
  ends_edgeEquiv e := by
    rw [ends_def, ends_def, Sym2.map_mk, ← f.endpoint_edgeEquiv e 0,
      ← f.endpoint_edgeEquiv e 1, Sym2.eq_iff]
    have hne : f.branchPerm e 0 ≠ f.branchPerm e 1 := (f.branchPerm e).injective.ne (by decide)
    have hor : (f.branchPerm e 0 = 0 ∧ f.branchPerm e 1 = 1) ∨
        (f.branchPerm e 0 = 1 ∧ f.branchPerm e 1 = 0) := by omega
    rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
  genus_vertexEquiv := f.genus_vertexEquiv
  vertexEquiv_marking := f.vertexEquiv_marking

/-- Every dual-graph isomorphism `G.Iso H` lifts to a `HalfEdgeIso G H`. -/
theorem surjective_toIso : Function.Surjective (HalfEdgeIso.toIso (G := G) (H := H)) := by
  intro ψ
  have hex : ∀ e : G.Edge, ∃ τ : Equiv.Perm (Fin 2), ∀ i : Fin 2,
      H.endpoint (ψ.edgeEquiv e) (τ i) = ψ.vertexEquiv (G.endpoint e i) := fun e ↦ by
    obtain ⟨j, hj0, hj1⟩ := ψ.exists_endpoint_edgeEquiv e 0
    fin_cases j
    · refine ⟨1, fun i ↦ ?_⟩; fin_cases i; exacts [hj0, hj1]
    · refine ⟨Fin.revPerm, fun i ↦ ?_⟩; fin_cases i; exacts [hj0, hj1]
  choose τ hτ using hex
  exact ⟨⟨ψ.vertexEquiv, ψ.edgeEquiv, τ, hτ, ψ.genus_vertexEquiv, ψ.vertexEquiv_marking⟩,
    by ext <;> rfl⟩

/-- Equivalence `HalfEdgeIso G G ≃ HalfEdgeAut G`. -/
@[expose] def equivHalfEdgeAut (G : DualGraph.{u, v} ι) : HalfEdgeIso G G ≃ HalfEdgeAut G :=
  ⟨fun f ↦ ⟨f.vertexEquiv, f.edgeEquiv, f.branchPerm, f.endpoint_edgeEquiv,
      f.genus_vertexEquiv, f.vertexEquiv_marking⟩,
    fun α ↦ ⟨α.vertexEquiv, α.edgeEquiv, α.branchPerm, α.endpoint_edgeEquiv,
      α.genus_vertexEquiv, α.vertexEquiv_marking⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Transport of `A`-flows along a half-edge isomorphism `f : HalfEdgeIso G H`. -/
@[expose] def mapFlow (f : HalfEdgeIso G H) {A : Type w} [AddCommGroup A] :
    Flow G A ≃+ Flow H A where
  toFun φ := ⟨fun p ↦ φ (f.edgeEquiv.symm p.1, (f.branchPerm (f.edgeEquiv.symm p.1)).symm p.2),
    fun e i ↦ by rw [perm_fin_two_rev]; exact φ.add_rev (f.edgeEquiv.symm e) _⟩
  invFun ψ := ⟨fun p ↦ ψ (f.edgeEquiv p.1, f.branchPerm p.1 p.2),
    fun e i ↦ by rw [perm_fin_two_rev]; exact ψ.add_rev (f.edgeEquiv e) _⟩
  left_inv φ := by ext ⟨e, i⟩; change φ _ = φ (e, i); simp
  right_inv ψ := by ext ⟨e', j⟩; change ψ _ = ψ (e', j); simp
  map_add' _ _ := by ext ⟨e', j⟩; rfl

@[simp, grind =] theorem mapFlow_apply (f : HalfEdgeIso G H) {A : Type w} [AddCommGroup A]
    (φ : Flow G A) (e : G.Edge) (i : Fin 2) :
    f.mapFlow φ (f.edgeEquiv e, f.branchPerm e i) = φ (e, i) := by
  change φ (f.edgeEquiv.symm (f.edgeEquiv e),
    (f.branchPerm (f.edgeEquiv.symm (f.edgeEquiv e))).symm (f.branchPerm e i)) = φ (e, i)
  simp

@[simp, grind =] lemma mapFlow_symm (f : HalfEdgeIso G H) (A : Type w) [AddCommGroup A] :
    (f.mapFlow (A := A)).symm = f.symm.mapFlow := by
  ext ψ ⟨e, i⟩
  change ψ (f.edgeEquiv e, f.branchPerm e i) =
    ψ (f.symm.edgeEquiv.symm e, (f.symm.branchPerm (f.symm.edgeEquiv.symm e)).symm i)
  simp [Equiv.Perm.inv_def]

lemma mapFlow_refl (G : DualGraph.{u, v} ι) {A : Type w} [AddCommGroup A] (φ : Flow G A) :
    (refl G).mapFlow φ = φ := by
  ext ⟨e, i⟩
  simpa using (refl G).mapFlow_apply φ e i

lemma mapFlow_trans (f : HalfEdgeIso G H) (g : HalfEdgeIso H K) {A : Type w} [AddCommGroup A]
    (φ : Flow G A) : (f.trans g).mapFlow φ = g.mapFlow (f.mapFlow φ) := by
  ext ⟨e', j⟩
  obtain ⟨e, rfl⟩ := (f.trans g).edgeEquiv.surjective e'
  obtain ⟨i, rfl⟩ := ((f.trans g).branchPerm e).surjective j
  rw [mapFlow_apply]
  simp [mapFlow_apply]

/-- **Divisor equivariance under half-edge isomorphisms:**
$\mathrm{div}(f_*(\varphi))(f_V(v)) = \mathrm{div}(\varphi)(v)$. -/
@[simp, grind =] theorem div_mapFlow (f : HalfEdgeIso G H) {A : Type w} [AddCommGroup A]
    (φ : Flow G A) (v : G.Vertex) : (f.mapFlow φ).div (f.vertexEquiv v) = φ.div v := by
  rw [Flow.div_def, Flow.div_def, sum_filter, sum_filter]
  refine (Fintype.sum_equiv
    ⟨fun p ↦ (f.edgeEquiv p.1, f.branchPerm p.1 p.2),
      fun q ↦ (f.edgeEquiv.symm q.1, (f.branchPerm (f.edgeEquiv.symm q.1)).symm q.2),
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩ _ _ fun ⟨e, i⟩ ↦ ?_).symm
  simp only [Equiv.coe_fn_mk, ← perm_fin_two_rev, f.endpoint_edgeEquiv,
    f.vertexEquiv.apply_eq_iff_eq, f.mapFlow_apply]

end HalfEdgeIso
end HalfEdgeIso

namespace HalfEdgeAut
variable {ι : Type v} {G : DualGraph.{u, v} ι} {A : Type w} [AddCommGroup A]

/-- View a `HalfEdgeAut G` as a self `HalfEdgeIso G G`. -/
@[expose] def toHalfEdgeIso (α : HalfEdgeAut G) : HalfEdgeIso G G :=
  (HalfEdgeIso.equivHalfEdgeAut G).symm α

/-- Distributive action of `HalfEdgeAut G` on `Flow G A` by half-edge transport. -/
instance instDistribMulActionFlow : DistribMulAction (HalfEdgeAut G) (Flow G A) where
  smul α φ := α.toHalfEdgeIso.mapFlow φ
  one_smul φ := HalfEdgeIso.mapFlow_refl G φ
  mul_smul α β φ := by
    change (α * β).toHalfEdgeIso.mapFlow φ = α.toHalfEdgeIso.mapFlow (β.toHalfEdgeIso.mapFlow φ)
    have hcomp : (α * β).toHalfEdgeIso = β.toHalfEdgeIso.trans α.toHalfEdgeIso := by ext x <;> rfl
    rw [hcomp, HalfEdgeIso.mapFlow_trans]
  smul_zero _ := map_zero _
  smul_add _ φ ψ := map_add _ φ ψ

@[simp, grind =] theorem smul_flow_apply (α : HalfEdgeAut G) (φ : Flow G A) (e : G.Edge)
    (i : Fin 2) : (α • φ) (α.edgeEquiv e, α.branchPerm e i) = φ (e, i) :=
  HalfEdgeIso.mapFlow_apply α.toHalfEdgeIso φ e i

@[simp, grind =] theorem div_smul_flow (α : HalfEdgeAut G) (φ : Flow G A) (v : G.Vertex) :
    (α • φ).div (α.vertexEquiv v) = φ.div v := HalfEdgeIso.div_mapFlow α.toHalfEdgeIso φ v

@[simp, grind =] theorem div_smul_flow_eq_zero_iff (α : HalfEdgeAut G) (φ : Flow G A) :
    (α • φ).div = 0 ↔ φ.div = 0 := by
  refine ⟨fun h ↦ funext fun v ↦ ?_, fun h ↦ funext fun w ↦ ?_⟩
  · rw [← div_smul_flow α φ v, h]; rfl
  · obtain ⟨v, rfl⟩ := α.vertexEquiv.surjective w; rw [div_smul_flow, h]; rfl

/-- The `HalfEdgeAut G` action preserves Kirchhoff homology `Flow.kerDiv G A`. -/
@[grind =] theorem smul_mem_kerDiv_iff (α : HalfEdgeAut G) (φ : Flow G A) :
    α • φ ∈ Flow.kerDiv G A ↔ φ ∈ Flow.kerDiv G A := by
  simp

end HalfEdgeAut

/-! ### 7. Concrete `[Nontrivial]` witnesses -/

namespace Flow
section Witnesses

/-- Positive `[Nontrivial]` witness: `Flow (singleLoopGraph 0) ℤ` is nontrivial. -/
scoped instance instNontrivialSingleLoopGraphInt : Nontrivial (Flow (singleLoopGraph 0) ℤ) :=
  ⟨⟨0, equivFunOfOrientation (singleLoopGraph 0) ℤ (fun _ ↦ 1), fun h ↦
    one_ne_zero (DFunLike.congr_fun h (0, 0)).symm⟩⟩

/-- Positive `[Nontrivial]` `2`-torsion witness on `singleLoopGraph 0`. -/
theorem singleLoopGraph_zmod_two_flip_fixed_witness :
    let flip : HalfEdgeAut (singleLoopGraph 0) :=
      ⟨1, 1, fun _ ↦ Fin.revPerm, fun _ _ ↦ rfl, fun _ ↦ rfl, fun a ↦ Empty.elim a⟩
    ∃ φ : Flow (singleLoopGraph 0) (ZMod 2),
      φ ≠ 0 ∧ φ ∈ kerDiv (singleLoopGraph 0) (ZMod 2) ∧ flip • φ = φ ∧
        Nat.card (kerDiv (singleLoopGraph 0) (ZMod 2)) = 2 := by
  dsimp only
  let flip : HalfEdgeAut (singleLoopGraph 0) :=
    ⟨1, 1, fun _ ↦ Fin.revPerm, fun _ _ ↦ rfl, fun _ ↦ rfl, fun a ↦ Empty.elim a⟩
  let φ : Flow (singleLoopGraph 0) (ZMod 2) := ⟨fun _ ↦ 1, fun _ _ ↦ by decide⟩
  refine ⟨φ, fun h ↦ absurd (DFunLike.congr_fun h (0, 0)) (by decide), ?_, ?_, ?_⟩
  · rw [mem_kerDiv_iff]; ext v; fin_cases v; decide
  · ext ⟨e, i⟩
    fin_cases e
    have h0 := HalfEdgeAut.smul_flow_apply flip φ 0 i.rev
    change (flip • φ) (0, i.rev.rev) = φ (0, i.rev) at h0
    rw [Fin.rev_rev] at h0
    exact h0
  · rw [card_kerDiv, Nat.card_zmod, firstBetti_def]; simp

/-- Negative `ℤ`-torsion-free witness on `singleLoopGraph 0`. -/
theorem singleLoopGraph_int_flip_fixed_eq_zero (φ : Flow (singleLoopGraph 0) ℤ)
    (hfix : (⟨1, 1, fun _ ↦ Fin.revPerm, fun _ _ ↦ rfl, fun _ ↦ rfl, fun a ↦ Empty.elim a⟩ :
      HalfEdgeAut (singleLoopGraph 0)) • φ = φ) : φ = 0 := by
  let flip : HalfEdgeAut (singleLoopGraph 0) :=
    ⟨1, 1, fun _ ↦ Fin.revPerm, fun _ _ ↦ rfl, fun _ ↦ rfl, fun a ↦ Empty.elim a⟩
  have h01 : φ (0, 0) = φ (0, 1) :=
    (HalfEdgeAut.smul_flow_apply flip φ 0 0).symm.trans (DFunLike.congr_fun hfix (0, 1))
  have h2 : φ (0, 0) + φ (0, 1) = 0 := φ.add_rev 0 0
  have hz : φ (0, 0) = 0 := by omega
  ext ⟨e, i⟩
  fin_cases e
  fin_cases i
  exacts [hz, h01.symm.trans hz]

/-- Tree witness on `[Nontrivial]` two-vertex `bridgeGraph 1 1`. -/
theorem subsingleton_kerDiv_bridgeGraph :
    Subsingleton (kerDiv (bridgeGraph 1 1) ℤ) ∧ Nontrivial (Flow (bridgeGraph 1 1) ℤ) :=
  ⟨subsingleton_kerDiv_of_firstBetti_eq_zero (bridgeGraph 1 1) (by rw [firstBetti_def]; decide),
    ⟨⟨0, equivFunOfOrientation (bridgeGraph 1 1) ℤ (fun _ ↦ 1), fun h ↦
      one_ne_zero (DFunLike.congr_fun h (0, 0)).symm⟩⟩⟩

/-- Positive and negative `Flow.div` realizability witnesses on `cycle 3`. -/
theorem cycle_three_div_witness_and_non_deg_zero :
    (∃ φ : Flow (cycle 3) ℤ,
      φ.div = Pi.single (0 : (cycle 3).Vertex) 1 - Pi.single (2 : (cycle 3).Vertex) 1) ∧
      ¬ ∃ φ : Flow (cycle 3) ℤ, φ.div = Pi.single (0 : (cycle 3).Vertex) 1 := by
  refine ⟨⟨equivFunOfOrientation (cycle 3) ℤ (fun e ↦ if e = 2 then 1 else 0), ?_⟩, fun h ↦ ?_⟩
  · ext v; fin_cases v <;> decide
  · have hdeg := (exists_flow_div_eq (cycle 3) ℤ).mp h
    rw [divDegOf_single] at hdeg
    exact one_ne_zero hdeg

/-- Edge-contraction lifting witness on `cycle 3`. -/
theorem cycle_three_smoothing_witness :
    Function.Bijective
        (smoothingPushforwardKerDiv (cycle 3) (ZMod 2) {(0 : (cycle 3).Edge)}) ∧
      ¬ Function.Injective (smoothingPushforwardKerDiv (cycle 3) (ZMod 2)
        (Finset.univ : Finset (cycle 3).Edge)) := by
  refine ⟨bijective_smoothingPushforwardKerDiv_of_firstBetti_eq {(0 : (cycle 3).Edge)}
      (firstBetti_smoothing_singleton_of_ne (by decide)), fun hinj ↦ ?_⟩
  have hsub := subsingleton_kerDiv_of_firstBetti_eq_zero
    ((cycle 3).smoothing (Finset.univ : Finset (cycle 3).Edge)) (A := ZMod 2) (by
      have := ((cycle 3).smoothing (Finset.univ : Finset (cycle 3).Edge)).firstBetti_add_card_vertex
      have := (cycle 3).card_vertex_smoothing_univ
      have hE := (cycle 3).card_edge_smoothing (Finset.univ : Finset (cycle 3).Edge)
      rw [card_univ] at hE
      omega)
  have hcard : Nat.card (kerDiv (cycle 3) (ZMod 2)) = 2 := by
    rw [card_kerDiv, Nat.card_zmod, firstBetti_def]
    simp
  have hle : Nat.card (kerDiv (cycle 3) (ZMod 2)) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ hinj (Subsingleton.elim _ _)⟩
  omega

end Witnesses
end Flow
end DualGraph
end TauCeti
