module

public import PaperLib.Combinatorics.Graph.Serre.GaloisCover
public import PaperLib.Combinatorics.Graph.Serre.Laplacian
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Twisted Adjacency Operators, Bass's Determinant Identity, and Artin–Ihara L-Series

For Serre multigraphs (`TauCeti.SerreGraph`) permitting undirected loops and parallel edges, this
module develops under standard Lean axioms: deck-shift (`Hom.sigmaAdjMatrix`), character-twisted
(`Hom.twistedAdjMatrix`), and gain-weighted (`gainTwistedAdjMatrix`) adjacency matrices; Ihara and
Artin–Ihara reciprocal polynomials (`gainIharaPoly`, `iharaPoly`, `Hom.artinIharaPoly`), section
independence on Galois covers, and `Hom.IsGaloisCover.artinIharaPoly`; and Hashimoto's dart
operator (`dartHashimotoMatrix`, `hashimotoPoly`), Bass's three-term determinant identity, and
formal power-series units `gainIharaLSeries`, `iharaZetaSeries`, and
`Hom.IsGaloisCover.artinIharaLSeries`.
-/

public section
open scoped BigOperators Matrix
universe u v w x z

namespace TauCeti.SerreGraph

/-! ### 1. Deck-Shift, Character-Twisted, and Gain-Weighted Adjacency Matrices -/

section TwistedAdjacency
variable {Y : SerreGraph.{u, v}} {X : SerreGraph.{w, x}}

/-- Deck-shifted adjacency matrix of `f : Y.Hom X` with `(u, v)` entry
`Y.dartCountBetween (w u) (σ.1 • w v)`. -/
noncomputable def Hom.sigmaAdjMatrix (f : Y.Hom X) (w : X.V → Y.V) (σ : f.deckSubgroup)
    (R : Type*) [NatCast R] : Matrix X.V X.V R :=
  Matrix.of fun u v ↦ (Y.dartCountBetween (w u) (σ.1 • w v) : R)

theorem Hom.sigmaAdjMatrix_def (f : Y.Hom X) (w : X.V → Y.V) (σ : f.deckSubgroup) (R : Type*)
    [NatCast R] : f.sigmaAdjMatrix w σ R =
      Matrix.of fun u v ↦ (Y.dartCountBetween (w u) (σ.1 • w v) : R) := by rfl

@[simp, grind =] theorem Hom.sigmaAdjMatrix_apply (f : Y.Hom X) (w : X.V → Y.V) (σ : f.deckSubgroup)
    (R : Type*) [NatCast R] (u v : X.V) :
    f.sigmaAdjMatrix w σ R u v = (Y.dartCountBetween (w u) (σ.1 • w v) : R) := by rfl

theorem Hom.sigmaAdjMatrix_apply_same_one (f : Y.Hom X) (w : X.V → Y.V) (R : Type*) [Semiring R]
    (u : X.V) : f.sigmaAdjMatrix w 1 R u u =
      2 * (Nat.card {q : Y.Edge // Y.edgeEnds q = s(w u, w u)} : R) := by
  rw [Hom.sigmaAdjMatrix_apply, Subgroup.coe_one, one_smul,
    Y.dartCountBetween_self_eq_two_mul_card_loopEdges]; push_cast; rfl

theorem Hom.IsGaloisCover.section_ne_smul_of_ne_or_ne_one {f : Y.Hom X} (hf : f.IsGaloisCover)
    {w : X.V → Y.V} (hw : ∀ v, f.mapV (w v) = v) {u v : X.V} {σ : f.deckSubgroup}
    (h : u ≠ v ∨ σ ≠ 1) : w u ≠ σ.1 • w v := by
  intro heq; have huv : u = v := (hw u).symm.trans
    ((congrArg f.mapV heq).trans ((f.mapV_smul_of_mem_deckSubgroup σ.2 (w v)).trans (hw v)))
  subst huv; exact h.elim (· rfl) (· (Subtype.ext
    (hf.isCover.eq_one_of_mem_deckSubgroup_of_smul_eq hf.connected σ.2 heq.symm)))

theorem Hom.IsGaloisCover.sigmaAdjMatrix_apply_of_ne_or_ne_one {f : Y.Hom X} (hf : f.IsGaloisCover)
    {w : X.V → Y.V} (hw : ∀ v, f.mapV (w v) = v) (R : Type*) [NatCast R] {u v : X.V}
    {σ : f.deckSubgroup} (h : u ≠ v ∨ σ ≠ 1) : f.sigmaAdjMatrix w σ R u v =
      (Nat.card {q : Y.Edge // Y.edgeEnds q = s(w u, σ.1 • w v)} : R) := by
  rw [Hom.sigmaAdjMatrix_apply,
    Y.dartCountBetween_eq_card_edges_of_ne (hf.section_ne_smul_of_ne_or_ne_one hw h)]

/-- Explicit loop/link piecewise characterization of `sigmaAdjMatrix` for a Galois cover `f`. -/
theorem Hom.IsGaloisCover.sigmaAdjMatrix_apply_ite {f : Y.Hom X} (hf : f.IsGaloisCover)
    [DecidableEq X.V] [DecidableEq f.deckSubgroup] {w : X.V → Y.V} (hw : ∀ v, f.mapV (w v) = v)
    (R : Type*) [Semiring R] (u v : X.V) (σ : f.deckSubgroup) : f.sigmaAdjMatrix w σ R u v =
      if u = v ∧ σ = 1 then 2 * (Nat.card {q : Y.Edge // Y.edgeEnds q = s(w u, w u)} : R)
      else (Nat.card {q : Y.Edge // Y.edgeEnds q = s(w u, σ.1 • w v)} : R) := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact f.sigmaAdjMatrix_apply_same_one w R u
  · exact hf.sigmaAdjMatrix_apply_of_ne_or_ne_one hw R (not_and_or.mp h)

/-- Character-twisted adjacency matrix `A_ψ = ∑_{σ ∈ Gal(Y/X)} ψ(σ) A_σ` of `f : Y.Hom X`. -/
noncomputable def Hom.twistedAdjMatrix (f : Y.Hom X) [Fintype f.deckSubgroup] (w : X.V → Y.V)
    {R : Type*} [CommSemiring R] (ψ : f.deckSubgroup →* R) : Matrix X.V X.V R :=
  ∑ σ : f.deckSubgroup, ψ σ • f.sigmaAdjMatrix w σ R

theorem Hom.twistedAdjMatrix_def (f : Y.Hom X) [Fintype f.deckSubgroup] (w : X.V → Y.V)
    {R : Type*} [CommSemiring R] (ψ : f.deckSubgroup →* R) :
    f.twistedAdjMatrix w ψ = ∑ σ : f.deckSubgroup, ψ σ • f.sigmaAdjMatrix w σ R := by rfl

@[simp, grind =] theorem Hom.twistedAdjMatrix_apply (f : Y.Hom X) [Fintype f.deckSubgroup]
    (w : X.V → Y.V) {R : Type*} [CommSemiring R] (ψ : f.deckSubgroup →* R) (u v : X.V) :
    f.twistedAdjMatrix w ψ u v =
      ∑ σ : f.deckSubgroup, ψ σ * (Y.dartCountBetween (w u) (σ.1 • w v) : R) := by
  simp [Hom.twistedAdjMatrix_def, Matrix.sum_apply, smul_eq_mul]

theorem Hom.IsCover.sum_fiber_dartCountBetween_eq {f : Y.Hom X} (hf : f.IsCover) [Finite Y.E]
    {u v : X.V} {y₀ : Y.V} (hy₀ : f.mapV y₀ = u) [Fintype {y : Y.V // f.mapV y = v}] :
    ∑ y : {y : Y.V // f.mapV y = v}, Y.dartCountBetween y₀ y.1 = X.dartCountBetween u v := by
  classical have : Finite X.E := Finite.of_surjective f.mapE hf.mapE_surjective
  let eqv : (Σ y : {y : Y.V // f.mapV y = v}, {d : Y.E // Y.src d = y₀ ∧ Y.tgt d = y.1}) ≃
      {e : X.E // X.src e = u ∧ X.tgt e = v} :=
    ⟨fun ⟨y, d⟩ ↦ ⟨f.mapE d.1, (f.map_src d.1).trans (d.2.1.symm ▸ hy₀), by
        rw [← X.src_rev, ← f.map_rev, f.map_src, Y.src_rev, d.2.2, y.2]⟩,
     fun ⟨e, hs, ht⟩ ↦ let d := hf.liftDart y₀ (hs.trans hy₀.symm)
        ⟨⟨Y.tgt d, (hf.mapV_tgt_liftDart y₀ (hs.trans hy₀.symm)).trans ht⟩,
          ⟨d, hf.src_liftDart y₀ (hs.trans hy₀.symm), rfl⟩⟩,
     fun ⟨⟨y, hy⟩, ⟨d, hs, ht⟩⟩ ↦ by
        have hd := hf.eq_liftDart (((f.map_src d).trans (hs.symm ▸ hy₀)).trans hy₀.symm) hs rfl
        ext1; · exact Subtype.ext ((congrArg Y.tgt hd).symm.trans ht)
        · exact hd.symm,
     fun ⟨e, hs, _⟩ ↦ Subtype.ext (hf.mapE_liftDart y₀ (hs.trans hy₀.symm))⟩
  let _ : ∀ y : {y : Y.V // f.mapV y = v}, Fintype {d : Y.E // Y.src d = y₀ ∧ Y.tgt d = y.1} :=
    fun _ ↦ Fintype.ofFinite _
  let _ : Fintype {e : X.E // X.src e = u ∧ X.tgt e = v} := Fintype.ofFinite _
  exact (Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card).trans
    (Fintype.card_sigma.symm.trans ((Fintype.card_congr eqv).trans Nat.card_eq_fintype_card.symm))

theorem Hom.IsGaloisCover.twistedAdjMatrix_one {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Fintype f.deckSubgroup] [Finite Y.E] {w : X.V → Y.V} (hw : ∀ v, f.mapV (w v) = v)
    (R : Type*) [CommSemiring R] :
    f.twistedAdjMatrix w (1 : f.deckSubgroup →* R) = X.adjacencyMatrix R :=
  by ext u v; rw [Hom.twistedAdjMatrix_apply, X.adjacencyMatrix_apply]
     let eqv : f.deckSubgroup ≃ {y : Y.V // f.mapV y = v} := Equiv.ofBijective
       (fun σ ↦ ⟨σ.1 • w v, (f.mapV_smul_of_mem_deckSubgroup σ.2 (w v)).trans (hw v)⟩)
       ⟨fun σ₁ _ h ↦ (hf.existsUnique_deck_of_mapV_eq
           (f.mapV_smul_of_mem_deckSubgroup σ₁.2 (w v)).symm).unique rfl
             (congrArg Subtype.val h).symm,
        fun ⟨y, hy⟩ ↦ let ⟨σ, hσ, _⟩ := hf.existsUnique_deck_of_mapV_eq ((hw v).trans hy.symm)
          ⟨σ, Subtype.ext hσ⟩⟩
     let _ : Fintype {y : Y.V // f.mapV y = v} := Fintype.ofEquiv f.deckSubgroup eqv
     have hsum := (Fintype.sum_equiv eqv (fun σ ↦ Y.dartCountBetween (w u) (σ.1 • w v))
       (fun y ↦ Y.dartCountBetween (w u) y.1) fun _ ↦ rfl).trans
       (hf.isCover.sum_fiber_dartCountBetween_eq (hw u))
     simp [← hsum]

/-- Gain-weighted adjacency matrix of `X` for an `R`-valued dart weight `ω : X.E → R`. -/
noncomputable def gainTwistedAdjMatrix (X : SerreGraph.{w, x}) {R : Type*} [AddCommMonoid R]
    (ω : X.E → R) : Matrix X.V X.V R :=
  Matrix.of fun u v ↦ ∑ᶠ e : {e : X.E // X.src e = u ∧ X.tgt e = v}, ω e.1

theorem gainTwistedAdjMatrix_def (X : SerreGraph.{w, x}) {R : Type*} [AddCommMonoid R]
    (ω : X.E → R) : X.gainTwistedAdjMatrix ω =
      Matrix.of fun u v ↦ ∑ᶠ e : {e : X.E // X.src e = u ∧ X.tgt e = v}, ω e.1 := by rfl

@[simp, grind =] theorem gainTwistedAdjMatrix_apply (X : SerreGraph.{w, x}) {R : Type*}
    [AddCommMonoid R] (ω : X.E → R) (u v : X.V) :
    X.gainTwistedAdjMatrix ω u v = ∑ᶠ e : {e : X.E // X.src e = u ∧ X.tgt e = v}, ω e.1 := by rfl

theorem gainTwistedAdjMatrix_apply_sum (X : SerreGraph.{w, x}) {R : Type*} [AddCommMonoid R]
    (ω : X.E → R) (u v : X.V) [Fintype {e : X.E // X.src e = u ∧ X.tgt e = v}] :
    X.gainTwistedAdjMatrix ω u v = ∑ e : {e : X.E // X.src e = u ∧ X.tgt e = v}, ω e.1 :=
  finsum_eq_sum_of_fintype _

theorem gainTwistedAdjMatrix_apply_filter (X : SerreGraph.{w, x}) [Fintype X.E] [DecidableEq X.V]
    {R : Type*} [AddCommMonoid R] (ω : X.E → R) (u v : X.V) : X.gainTwistedAdjMatrix ω u v =
      ∑ e : X.E, if X.src e = u ∧ X.tgt e = v then ω e else 0 := by
  rw [X.gainTwistedAdjMatrix_apply_sum ω u v, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun _ ↦ by simp) ω).symm

@[simp, grind =] theorem gainTwistedAdjMatrix_one (X : SerreGraph.{w, x}) [Finite X.E] (R : Type*)
    [AddCommMonoidWithOne R] : X.gainTwistedAdjMatrix (fun _ ↦ (1 : R)) = X.adjacencyMatrix R := by
  ext u v; let _ : Fintype {e : X.E // X.src e = u ∧ X.tgt e = v} := Fintype.ofFinite _
  rw [X.gainTwistedAdjMatrix_apply_sum, X.adjacencyMatrix_apply, dartCountBetween_def,
    Finset.sum_const, Finset.card_univ, nsmul_one, Nat.card_eq_fintype_card]

theorem map_gainTwistedAdjMatrix (X : SerreGraph.{w, x}) [Finite X.E] {R S : Type*}
    [AddCommMonoid R] [AddCommMonoid S] {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S]
    (φ : F) (ω : X.E → R) : (X.gainTwistedAdjMatrix ω).map φ = X.gainTwistedAdjMatrix (φ ∘ ω) := by
  ext u v; let _ : Fintype {e : X.E // X.src e = u ∧ X.tgt e = v} := Fintype.ofFinite _
  rw [Matrix.map_apply, X.gainTwistedAdjMatrix_apply_sum, X.gainTwistedAdjMatrix_apply_sum, map_sum]
  rfl

theorem twistedAdjMatrix_derivedProj_eq_gainTwistedAdjMatrix {G : Type z} [Group G] [Finite G]
    [Finite X.E] {β : X.E → G} (hβ : X.IsGainAssignment β)
    (hconn : (X.derivedGraph β hβ).Connected) [Fintype (X.derivedProj hβ).deckSubgroup]
    {R : Type*} [CommSemiring R] (χ : G →* R) :
    (X.derivedProj hβ).twistedAdjMatrix (fun v ↦ ((1 : G), v))
      (χ.comp (X.derivedDeckMulEquiv hβ hconn).symm.toMonoidHom) =
        X.gainTwistedAdjMatrix (fun e ↦ χ (β e)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; ext u v
  let _ : Fintype {e : X.E // X.src e = u ∧ X.tgt e = v} := Fintype.ofFinite _
  let sec : X.V → (X.derivedGraph β hβ).V := fun x ↦ ((1 : G), x)
  change (X.derivedProj hβ).twistedAdjMatrix sec _ u v = _
  rw [Hom.twistedAdjMatrix_apply, X.gainTwistedAdjMatrix_apply_sum]
  have hreind : ∑ σ : (X.derivedProj hβ).deckSubgroup,
      (χ.comp (X.derivedDeckMulEquiv hβ hconn).symm.toMonoidHom) σ *
        ((X.derivedGraph β hβ).dartCountBetween (sec u) (σ.1 • sec v) : R) =
      ∑ g : G, χ g * ((X.derivedGraph β hβ).dartCountBetween ((1 : G), u) (g, v) : R) := by
    refine (Fintype.sum_equiv (X.derivedDeckMulEquiv hβ hconn).toEquiv _ _ fun g ↦ ?_).symm
    have hsmul : (((X.derivedDeckMulEquiv hβ hconn).toEquiv g :
        (X.derivedProj hβ).deckSubgroup) : (X.derivedGraph β hβ).Aut) • sec v = (g, v) := by
      change X.derivedDeckHom hβ g • sec v = (g, v)
      rw [X.derivedDeckHom_smul_vertex]; exact Prod.ext (mul_one g) rfl
    rw [hsmul]; simp [sec]
  have hcard : ∀ g : G, (X.derivedGraph β hβ).dartCountBetween ((1 : G), u) (g, v) =
      Fintype.card {e : {e : X.E // X.src e = u ∧ X.tgt e = v} // β e.1 = g} := fun g ↦ by
    let eqv : {ge : (X.derivedGraph β hβ).E // (X.derivedGraph β hβ).src ge = ((1 : G), u) ∧
        (X.derivedGraph β hβ).tgt ge = (g, v)} ≃
        {e : {e : X.E // X.src e = u ∧ X.tgt e = v} // β e.1 = g} :=
      ⟨fun ⟨⟨g₀, e⟩, hs, ht⟩ ↦ ⟨⟨e, congrArg Prod.snd hs, congrArg Prod.snd ht⟩, by
          have hg₀ : g₀ = 1 := congrArg Prod.fst hs
          have hbg : g₀ * β e = g := congrArg Prod.fst ht; rwa [hg₀, one_mul] at hbg⟩,
       fun ⟨⟨e, hs, ht⟩, hbg⟩ ↦ ⟨((1 : G), e), Prod.ext rfl hs, Prod.ext (by simp [hbg]) ht⟩,
       fun ⟨⟨g₀, _⟩, hs, _⟩ ↦ by cases congrArg Prod.fst hs; rfl, fun _ ↦ rfl⟩
    rw [dartCountBetween_def, Nat.card_congr eqv, Nat.card_eq_fintype_card]
  rw [hreind]; simp_rw [hcard]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun e : {e : X.E // X.src e = u ∧ X.tgt e = v} ↦ β e.1)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]

theorem twistedAdjMatrix_derivedProj_apply {G : Type z} [Group G] [Finite G] [Finite X.E]
    {β : X.E → G} (hβ : X.IsGainAssignment β) (hconn : (X.derivedGraph β hβ).Connected)
    [Fintype (X.derivedProj hβ).deckSubgroup] {R : Type*} [CommSemiring R] (χ : G →* R)
    (u v : X.V) [Fintype {e : X.E // X.src e = u ∧ X.tgt e = v}] :
    (X.derivedProj hβ).twistedAdjMatrix (fun x ↦ ((1 : G), x))
      (χ.comp (X.derivedDeckMulEquiv hβ hconn).symm.toMonoidHom) u v =
        ∑ e : {e : X.E // X.src e = u ∧ X.tgt e = v}, χ (β e.1) := by
  rw [X.twistedAdjMatrix_derivedProj_eq_gainTwistedAdjMatrix hβ hconn χ,
    X.gainTwistedAdjMatrix_apply_sum]

theorem gainTwistedAdjMatrix_extendVoltage_apply {G : Type z} [Group G] [Finite X.E]
    {O : Set X.E} (hO : X.IsOrientation O) (α : O → G) {R : Type*} [AddCommMonoid R]
    (χ : G → R) (u v : X.V) [Fintype {s : O // X.src s.1 = u ∧ X.tgt s.1 = v}]
    [Fintype {s : O // X.src s.1 = v ∧ X.tgt s.1 = u}] :
    X.gainTwistedAdjMatrix (fun e ↦ χ (X.extendVoltage hO α e)) u v =
      (∑ s : {s : O // X.src s.1 = u ∧ X.tgt s.1 = v}, χ (α s)) +
        ∑ s : {s : O // X.src s.1 = v ∧ X.tgt s.1 = u}, χ ((α s)⁻¹) := by
  classical
  let _ : Fintype {e : X.E // X.src e = u ∧ X.tgt e = v} := Fintype.ofFinite _
  rw [X.gainTwistedAdjMatrix_apply_sum]
  let eqv : {e : X.E // X.src e = u ∧ X.tgt e = v} ≃
      {s : O // X.src s.1 = u ∧ X.tgt s.1 = v} ⊕ {s : O // X.src s.1 = v ∧ X.tgt s.1 = u} :=
    ⟨fun ⟨e, hs, ht⟩ ↦ if he : e ∈ O then Sum.inl ⟨⟨e, he⟩, hs, ht⟩
        else Sum.inr ⟨⟨X.rev e, (hO.mem_rev_iff X e).mpr he⟩,
          (X.src_rev e).trans ht, (X.tgt_rev e).trans hs⟩,
     Sum.elim (fun ⟨s, hs, ht⟩ ↦ ⟨s.1, hs, ht⟩)
        (fun ⟨s, hs, ht⟩ ↦ ⟨X.rev s.1, (X.src_rev s.1).trans ht, (X.tgt_rev s.1).trans hs⟩),
     fun ⟨e, _, _⟩ ↦ by by_cases he : e ∈ O <;> simp [he, X.rev_rev],
     fun x ↦ by rcases x with ⟨⟨e, he⟩, _, _⟩ | ⟨⟨e, he⟩, _, _⟩
       <;> simp [he, hO.rev_notMem_of_mem X e, X.rev_rev]⟩
  let g : {s : O // X.src s.1 = u ∧ X.tgt s.1 = v} ⊕ {s : O // X.src s.1 = v ∧ X.tgt s.1 = u} → R :=
    Sum.elim (fun s ↦ χ (α s.1)) (fun s ↦ χ ((α s.1)⁻¹))
  refine (Fintype.sum_equiv eqv _ g fun ⟨e₀, hs₀, ht₀⟩ ↦ ?_).trans (Fintype.sum_sum_type g)
  change χ (X.extendVoltage hO α e₀) = g (if he : e₀ ∈ O then Sum.inl ⟨⟨e₀, he⟩, hs₀, ht₀⟩
    else Sum.inr ⟨⟨X.rev e₀, (hO.mem_rev_iff X e₀).mpr he⟩,
      (X.src_rev e₀).trans ht₀, (X.tgt_rev e₀).trans hs₀⟩)
  split_ifs with he
  · exact congrArg χ (X.extendVoltage_of_mem hO α he)
  · exact congrArg χ (X.extendVoltage_of_notMem hO α he)

theorem twistedAdjMatrix_derivedProj_extendVoltage_apply {G : Type z} [Group G] [Finite G]
    [Finite X.E] {O : Set X.E} (hO : X.IsOrientation O) (α : O → G)
    (hconn : (X.derivedGraph (X.extendVoltage hO α)
      (X.isGainAssignment_extendVoltage hO α)).Connected)
    [Fintype (X.derivedProj (X.isGainAssignment_extendVoltage hO α)).deckSubgroup]
    {R : Type*} [CommSemiring R] (χ : G →* R) (u v : X.V)
    [Fintype {s : O // X.src s.1 = u ∧ X.tgt s.1 = v}]
    [Fintype {s : O // X.src s.1 = v ∧ X.tgt s.1 = u}] :
    (X.derivedProj (X.isGainAssignment_extendVoltage hO α)).twistedAdjMatrix (fun x ↦ ((1 : G), x))
      (χ.comp
        (X.derivedDeckMulEquiv (X.isGainAssignment_extendVoltage hO α) hconn).symm.toMonoidHom)
      u v = (∑ s : {s : O // X.src s.1 = u ∧ X.tgt s.1 = v}, χ (α s)) +
        ∑ s : {s : O // X.src s.1 = v ∧ X.tgt s.1 = u}, χ ((α s)⁻¹) := by
  rw [X.twistedAdjMatrix_derivedProj_eq_gainTwistedAdjMatrix
    (X.isGainAssignment_extendVoltage hO α) hconn χ,
    X.gainTwistedAdjMatrix_extendVoltage_apply hO α χ u v]
end TwistedAdjacency

/-! ### 2. Artin–Ihara Polynomials and Section Independence -/

section ArtinIharaPoly
variable {Y : SerreGraph.{u, v}} {X : SerreGraph.{w, x}}

private noncomputable def threeTermMatrix {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
    (A D : Matrix ι ι R) : Matrix ι ι (Polynomial R) :=
  (1 : Matrix ι ι (Polynomial R)) - (Polynomial.X : Polynomial R) • A.map Polynomial.C +
    ((Polynomial.X : Polynomial R) ^ 2) • (D - 1).map Polynomial.C

private theorem eval_zero_det_threeTermMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] (A D : Matrix ι ι R) : (Matrix.det (threeTermMatrix A D)).eval 0 = 1 := by
  change Polynomial.evalRingHom 0 _ = 1; rw [RingHom.map_det, ← Matrix.det_one (n := ι) (R := R)]
  congr 1; ext u v : 1; dsimp only [threeTermMatrix]
  by_cases huv : u = v <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, huv]

/-- Three-term Ihara matrix `1 - X • A_ω + X^2 • (D - 1)` in `Matrix X.V X.V (Polynomial R)`. -/
noncomputable def gainIharaMatrix (X : SerreGraph.{w, x}) [DecidableEq X.V] {R : Type*}
    [CommRing R] (ω : X.E → R) : Matrix X.V X.V (Polynomial R) :=
  threeTermMatrix (X.gainTwistedAdjMatrix ω) (X.degreeMatrix R)

theorem gainIharaMatrix_def (X : SerreGraph.{w, x}) [DecidableEq X.V] {R : Type*} [CommRing R]
    (ω : X.E → R) : X.gainIharaMatrix ω = (1 : Matrix X.V X.V (Polynomial R)) -
      (Polynomial.X : Polynomial R) • (X.gainTwistedAdjMatrix ω).map Polynomial.C +
      ((Polynomial.X : Polynomial R) ^ 2) • (X.degreeMatrix R - 1).map Polynomial.C := by rfl

@[simp, grind =] theorem gainIharaMatrix_apply (X : SerreGraph.{w, x}) [DecidableEq X.V]
    {R : Type*} [CommRing R] (ω : X.E → R) (u v : X.V) : X.gainIharaMatrix ω u v =
      (1 : Matrix X.V X.V (Polynomial R)) u v -
        (Polynomial.X : Polynomial R) * Polynomial.C (X.gainTwistedAdjMatrix ω u v) +
        (Polynomial.X : Polynomial R) ^ 2 * Polynomial.C ((X.degreeMatrix R - 1) u v) := by
  rw [gainIharaMatrix_def]
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- Gain-weighted Ihara three-term polynomial `det(1 - X A_ω + X^2 (D - 1))`. -/
noncomputable def gainIharaPoly (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V]
    {R : Type*} [CommRing R] (ω : X.E → R) : Polynomial R := Matrix.det (X.gainIharaMatrix ω)

theorem gainIharaPoly_def (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V] {R : Type*}
    [CommRing R] (ω : X.E → R) : X.gainIharaPoly ω = Matrix.det
      ((1 : Matrix X.V X.V (Polynomial R)) -
        (Polynomial.X : Polynomial R) • (X.gainTwistedAdjMatrix ω).map Polynomial.C +
        ((Polynomial.X : Polynomial R) ^ 2) • (X.degreeMatrix R - 1).map Polynomial.C) := by rfl

/-- Untwisted Ihara three-term polynomial `det(1 - X A + X^2 (D - 1))` of `Γ` over `R`. -/
noncomputable def iharaPoly (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    (R : Type*) [CommRing R] : Polynomial R :=
  Matrix.det (threeTermMatrix (Γ.adjacencyMatrix R) (Γ.degreeMatrix R))

theorem iharaPoly_def (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    (R : Type*) [CommRing R] : Γ.iharaPoly R = Matrix.det ((1 : Matrix Γ.V Γ.V (Polynomial R)) -
      (Polynomial.X : Polynomial R) • (Γ.adjacencyMatrix R).map Polynomial.C +
      ((Polynomial.X : Polynomial R) ^ 2) • (Γ.degreeMatrix R - 1).map Polynomial.C) := by rfl

@[simp, grind =] theorem gainIharaPoly_one (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] (R : Type*) [CommRing R] : Γ.gainIharaPoly (fun _ ↦ (1 : R)) = Γ.iharaPoly R := by
  rw [gainIharaPoly_def, iharaPoly_def, Γ.gainTwistedAdjMatrix_one]

theorem map_iharaPoly (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : (Γ.iharaPoly R).map φ = Γ.iharaPoly S :=
  by rw [iharaPoly_def, iharaPoly_def]; change Polynomial.mapRingHom φ _ = _
     rw [RingHom.map_det]; congr 1; ext u v : 1; by_cases huv : u = v <;>
       simp [RingHom.mapMatrix_apply, Matrix.map_apply, huv, Γ.degreeMatrix_apply_of_ne]

theorem map_gainIharaPoly (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V] [Finite X.E]
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ω : X.E → R) :
    (X.gainIharaPoly ω).map φ = X.gainIharaPoly (φ ∘ ω) := by
  rw [gainIharaPoly_def, gainIharaPoly_def]; change Polynomial.mapRingHom φ _ = _
  rw [RingHom.map_det, ← X.map_gainTwistedAdjMatrix φ ω]; congr 1; ext u v : 1
  by_cases huv : u = v <;>
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, huv, X.degreeMatrix_apply_of_ne]

theorem Iso.iharaPoly_eq {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}
    [Fintype Γ.V] [DecidableEq Γ.V] [Fintype Δ.V] [DecidableEq Δ.V] (φ : Γ.Iso Δ)
    (R : Type*) [CommRing R] : Γ.iharaPoly R = Δ.iharaPoly R := by
  rw [iharaPoly_def, iharaPoly_def, ← Matrix.det_reindex_self φ.equivV]; congr 1; ext u v : 1
  by_cases huv : u = v
  · subst huv; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, adjacencyMatrix_apply,
      ← φ.dartCountBetween_eq, ← φ.card_outDarts_eq]
  · have huv' : φ.equivV.symm u ≠ φ.equivV.symm v := fun h ↦ huv (φ.equivV.symm.injective h)
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, huv, huv',
      Γ.degreeMatrix_apply_of_ne R huv', Δ.degreeMatrix_apply_of_ne R huv, ← φ.dartCountBetween_eq]

@[simp, grind =] theorem gainIharaPoly_eval_zero (X : SerreGraph.{w, x}) [Fintype X.V]
    [DecidableEq X.V] {R : Type*} [CommRing R] (ω : X.E → R) : (X.gainIharaPoly ω).eval 0 = 1 :=
  eval_zero_det_threeTermMatrix _ _

@[simp, grind =] theorem iharaPoly_eval_zero (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [DecidableEq Γ.V] (R : Type*) [CommRing R] : (Γ.iharaPoly R).eval 0 = 1 :=
  eval_zero_det_threeTermMatrix _ _

theorem iharaPoly_eval_one (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    (R : Type*) [CommRing R] : (Γ.iharaPoly R).eval 1 = (Γ.combLaplacianMatrix R).det := by
  rw [iharaPoly_def]; change Polynomial.evalRingHom 1 _ = _; rw [RingHom.map_det]
  congr 1; ext u v : 1; rw [Γ.combLaplacianMatrix_def]; by_cases huv : u = v
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply, huv]
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply, huv]; ring

theorem iharaPoly_eval_one_eq_zero (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] [Nonempty Γ.V] (R : Type*) [CommRing R] : (Γ.iharaPoly R).eval 1 = 0 := by
  rw [Γ.iharaPoly_eval_one R, Γ.det_combLaplacianMatrix_eq_zero R]

/-- Artin–Ihara three-term polynomial `det(1 - X A_ψ + X^2 (D - 1))` of `f : Y.Hom X`. -/
noncomputable def Hom.artinIharaPoly (f : Y.Hom X) [Fintype X.V] [DecidableEq X.V]
    [Fintype f.deckSubgroup] (w : X.V → Y.V) {R : Type*} [CommRing R]
    (ψ : f.deckSubgroup →* R) : Polynomial R :=
  Matrix.det (threeTermMatrix (f.twistedAdjMatrix w ψ) (X.degreeMatrix R))

theorem Hom.artinIharaPoly_def (f : Y.Hom X) [Fintype X.V] [DecidableEq X.V]
    [Fintype f.deckSubgroup] (w : X.V → Y.V) {R : Type*} [CommRing R]
    (ψ : f.deckSubgroup →* R) : f.artinIharaPoly w ψ = Matrix.det
      ((1 : Matrix X.V X.V (Polynomial R)) -
        (Polynomial.X : Polynomial R) • (f.twistedAdjMatrix w ψ).map Polynomial.C +
        ((Polynomial.X : Polynomial R) ^ 2) • (X.degreeMatrix R - 1).map Polynomial.C) := by rfl

/-- **Section independence of the Artin–Ihara polynomial** for `Rˣ`-valued characters of a Galois
cover. -/
theorem Hom.IsGaloisCover.artinIharaPoly_section_indep {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] {w₁ w₂ : X.V → Y.V}
    (hw₁ : ∀ v, f.mapV (w₁ v) = v) (hw₂ : ∀ v, f.mapV (w₂ v) = v) {R : Type*} [CommRing R]
    (ψ : f.deckSubgroup →* Rˣ) : f.artinIharaPoly w₁ ((Units.coeHom R).comp ψ) =
      f.artinIharaPoly w₂ ((Units.coeHom R).comp ψ) := by
  let τ : X.V → f.deckSubgroup := fun v ↦
    (hf.existsUnique_deck_of_mapV_eq ((hw₁ v).trans (hw₂ v).symm)).choose
  have hτ : ∀ v : X.V, (τ v).1 • w₁ v = w₂ v := fun v ↦
    (hf.existsUnique_deck_of_mapV_eq ((hw₁ v).trans (hw₂ v).symm)).choose_spec.1
  let ψ' : f.deckSubgroup →* R := (Units.coeHom R).comp ψ
  have htwist : ∀ u v : X.V, f.twistedAdjMatrix w₂ ψ' u v =
      (ψ (τ u) : R) * f.twistedAdjMatrix w₁ ψ' u v * (((ψ (τ v))⁻¹ : Rˣ) : R) := fun u v ↦ by
    rw [Hom.twistedAdjMatrix_apply, Hom.twistedAdjMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    let eqv : f.deckSubgroup ≃ f.deckSubgroup :=
      ⟨fun σ ↦ (τ u)⁻¹ * σ * τ v, fun ρ ↦ τ u * ρ * (τ v)⁻¹, fun _ ↦ by group, fun _ ↦ by group⟩
    refine Fintype.sum_equiv eqv _ _ fun σ ↦ ?_
    have hsmul₂ : σ.1 • w₂ v = ((τ u).1.toIso).equivV ((eqv σ).1 • w₁ v) := by
      change σ.1 • w₂ v = (τ u).1 • (((τ u)⁻¹ * σ * τ v).1 • w₁ v)
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul, hτ v,
        ← mul_smul, mul_inv_cancel, one_smul]
    have hcount : Y.dartCountBetween (w₂ u) (σ.1 • w₂ v) =
        Y.dartCountBetween (w₁ u) ((eqv σ).1 • w₁ v) := by
      rw [(hτ u).symm, hsmul₂]; exact Iso.dartCountBetween_eq ((τ u).1.toIso) (w₁ u) _
    have hchar : (ψ σ : R) = (ψ (τ u) : R) * (ψ (eqv σ) : R) * (((ψ (τ v))⁻¹ : Rˣ) : R) := by
      have hmul : σ = τ u * eqv σ * (τ v)⁻¹ := by simp [eqv, mul_assoc]
      conv_lhs => rw [hmul, map_mul, map_mul, map_inv]
      rfl
    dsimp only [ψ', MonoidHom.comp_apply, Units.coeHom_apply]; rw [hcount, hchar]; ring
  let P : Matrix X.V X.V (Polynomial R) := Matrix.diagonal fun v ↦ Polynomial.C (ψ (τ v) : R)
  let Q : Matrix X.V X.V (Polynomial R) :=
    Matrix.diagonal fun v ↦ Polynomial.C (((ψ (τ v))⁻¹ : Rˣ) : R)
  have hPQ : P * Q = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := X.V) (α := Polynomial R) with v
    rw [← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1]
  have hconj : P * threeTermMatrix (f.twistedAdjMatrix w₁ ψ') (X.degreeMatrix R) * Q =
      threeTermMatrix (f.twistedAdjMatrix w₂ ψ') (X.degreeMatrix R) := by
    ext u v : 1; rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    dsimp only [threeTermMatrix]; by_cases huv : u = v
    · subst huv
      have hz (z : Polynomial R) : Polynomial.C (ψ (τ u) : R) *
          (z * Polynomial.C (((ψ (τ u))⁻¹ : Rˣ) : R)) = z := by
        rw [← mul_assoc, mul_right_comm, ← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1, one_mul]
      rw [hz]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, htwist u u, Polynomial.C_mul]
      congr 2; rw [mul_assoc (Polynomial.C (ψ (τ u) : R)), hz]
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne huv,
        X.degreeMatrix_apply_of_ne R huv, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        sub_zero, Polynomial.C_0, mul_zero, add_zero, zero_sub, htwist u v, Polynomial.C_mul]; ring
  rw [Hom.artinIharaPoly, Hom.artinIharaPoly, ← hconj, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, hPQ, Matrix.det_one, one_mul]

/-- Section-free Artin–Ihara polynomial `h_{Y/X}(X, ψ)` of a Galois cover `hf : f.IsGaloisCover`. -/
noncomputable def Hom.IsGaloisCover.artinIharaPoly {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] {R : Type*} [CommRing R]
    (ψ : f.deckSubgroup →* Rˣ) : Polynomial R :=
  f.artinIharaPoly (fun v ↦ (hf.isCover.mapV_surjective v).choose) ((Units.coeHom R).comp ψ)

theorem Hom.IsGaloisCover.artinIharaPoly_def {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] {R : Type*} [CommRing R]
    (ψ : f.deckSubgroup →* Rˣ) : hf.artinIharaPoly ψ =
      f.artinIharaPoly (fun v ↦ (hf.isCover.mapV_surjective v).choose)
        ((Units.coeHom R).comp ψ) := by rfl

theorem Hom.IsGaloisCover.artinIharaPoly_eq_of_section {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] {w : X.V → Y.V}
    (hw : ∀ v, f.mapV (w v) = v) {R : Type*} [CommRing R] (ψ : f.deckSubgroup →* Rˣ) :
    hf.artinIharaPoly ψ = f.artinIharaPoly w ((Units.coeHom R).comp ψ) :=
  hf.artinIharaPoly_section_indep (fun v ↦ (hf.isCover.mapV_surjective v).choose_spec) hw ψ

@[simp, grind =] theorem Hom.IsGaloisCover.artinIharaPoly_one {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] [Finite Y.E]
    (R : Type*) [CommRing R] : hf.artinIharaPoly (1 : f.deckSubgroup →* Rˣ) = X.iharaPoly R := by
  have hcomp : (Units.coeHom R).comp (1 : f.deckSubgroup →* Rˣ) = (1 : f.deckSubgroup →* R) := by
    ext; rfl
  rw [hf.artinIharaPoly_def, hcomp, Hom.artinIharaPoly_def, iharaPoly_def,
    hf.twistedAdjMatrix_one (fun v ↦ (hf.isCover.mapV_surjective v).choose_spec) R]

@[simp, grind =] theorem Hom.IsGaloisCover.artinIharaPoly_eval_zero {f : Y.Hom X}
    (hf : f.IsGaloisCover) [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] {R : Type*}
    [CommRing R] (ψ : f.deckSubgroup →* Rˣ) : (hf.artinIharaPoly ψ).eval 0 = 1 :=
  eval_zero_det_threeTermMatrix _ _

theorem Hom.IsGaloisCover.artinIharaPoly_eq_gainIharaPoly_of_derivedIso {f : Y.Hom X}
    (hf : f.IsGaloisCover) [Fintype X.V] [DecidableEq X.V] [Finite X.E] [Fintype f.deckSubgroup]
    {β : X.E → f.deckSubgroup} (hβ : X.IsGainAssignment β) (φ : (X.derivedGraph β hβ).Iso Y)
    (hcomp : Hom.comp f φ.toHom = X.derivedProj hβ)
    (hdeck : ∀ (σ : f.deckSubgroup) (gv : (X.derivedGraph β hβ).V),
      φ.equivV ((X.derivedDeckHom hβ σ) • gv) = σ.1 • φ.equivV gv)
    {R : Type*} [CommRing R] (ψ : f.deckSubgroup →* Rˣ) :
    hf.artinIharaPoly ψ = X.gainIharaPoly (fun e ↦ (ψ (β e) : R)) := by
  let w : X.V → Y.V := fun v ↦ φ.equivV ((1 : f.deckSubgroup), v)
  have hw : ∀ v, f.mapV (w v) = v := fun v ↦ by
    simpa [Hom.comp_mapV, Iso.toHom_mapV, w] using
      congrFun (congrArg Hom.mapV hcomp) ((1 : f.deckSubgroup), v)
  rw [hf.artinIharaPoly_eq_of_section hw ψ, Hom.artinIharaPoly_def, gainIharaPoly_def]
  have hconn : (X.derivedGraph β hβ).Connected :=
    φ.symm.isCover_toHom.connected_of_connected hf.connected
  let _ : Fintype (X.derivedProj hβ).deckSubgroup :=
    Fintype.ofEquiv f.deckSubgroup (X.derivedDeckMulEquiv hβ hconn).toEquiv
  have htw : f.twistedAdjMatrix w ((Units.coeHom R).comp ψ) =
      X.gainTwistedAdjMatrix (fun e ↦ (ψ (β e) : R)) := by
    change f.twistedAdjMatrix w ((Units.coeHom R).comp ψ) =
      X.gainTwistedAdjMatrix (fun e ↦ ((Units.coeHom R).comp ψ) (β e))
    rw [← X.twistedAdjMatrix_derivedProj_eq_gainTwistedAdjMatrix hβ hconn ((Units.coeHom R).comp ψ)]
    ext u v; let sec : X.V → (X.derivedGraph β hβ).V := fun x ↦ ((1 : f.deckSubgroup), x)
    change f.twistedAdjMatrix w _ u v = (X.derivedProj hβ).twistedAdjMatrix sec _ u v
    rw [Hom.twistedAdjMatrix_apply, Hom.twistedAdjMatrix_apply]
    refine Fintype.sum_equiv (X.derivedDeckMulEquiv hβ hconn).toEquiv _ _ fun σ ↦ ?_
    have hd := hdeck σ ((1 : f.deckSubgroup), v); rw [X.derivedDeckHom_smul_vertex, mul_one] at hd
    have hsmul : (((X.derivedDeckMulEquiv hβ hconn).toEquiv σ :
        (X.derivedProj hβ).deckSubgroup) : (X.derivedGraph β hβ).Aut) • sec v = (σ, v) := by
      change X.derivedDeckHom hβ σ • sec v = (σ, v)
      rw [X.derivedDeckHom_smul_vertex]; exact Prod.ext (mul_one σ) rfl
    rw [hsmul, ← hd, φ.dartCountBetween_eq ((1 : f.deckSubgroup), u) (σ, v)]; simp [sec]
  rw [htw]
end ArtinIharaPoly

/-! ### 3. Hashimoto Operator, Bass's Three-Term Identity, and Formal L-Series -/

section HashimotoBass
variable {Y : SerreGraph.{u, v}} {X : SerreGraph.{w, x}}

/-- Hashimoto's non-backtracking dart operator `W_ω` on `X.E`. -/
noncomputable def dartHashimotoMatrix (X : SerreGraph.{w, x}) {R : Type*} [Zero R] (ω : X.E → R) :
    Matrix X.E X.E R := by
  classical exact Matrix.of fun e e' ↦ if X.tgt e = X.src e' ∧ e' ≠ X.rev e then ω e else 0

theorem dartHashimotoMatrix_def (X : SerreGraph.{w, x}) [DecidableEq X.V] [DecidableEq X.E]
    {R : Type*} [Zero R] (ω : X.E → R) : X.dartHashimotoMatrix ω =
      Matrix.of fun e e' ↦ if X.tgt e = X.src e' ∧ e' ≠ X.rev e then ω e else 0 := by
  ext e e'; dsimp only [dartHashimotoMatrix, Matrix.of_apply]; congr 1

@[simp, grind =] theorem dartHashimotoMatrix_apply (X : SerreGraph.{w, x}) [DecidableEq X.V]
    [DecidableEq X.E] {R : Type*} [Zero R] (ω : X.E → R) (e e' : X.E) :
    X.dartHashimotoMatrix ω e e' = if X.tgt e = X.src e' ∧ e' ≠ X.rev e then ω e else 0 := by
  rw [X.dartHashimotoMatrix_def, Matrix.of_apply]

/-- Reciprocal Hashimoto polynomial `det(1 - X W_ω)` of a finite-dart Serre graph `X`. -/
noncomputable def hashimotoPoly (X : SerreGraph.{w, x}) [Finite X.E] {R : Type*} [CommRing R]
    (ω : X.E → R) : Polynomial R :=
  let _ : DecidableEq X.E := Classical.decEq X.E; let _ : Fintype X.E := Fintype.ofFinite X.E
  Matrix.det ((1 : Matrix X.E X.E (Polynomial R)) -
    (Polynomial.X : Polynomial R) • (X.dartHashimotoMatrix ω).map Polynomial.C)

@[simp, grind =] theorem hashimotoPoly_eq_det (X : SerreGraph.{w, x}) [instFE : Fintype X.E]
    [instDE : DecidableEq X.E] {R : Type*} [CommRing R] (ω : X.E → R) : X.hashimotoPoly ω =
      Matrix.det ((1 : Matrix X.E X.E (Polynomial R)) -
        (Polynomial.X : Polynomial R) • (X.dartHashimotoMatrix ω).map Polynomial.C) := by
  let rhs : Matrix X.E X.E (Polynomial R) := (1 : Matrix X.E X.E (Polynomial R)) -
    (Polynomial.X : Polynomial R) • (X.dartHashimotoMatrix ω).map Polynomial.C
  let instD : DecidableEq X.E := Classical.decEq X.E
  let instF : Fintype X.E := Fintype.ofFinite X.E
  refine (congrArg (@Matrix.det X.E instD instF (Polynomial R) _) ?_).trans
    (@Matrix.det_reindex_self X.E X.E instD instF instDE instFE (Polynomial R) _
      (Equiv.refl X.E) rhs)
  ext e e' : 1
  dsimp only [rhs, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  rw [Matrix.sub_apply, Matrix.sub_apply, @Matrix.one_apply X.E _ instD _ _ e e',
    @Matrix.one_apply X.E _ instDE _ _ e e']; split_ifs <;> rfl

@[simp, grind =] theorem hashimotoPoly_eval_zero (X : SerreGraph.{w, x}) [Finite X.E] {R : Type*}
    [CommRing R] (ω : X.E → R) : (X.hashimotoPoly ω).eval 0 = 1 := by
  classical
  let _ : Fintype X.E := Fintype.ofFinite X.E; rw [X.hashimotoPoly_eq_det]
  rw [show (1 : Matrix X.E X.E (Polynomial R)) -
      (Polynomial.X : Polynomial R) • (X.dartHashimotoMatrix ω).map Polynomial.C =
      threeTermMatrix (X.dartHashimotoMatrix ω) 1 by simp [threeTermMatrix]]
  exact eval_zero_det_threeTermMatrix _ _

private theorem exists_isOrientation_local (Γ : SerreGraph.{w, x}) :
    ∃ O : Set Γ.E, Γ.IsOrientation O := by
  classical
  let rep : Γ.Edge → Γ.E := fun q ↦ (Γ.edge_surjective q).choose
  have hrep : ∀ q : Γ.Edge, Γ.edge (rep q) = q := fun q ↦ (Γ.edge_surjective q).choose_spec
  refine ⟨Set.range rep, (Γ.isOrientation_iff _).mpr fun e ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨q₀, rfl⟩ ⟨q', hq'⟩; have hqq' : q' = q₀ := by rw [← hrep q', hq', Γ.edge_rev, hrep q₀]
    subst hqq'; exact Γ.rev_ne (rep q') hq'.symm
  · exact fun hnot ↦ ((Γ.edge_eq_iff (rep (Γ.edge e)) e).mp (hrep (Γ.edge e))).elim
      (⟨Γ.edge e, ·⟩) fun hrev ↦ False.elim (hnot ⟨Γ.edge e, hrev⟩)

/-- **Bass's three-term determinant identity**: for any finite Serre graph `X`, commutative ring
`R`, and `ω : X.E → R` with `∀ e, ω e * ω (X.rev e) = 1`,
`(1 - X^2)^|V| * det(1 - X W_ω) = (1 - X^2)^|Edge| * X.gainIharaPoly ω`. -/
theorem bass_det_hashimotoMatrix_of_mul_rev_eq_one (X : SerreGraph.{w, x}) [Fintype X.V]
    [DecidableEq X.V] [Fintype X.E] [DecidableEq X.E] {R : Type*} [CommRing R] (ω : X.E → R)
    (hω : ∀ e : X.E, ω e * ω (X.rev e) = 1) :
    (1 - Polynomial.X ^ 2 : Polynomial R) ^ Fintype.card X.V *
      Matrix.det ((1 : Matrix X.E X.E (Polynomial R)) -
        (Polynomial.X : Polynomial R) • (X.dartHashimotoMatrix ω).map Polynomial.C) =
      (1 - Polynomial.X ^ 2 : Polynomial R) ^ Nat.card X.Edge * X.gainIharaPoly ω := by
  let S : Matrix X.V X.E (Polynomial R) := Matrix.of fun u e ↦ if X.src e = u then 1 else 0
  let T : Matrix X.E X.V (Polynomial R) :=
    Matrix.of fun e v ↦ if X.tgt e = v then Polynomial.C (ω e) else 0
  let J : Matrix X.E X.E (Polynomial R) :=
    Matrix.of fun e e' ↦ if e' = X.rev e then Polynomial.C (ω e) else 0
  let W : Matrix X.E X.E (Polynomial R) := (X.dartHashimotoMatrix ω).map Polynomial.C
  let Xv : Polynomial R := Polynomial.X; let q : Polynomial R := 1 - Xv ^ 2
  let B := Xv • T; let C := S - Xv • (S * J)
  have hωC : ∀ e : X.E, Polynomial.C (ω e) * Polynomial.C (ω (X.rev e)) = 1 := fun e ↦ by
    rw [← Polynomial.C_mul, hω e, Polynomial.C_1]
  have hTS : W = T * S - J := by
    ext e e' : 1; dsimp only [W]
    rw [Matrix.map_apply, X.dartHashimotoMatrix_apply, Matrix.sub_apply, Matrix.mul_apply]
    have hsum : (∑ v : X.V, T e v * S v e') =
        if X.tgt e = X.src e' then Polynomial.C (ω e) else 0 := by
      simp only [T, S, Matrix.of_apply]; rw [Finset.sum_eq_single (X.tgt e)]
      · by_cases h : X.tgt e = X.src e'; · rw [h]; simp
        · simp [h, Ne.symm h]
      · exact fun _ _ hv ↦ by simp [hv.symm]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [hsum]; dsimp only [J, Matrix.of_apply]
    by_cases hrev : e' = X.rev e; · subst hrev; simp
    · by_cases htgt : X.tgt e = X.src e' <;> simp [hrev, htgt]
  have hJJ : J * J = 1 := by
    ext e e'' : 1; rw [Matrix.mul_apply]; simp only [J, Matrix.of_apply]
    rw [Finset.sum_eq_single (X.rev e)]
    · by_cases he : e'' = e
      · subst e''; simp only [X.rev_rev, ↓reduceIte, hωC e, Matrix.one_apply_eq]
      · simp [he, Matrix.one_apply_ne (Ne.symm he)]
    · exact fun _ _ he' ↦ by simp [he']
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hST : S * T = (X.gainTwistedAdjMatrix ω).map Polynomial.C := by
    ext u v : 1
    rw [Matrix.mul_apply, Matrix.map_apply, X.gainTwistedAdjMatrix_apply_filter, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; dsimp only [S, T, Matrix.of_apply]
    by_cases hs : X.src e = u <;> by_cases ht : X.tgt e = v <;> simp [hs, ht]
  have hSJT : S * J * T = (X.degreeMatrix R).map Polynomial.C := by
    have hJT : J * T = Matrix.of fun e v ↦ if X.src e = v then 1 else 0 := by
      ext e v : 1; rw [Matrix.mul_apply]; simp only [J, T, Matrix.of_apply]
      rw [Finset.sum_eq_single (X.rev e)]
      · simp [X.tgt_rev, hωC e]
      · exact fun _ _ he' ↦ by simp [he']
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [Matrix.mul_assoc, hJT]; ext u v : 1; rw [Matrix.mul_apply, Matrix.map_apply]
    by_cases huv : u = v
    · subst huv; rw [X.degreeMatrix_apply_same, map_natCast Polynomial.C]
      have hsub : (∑ e : X.E, S u e *
          Matrix.of (fun e v ↦ if X.src e = v then (1 : Polynomial R) else 0) e u) =
          ∑ _e ∈ Finset.univ.filter (fun e : X.E ↦ X.src e = u), (1 : Polynomial R) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [S, Matrix.of_apply]; split_ifs <;> simp
      rw [hsub, Finset.sum_const, nsmul_one, Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (Finset.univ.filter fun e : X.E ↦ X.src e = u) (fun _ ↦ by simp)]
    · rw [X.degreeMatrix_apply_of_ne R huv, Polynomial.C_0]
      refine Finset.sum_eq_zero fun e _ ↦ ?_; dsimp only [S, Matrix.of_apply]
      by_cases hs : X.src e = u <;> simp [hs, huv]
  have hWJ : ((1 : Matrix X.E X.E (Polynomial R)) - Xv • W) *
      ((1 : Matrix X.E X.E (Polynomial R)) - Xv • J) =
      q • (1 : Matrix X.E X.E (Polynomial R)) - B * C := by
    have hBC : (Xv • (T * S)) * ((1 : Matrix X.E X.E (Polynomial R)) - Xv • J) = B * C := by
      dsimp only [B, C]; rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    have h2 : ((1 : Matrix X.E X.E (Polynomial R)) + Xv • J) *
        ((1 : Matrix X.E X.E (Polynomial R)) - Xv • J) =
        q • (1 : Matrix X.E X.E (Polynomial R)) := by
      rw [add_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJJ, ← sq]; ext e₁ e₂ : 1
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, q]; ring
    rw [hTS, smul_sub, sub_sub_eq_add_sub, sub_mul, hBC, h2]
  have hCB : q • (1 : Matrix X.V X.V (Polynomial R)) - C * B = X.gainIharaMatrix ω := by
    dsimp only [C, B, q, Xv]; rw [Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, ← sq, hST, hSJT, gainIharaMatrix_def]; ext u v : 1
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, smul_eq_mul]; split_ifs <;> simp <;> ring
  let M : Matrix (X.V ⊕ X.E) (X.V ⊕ X.E) (Polynomial R) := Matrix.fromBlocks 1 C B (q • 1)
  let L : Matrix (X.V ⊕ X.E) (X.V ⊕ X.E) (Polynomial R) := Matrix.fromBlocks (q • 1) (-C) 0 1
  have hdetM : M.det = Matrix.det ((1 : Matrix X.E X.E (Polynomial R)) - Xv • W) *
      Matrix.det ((1 : Matrix X.E X.E (Polynomial R)) - Xv • J) := by
    rw [Matrix.det_fromBlocks_one₁₁, ← hWJ, Matrix.det_mul]
  have hdetL : L.det = q ^ Fintype.card X.V := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_smul, Matrix.det_one,
      mul_one]
  have hdetLM : (L * M).det = X.gainIharaPoly ω * q ^ Fintype.card X.E := by
    have hLM : L * M = Matrix.fromBlocks (X.gainIharaMatrix ω) 0 B (q • 1) := by
      rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_one, Matrix.zero_mul, zero_add,
        Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, ← sub_eq_add_neg, hCB,
        smul_neg, sub_self]
    rw [hLM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one, gainIharaPoly]
  have hdetJ : Matrix.det ((1 : Matrix X.E X.E (Polynomial R)) - Xv • J) = q ^ Nat.card X.Edge := by
    classical
    obtain ⟨O, hO⟩ := X.exists_isOrientation_local; let _ : Fintype O := Fintype.ofFinite O
    let eqv : Fin 2 × O ≃ X.E :=
      (finTwoEquiv.prodCongr (Equiv.refl O)).trans (X.boolProdOrientationEquivDart hO)
    let blk : O → Matrix (Fin 2) (Fin 2) (Polynomial R) := fun s ↦
      !![1, -(Xv * Polynomial.C (ω (X.rev s.1))); -(Xv * Polynomial.C (ω s.1)), 1]
    have hedge_eqv (b : Fin 2) (r : O) : X.edge (eqv (b, r)) = X.edge r.1 := by
      fin_cases b <;> simp [eqv, finTwoEquiv, X.boolProdOrientationEquivDart_false,
        X.boolProdOrientationEquivDart_true, X.edge_rev]
    have hreind : ((1 : Matrix X.E X.E (Polynomial R)) - Xv • J).submatrix eqv eqv =
        Matrix.blockDiagonal blk := by
      ext ⟨i, s⟩ ⟨j, t⟩ : 1
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, J, Matrix.of_apply, Matrix.blockDiagonal_apply]
      by_cases hst : s = t
      · subst hst; fin_cases i <;> fin_cases j <;>
          simp [blk, eqv, finTwoEquiv, X.boolProdOrientationEquivDart_false,
            X.boolProdOrientationEquivDart_true, X.rev_ne s.1, (X.rev_ne s.1).symm, X.rev_rev]
      · have hne_eqv : eqv (i, s) ≠ eqv (j, t) :=
          fun h ↦ hst (Prod.ext_iff.mp (eqv.injective h)).2
        have hne_rev : eqv (j, t) ≠ X.rev (eqv (i, s)) := fun h ↦ by
          have hedge : X.edge (eqv (j, t)) = X.edge (eqv (i, s)) := by rw [h, X.edge_rev]
          exact hst ((X.orientationEquivEdge hO).injective
            ((hedge_eqv j t).symm.trans (hedge.trans (hedge_eqv i s)))).symm
        simp [hst, hne_eqv, hne_rev]
    rw [← Matrix.det_reindex_self eqv.symm ((1 : Matrix X.E X.E (Polynomial R)) - Xv • J),
      Matrix.reindex_apply, Equiv.symm_symm, hreind, Matrix.det_blockDiagonal]
    have hblk : ∀ s : O, (blk s).det = q := fun s ↦ by
      rw [Matrix.det_fin_two]
      simp only [blk, q, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_one, one_mul]
      calc 1 - -(Xv * Polynomial.C (ω (X.rev s.1))) * -(Xv * Polynomial.C (ω s.1))
          = 1 - Xv ^ 2 * (Polynomial.C (ω s.1) * Polynomial.C (ω (X.rev s.1))) := by ring
        _ = 1 - Xv ^ 2 := by rw [hωC s.1, mul_one]
    simp_rw [hblk, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      X.card_orientation_eq_card_edge hO]
  have hcardE : Fintype.card X.E = Nat.card X.Edge + Nat.card X.Edge := by
    rw [← Nat.card_eq_fintype_card, ← X.two_mul_card_edge, two_mul]
  have hprod : (q ^ Fintype.card X.V *
      Matrix.det ((1 : Matrix X.E X.E (Polynomial R)) - Xv • W)) * q ^ Nat.card X.Edge =
      (q ^ Nat.card X.Edge * X.gainIharaPoly ω) * q ^ Nat.card X.Edge := by
    calc _ = L.det * M.det := by rw [hdetL, hdetM, hdetJ, mul_assoc]
      _ = (L * M).det := (Matrix.det_mul L M).symm
      _ = X.gainIharaPoly ω * q ^ Fintype.card X.E := hdetLM
      _ = _ := by rw [hcardE, pow_add]; ring
  have hmonic : (-q).Monic := by
    rw [show -q = Polynomial.X ^ 2 - 1 by dsimp only [q, Xv]; ring]
    exact Polynomial.monic_X_pow_sub_C 1 (by decide)
  have hneg : (-q) ^ Nat.card X.Edge = q ^ Nat.card X.Edge * (-1) ^ Nat.card X.Edge := by
    rw [← mul_pow]; congr 1; ring
  exact (hmonic.pow (Nat.card X.Edge)).isRegular.right
    (by dsimp only; rw [hneg, ← mul_assoc, hprod, mul_assoc])

theorem bass_det_hashimotoMatrix (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V]
    [Fintype X.E] [DecidableEq X.E] {R : Type*} [CommRing R] {ω : X.E → Rˣ}
    (hω : X.IsGainAssignment ω) : (1 - Polynomial.X ^ 2 : Polynomial R) ^ Fintype.card X.V *
      Matrix.det ((1 : Matrix X.E X.E (Polynomial R)) - (Polynomial.X : Polynomial R) •
        (X.dartHashimotoMatrix (fun e ↦ (ω e : R))).map Polynomial.C) =
      (1 - Polynomial.X ^ 2 : Polynomial R) ^ Nat.card X.Edge *
        X.gainIharaPoly (fun e ↦ (ω e : R)) :=
  X.bass_det_hashimotoMatrix_of_mul_rev_eq_one (fun e ↦ (ω e : R)) fun e ↦ by
    rw [hω.apply_rev, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem bass_hashimotoPoly (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V] [Finite X.E]
    {R : Type*} [CommRing R] (ω : X.E → R) (hω : ∀ e : X.E, ω e * ω (X.rev e) = 1) :
    (1 - Polynomial.X ^ 2 : Polynomial R) ^ Fintype.card X.V * X.hashimotoPoly ω =
      (1 - Polynomial.X ^ 2 : Polynomial R) ^ Nat.card X.Edge * X.gainIharaPoly ω := by
  classical
  let _ : Fintype X.E := Fintype.ofFinite X.E; rw [X.hashimotoPoly_eq_det]
  exact X.bass_det_hashimotoMatrix_of_mul_rev_eq_one ω hω

private noncomputable def polyToPowerSeriesUnit {R : Type*} [CommRing R] (p : Polynomial R)
    (hp : p.eval 0 = 1) : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hp]
    exact isUnit_one)).unit

/-- Formal gain-weighted Ihara L-series `L(X, ω) = det(1 - X W_ω)⁻¹ ∈ (PowerSeries R)ˣ`. -/
noncomputable def gainIharaLSeries (X : SerreGraph.{w, x}) [Finite X.E] {R : Type*} [CommRing R]
    (ω : X.E → R) : (PowerSeries R)ˣ :=
  (polyToPowerSeriesUnit (X.hashimotoPoly ω) (X.hashimotoPoly_eval_zero ω))⁻¹

@[simp, grind =] theorem gainIharaLSeries_inv_coe (X : SerreGraph.{w, x}) [Finite X.E] {R : Type*}
    [CommRing R] (ω : X.E → R) : (((X.gainIharaLSeries ω)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      (X.hashimotoPoly ω : PowerSeries R) := by
  rw [gainIharaLSeries, inv_inv]; exact IsUnit.unit_spec _

/-- **Three-term power-series identity for `gainIharaLSeries`**. -/
theorem gainIharaLSeries_inv_eq (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V]
    [Finite X.E] {R : Type*} [CommRing R] (ω : X.E → R)
    (hω : ∀ e : X.E, ω e * ω (X.rev e) = 1) (u : (PowerSeries R)ˣ)
    (hu : (u : PowerSeries R) = 1 - PowerSeries.X ^ 2) :
    (((X.gainIharaLSeries ω)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      ((u ^ (-X.eulerChar) : (PowerSeries R)ˣ) : PowerSeries R) *
        (X.gainIharaPoly ω : PowerSeries R) := by
  rw [X.gainIharaLSeries_inv_coe]
  have hbass := congrArg Polynomial.toPowerSeries (X.bass_hashimotoPoly ω hω)
  have hu' : ((1 - Polynomial.X ^ 2 : Polynomial R) : PowerSeries R) = (u : PowerSeries R) := by
    rw [hu, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow,
    hu', ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast] at hbass
  have hexp : -X.eulerChar = -(Fintype.card X.V : ℤ) + (Nat.card X.Edge : ℤ) := by
    rw [X.eulerChar_def, Nat.card_eq_fintype_card]; ring
  calc (X.hashimotoPoly ω : PowerSeries R)
      = ((u ^ (-(Fintype.card X.V : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R) *
          (((u ^ (Fintype.card X.V : ℤ) : (PowerSeries R)ˣ) : PowerSeries R) *
            (X.hashimotoPoly ω : PowerSeries R)) := by
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_mul]
    _ = _ := by rw [hbass, ← mul_assoc, ← Units.val_mul, ← zpow_add, hexp]

/-- Untwisted formal Ihara zeta series `Z_Γ(X) = det(1 - X W)⁻¹ ∈ (PowerSeries R)ˣ`. -/
noncomputable def iharaZetaSeries (Γ : SerreGraph.{u, v}) [Finite Γ.E] (R : Type*) [CommRing R] :
    (PowerSeries R)ˣ := Γ.gainIharaLSeries (fun _ ↦ (1 : R))

theorem iharaZetaSeries_def (Γ : SerreGraph.{u, v}) [Finite Γ.E] (R : Type*) [CommRing R] :
    Γ.iharaZetaSeries R = Γ.gainIharaLSeries (fun _ ↦ (1 : R)) := by rfl

@[simp, grind =] theorem iharaZetaSeries_inv_coe (Γ : SerreGraph.{u, v}) [Finite Γ.E] (R : Type*)
    [CommRing R] : (((Γ.iharaZetaSeries R)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      (Γ.hashimotoPoly (fun _ ↦ (1 : R)) : PowerSeries R) := Γ.gainIharaLSeries_inv_coe _

theorem iharaZetaSeries_inv_eq (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] (R : Type*) [CommRing R] (u : (PowerSeries R)ˣ)
    (hu : (u : PowerSeries R) = 1 - PowerSeries.X ^ 2) :
    (((Γ.iharaZetaSeries R)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      ((u ^ (-Γ.eulerChar) : (PowerSeries R)ˣ) : PowerSeries R) *
        (Γ.iharaPoly R : PowerSeries R) := by
  rw [iharaZetaSeries_def,
    Γ.gainIharaLSeries_inv_eq (fun _ ↦ (1 : R)) (fun _ ↦ one_mul 1) u hu,
    Γ.gainIharaPoly_one R]

/-- Formal Artin–Ihara L-series `L(X, ψ, Y/X) ∈ (PowerSeries R)ˣ` of a Galois cover
`hf : f.IsGaloisCover` and character `ψ : f.deckSubgroup →* Rˣ`. -/
noncomputable def Hom.IsGaloisCover.artinIharaLSeries {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Finite X.E] {R : Type*} [CommRing R] (ψ : f.deckSubgroup →* Rˣ) : (PowerSeries R)ˣ :=
  X.gainIharaLSeries (fun e ↦ (ψ (hf.exists_derivedGraph_iso.choose e) : R))

theorem Hom.IsGaloisCover.artinIharaLSeries_def {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Finite X.E] {R : Type*} [CommRing R] (ψ : f.deckSubgroup →* Rˣ) : hf.artinIharaLSeries ψ =
      X.gainIharaLSeries (fun e ↦ (ψ (hf.exists_derivedGraph_iso.choose e) : R)) := by rfl

theorem Hom.IsGaloisCover.artinIharaLSeries_inv_eq {f : Y.Hom X} (hf : f.IsGaloisCover)
    [Fintype X.V] [DecidableEq X.V] [Finite X.E] [Fintype f.deckSubgroup] {R : Type*}
    [CommRing R] (ψ : f.deckSubgroup →* Rˣ) (u : (PowerSeries R)ˣ)
    (hu : (u : PowerSeries R) = 1 - PowerSeries.X ^ 2) :
    (((hf.artinIharaLSeries ψ)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      ((u ^ (-X.eulerChar) : (PowerSeries R)ˣ) : PowerSeries R) *
        (hf.artinIharaPoly ψ : PowerSeries R) := by
  obtain ⟨hβ, φ, hcomp, hdeckV, _⟩ := hf.exists_derivedGraph_iso.choose_spec
  rw [hf.artinIharaLSeries_def, X.gainIharaLSeries_inv_eq _ (fun e ↦ by
    rw [hβ.apply_rev, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]) u hu]
  rw [hf.artinIharaPoly_eq_gainIharaPoly_of_derivedIso hβ φ hcomp hdeckV ψ]

@[simp, grind =] theorem Hom.IsGaloisCover.artinIharaLSeries_one {f : Y.Hom X}
    (hf : f.IsGaloisCover) [Finite X.E] (R : Type*) [CommRing R] :
    hf.artinIharaLSeries (1 : f.deckSubgroup →* Rˣ) = X.iharaZetaSeries R := by rfl

end HashimotoBass

end TauCeti.SerreGraph
