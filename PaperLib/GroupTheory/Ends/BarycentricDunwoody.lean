module

public import PaperLib.GroupTheory.Ends.DunwoodyTree
public import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree
public import Mathlib.Data.ZMod.Defs

import TauCeti.GroupTheory.FreeGroup.StartsWith
import TauCeti.GroupTheory.GTree.FixedPoint

/-!
# Barycentric Subdivision of Serre Graphs, Barycentric Dunwoody Trees, and Virtually Free Cuts

This module extends Dunwoody's cut-tree construction from torsion-free groups to arbitrary groups
with torsion via first barycentric subdivision of Serre graphs, and proves that every infinite
virtually free group admits proper almost-invariant cuts and an inversion-free `G`-tree with finite
dart stabilizers and no global fixed vertex:

1. **First barycentric subdivision of a Serre graph** (`TauCeti.SerreGraph.barycentric`,
   `TauCeti.SerreGraph.Aut.barycentric`, `TauCeti.SerreGraph.barycentricAutHom`,
   `TauCeti.SerreGraph.barycentricAutHom_equivE_ne_rev`,
   `TauCeti.SerreGraph.Connected.barycentric`, `TauCeti.SerreGraph.IsAcyclic.barycentric`,
   `TauCeti.SerreGraph.IsTree.barycentric`): subdividing each geometric edge `{e, rev e}` at its
   midpoint `Γ.GeomEdge` produces a Serre graph `Γ.barycentric` with vertices `Γ.V ⊕ Γ.GeomEdge`
   and darts `Γ.E × Bool` on which every automorphism acts without inversions, preserving
   connectedness, acyclicity, and the tree property.
2. **Barycentric Dunwoody structure trees for arbitrary groups**
   (`Group.barycentricDunwoodyGTree`, `Group.finite_stabilizer_barycentricDunwoodyGTree_dart`,
   `Group.not_isEllipticSubgroup_top_barycentricDunwoodyGTree`): applying `barycentric` to the
   Dunwoody tree `dunwoodySerreGraph` of a nested minimal proper `S`-cut `A` in any group `G`
   (without torsion-freeness) yields a `TauCeti.GTree G` whose dart stabilizers are finite and in
   which `G` fixes no vertex.
3. **Proper almost-invariant cuts and splittings for infinite virtually free groups**
   (`Group.exists_properAlmostInvariant_of_infinite_isVirtuallyFree`,
   `Group.exists_gTree_finite_dartStabilizer_of_infinite_fg_isVirtuallyFree`): passing to a
   finite-index free subgroup `H ≃* FreeGroup (Fin r)` (`r ≥ 1`) and pulling back the
   first-letter ray `startsWith (0, true)` along right-coset representatives yields a proper
   `S`-almost invariant cut in every infinite virtually free group, and hence an inversion-free
   `G`-tree with finite dart stabilizers and no global fixed vertex.
4. **Torsion and sharpness witnesses**
   (`Group.infinite_infiniteDihedral`, `Group.isVirtuallyFree_infiniteDihedral`,
   `Group.not_isMulTorsionFree_infiniteDihedral`,
   `Group.exists_barycentricDunwoodyGTree_infiniteDihedral`,
   `Group.exists_nontrivial_torsion_gTree_finite_dartStabilizer`,
   `Group.exists_gTree_finite_dartStabilizer_multiplicative_int`,
   `Group.sharpness_not_infinite_multiplicative_zmodTwo`,
   `Group.sharpness_not_isVirtuallyFree_multiplicative_prod_int`): concrete `[Nontrivial]`
   witnesses on the infinite dihedral group (with `2`-torsion), `Multiplicative ℤ`,
   `Multiplicative (ZMod 2)` (sharpness of `[Infinite]`), and `Multiplicative (ℤ × ℤ)`
   (sharpness of `[IsVirtuallyFree]`).

## Main declarations

* `TauCeti.SerreGraph.barycentric`, `TauCeti.SerreGraph.barycentric_V`,
  `TauCeti.SerreGraph.barycentric_E`, `TauCeti.SerreGraph.barycentric_src_false`,
  `TauCeti.SerreGraph.barycentric_src_true`, `TauCeti.SerreGraph.barycentric_tgt_false`,
  `TauCeti.SerreGraph.barycentric_tgt_true`, `TauCeti.SerreGraph.barycentric_rev`.
* `TauCeti.SerreGraph.Aut.geomEdgeEquiv`, `TauCeti.SerreGraph.Aut.barycentric`,
  `TauCeti.SerreGraph.barycentricAutHom`, `TauCeti.SerreGraph.barycentricAutHom_equivE_ne_rev`,
  `TauCeti.SerreGraph.Connected.barycentric`, `TauCeti.SerreGraph.IsAcyclic.barycentric`,
  `TauCeti.SerreGraph.IsTree.barycentric`.
* `Group.barycentricDunwoodyGTree`, `Group.finite_stabilizer_barycentricDunwoodyGTree_dart`,
  `Group.not_isEllipticSubgroup_top_barycentricDunwoodyGTree`.
* `Group.exists_properAlmostInvariant_of_infinite_isVirtuallyFree`,
  `Group.exists_gTree_finite_dartStabilizer_of_infinite_fg_isVirtuallyFree`.
* `Group.infinite_infiniteDihedral`, `Group.isVirtuallyFree_infiniteDihedral`,
  `Group.not_isMulTorsionFree_infiniteDihedral`,
  `Group.exists_barycentricDunwoodyGTree_infiniteDihedral`,
  `Group.exists_nontrivial_torsion_gTree_finite_dartStabilizer`,
  `Group.exists_gTree_finite_dartStabilizer_multiplicative_int`,
  `Group.sharpness_not_infinite_multiplicative_zmodTwo`,
  `Group.sharpness_not_isVirtuallyFree_multiplicative_prod_int`.
-/

public section

universe u v

namespace TauCeti.SerreGraph

section Barycentric

/-- The first barycentric subdivision `sd(Γ)` of a Serre graph `Γ`, placing a midpoint vertex
in `Γ.GeomEdge` on each geometric edge `{e, rev e}` and splitting each dart `e` into `(e, false)`
from `Sum.inl (Γ.src e)` to `Sum.inr (Γ.toGeomEdge e)` and `(e, true)` in the opposite
direction. -/
@[expose] def barycentric (Γ : SerreGraph.{u, v}) : SerreGraph.{max u v, v} where
  V := Γ.V ⊕ Γ.GeomEdge
  E := Γ.E × Bool
  src
    | (e, false) => Sum.inl (Γ.src e)
    | (e, true) => Sum.inr (Γ.toGeomEdge e)
  rev
    | (e, b) => (e, !b)
  rev_rev := by rintro ⟨e, b⟩; cases b <;> rfl
  rev_ne := by rintro ⟨e, b⟩ h; cases b <;> simp at h

/-- The vertex type of `Γ.barycentric` is `Γ.V ⊕ Γ.GeomEdge`. -/
@[simp] theorem barycentric_V (Γ : SerreGraph.{u, v}) :
    Γ.barycentric.V = (Γ.V ⊕ Γ.GeomEdge) := rfl

/-- The dart type of `Γ.barycentric` is `Γ.E × Bool`. -/
@[simp] theorem barycentric_E (Γ : SerreGraph.{u, v}) :
    Γ.barycentric.E = (Γ.E × Bool) := rfl

/-- Source of a forward half-dart `(e, false)` in `Γ.barycentric`. -/
@[simp] theorem barycentric_src_false (Γ : SerreGraph.{u, v}) (e : Γ.E) :
    Γ.barycentric.src (e, false) = Sum.inl (Γ.src e) := rfl

/-- Source of a backward half-dart `(e, true)` in `Γ.barycentric`. -/
@[simp] theorem barycentric_src_true (Γ : SerreGraph.{u, v}) (e : Γ.E) :
    Γ.barycentric.src (e, true) = Sum.inr (Γ.toGeomEdge e) := rfl

/-- Target of a forward half-dart `(e, false)` in `Γ.barycentric`. -/
@[simp] theorem barycentric_tgt_false (Γ : SerreGraph.{u, v}) (e : Γ.E) :
    Γ.barycentric.tgt (e, false) = Sum.inr (Γ.toGeomEdge e) := rfl

/-- Target of a backward half-dart `(e, true)` in `Γ.barycentric`. -/
@[simp] theorem barycentric_tgt_true (Γ : SerreGraph.{u, v}) (e : Γ.E) :
    Γ.barycentric.tgt (e, true) = Sum.inl (Γ.src e) := rfl

/-- Reversal of a half-dart `(e, b)` in `Γ.barycentric`. -/
@[simp] theorem barycentric_rev (Γ : SerreGraph.{u, v}) (e : Γ.E) (b : Bool) :
    Γ.barycentric.rev (e, b) = (e, !b) := rfl

/-- Equivalence on geometric edges `Γ.GeomEdge` induced by a Serre-graph automorphism `α`. -/
@[expose] def Aut.geomEdgeEquiv {Γ : SerreGraph.{u, v}} (α : Γ.Aut) :
    Γ.GeomEdge ≃ Γ.GeomEdge where
  toFun := GeomEdge.lift Γ (fun e ↦ Γ.toGeomEdge (α.equivE e)) fun e ↦ by
    rw [α.map_rev, Γ.toGeomEdge_rev]
  invFun := GeomEdge.lift Γ (fun e ↦ Γ.toGeomEdge (α.equivE.symm e)) fun e ↦ by
    have hinv : α.equivE.symm (Γ.rev e) = Γ.rev (α.equivE.symm e) := by
      rw [Equiv.symm_apply_eq, α.map_rev, Equiv.apply_symm_apply]
    rw [hinv, Γ.toGeomEdge_rev]
  left_inv x := by
    obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective x
    simp
  right_inv x := by
    obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective x
    simp

/-- Action of `α.geomEdgeEquiv` on `Γ.toGeomEdge e`. -/
@[simp] theorem Aut.geomEdgeEquiv_toGeomEdge {Γ : SerreGraph.{u, v}} (α : Γ.Aut) (e : Γ.E) :
    α.geomEdgeEquiv (Γ.toGeomEdge e) = Γ.toGeomEdge (α.equivE e) := by
  change GeomEdge.lift Γ (fun e ↦ Γ.toGeomEdge (α.equivE e)) _ (Γ.toGeomEdge e) = _
  exact GeomEdge.lift_toGeomEdge Γ _ _ e

/-- Action of a graph automorphism `α : Γ.Aut` on the barycentric subdivision `Γ.barycentric`. -/
@[expose] def Aut.barycentric {Γ : SerreGraph.{u, v}} (α : Γ.Aut) : Γ.barycentric.Aut where
  equivV := Equiv.sumCongr α.equivV (Aut.geomEdgeEquiv α)
  equivE := Equiv.prodCongr α.equivE (Equiv.refl Bool)
  map_src d := by
    rcases d with ⟨e, false | true⟩
    · exact congrArg Sum.inl (α.map_src e)
    · exact congrArg Sum.inr (Aut.geomEdgeEquiv_toGeomEdge α e).symm
  map_rev d := by
    rcases d with ⟨e, false | true⟩ <;> rfl

/-- Action of `α.barycentric` on an original vertex `Sum.inl v`. -/
theorem Aut.barycentric_equivV_inl {Γ : SerreGraph.{u, v}} (α : Γ.Aut) (v : Γ.V) :
    α.barycentric.equivV (Sum.inl v) = Sum.inl (α.equivV v) := rfl

/-- Action of `α.barycentric` on a midpoint vertex `Sum.inr (Γ.toGeomEdge e)`. -/
theorem Aut.barycentric_equivV_inr_toGeomEdge {Γ : SerreGraph.{u, v}}
    (α : Γ.Aut) (e : Γ.E) :
    α.barycentric.equivV (Sum.inr (Γ.toGeomEdge e)) = Sum.inr (Γ.toGeomEdge (α.equivE e)) :=
  congrArg Sum.inr (Aut.geomEdgeEquiv_toGeomEdge α e)

/-- Action of `α.barycentric` on a half-dart `(e, b)`. -/
theorem Aut.barycentric_equivE {Γ : SerreGraph.{u, v}} (α : Γ.Aut) (e : Γ.E)
    (b : Bool) : α.barycentric.equivE (e, b) = (α.equivE e, b) := rfl

/-- Functoriality on the identity automorphism. -/
theorem Aut.barycentric_one (Γ : SerreGraph.{u, v}) :
    (1 : Γ.Aut).barycentric = 1 := by
  apply Iso.ext
  · rintro (v | x)
    · rfl
    · obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective x
      exact congrArg Sum.inr (Aut.geomEdgeEquiv_toGeomEdge 1 e)
  · rintro ⟨e, b⟩
    rfl

/-- Functoriality on composition of automorphisms. -/
theorem Aut.barycentric_mul {Γ : SerreGraph.{u, v}} (α β : Γ.Aut) :
    (α * β).barycentric = α.barycentric * β.barycentric := by
  apply Iso.ext
  · rintro (v | x)
    · rfl
    · obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective x
      change Sum.inr ((α * β).geomEdgeEquiv (Γ.toGeomEdge e)) =
        Sum.inr (α.geomEdgeEquiv (β.geomEdgeEquiv (Γ.toGeomEdge e)))
      rw [Aut.geomEdgeEquiv_toGeomEdge, Aut.geomEdgeEquiv_toGeomEdge, Aut.geomEdgeEquiv_toGeomEdge]
      rfl
  · rintro ⟨e, b⟩
    rfl

/-- The group homomorphism `Γ.Aut →* Γ.barycentric.Aut` induced by barycentric subdivision. -/
@[expose] def barycentricAutHom (Γ : SerreGraph.{u, v}) : Γ.Aut →* Γ.barycentric.Aut where
  toFun := Aut.barycentric
  map_one' := Aut.barycentric_one Γ
  map_mul' := Aut.barycentric_mul

/-- Evaluation of `barycentricAutHom` as `Aut.barycentric`. -/
@[simp] theorem barycentricAutHom_apply (Γ : SerreGraph.{u, v}) (α : Γ.Aut) :
    Γ.barycentricAutHom α = α.barycentric := rfl

/-- Every automorphism in the image of `Γ.barycentricAutHom` acts without edge inversions:
because `(e, false)` and `(e, true)` have opposite `Bool` flags, no automorphism maps a dart
of `Γ.barycentric` to its reverse. -/
theorem barycentricAutHom_equivE_ne_rev {Γ : SerreGraph.{u, v}} (α : Γ.Aut)
    (d : Γ.barycentric.E) : (Γ.barycentricAutHom α).equivE d ≠ Γ.barycentric.rev d := by
  rcases d with ⟨e, b⟩
  intro h
  have hb := congrArg Prod.snd h
  simp only [barycentricAutHom_apply, Aut.barycentric_equivE, barycentric_rev] at hb
  cases b <;> simp at hb

private def subdividePath {Γ : SerreGraph.{u, v}} {a : Γ.V} :
    ∀ {b : Γ.V}, Γ.Path a b → Γ.barycentric.Path (Sum.inl a) (Sum.inl b)
  | _, .nil => .nil
  | _, .cons p e =>
    let d₁ : @Quiver.Hom Γ.barycentric.V Γ.barycentric.toQuiver (Sum.inl _)
        (Sum.inr (Γ.toGeomEdge e.1)) :=
      ⟨(e.1, false), congrArg Sum.inl e.2.1, rfl⟩
    let d₂ : @Quiver.Hom Γ.barycentric.V Γ.barycentric.toQuiver
        (Sum.inr (Γ.toGeomEdge e.1)) (Sum.inl _) :=
      ⟨(Γ.rev e.1, true), congrArg Sum.inr (Γ.toGeomEdge_rev e.1),
        congrArg Sum.inl ((Γ.src_rev e.1).trans e.2.2)⟩
    ((subdividePath p).cons d₁).cons d₂

/-- Barycentric subdivision preserves connectedness of Serre graphs. -/
theorem Connected.barycentric {Γ : SerreGraph.{u, v}} (hC : Γ.Connected) :
    Γ.barycentric.Connected := by
  rw [connected_iff] at hC ⊢
  obtain ⟨⟨v₀⟩, hpre⟩ := hC
  refine ⟨⟨Sum.inl v₀⟩, preconnected_of_forall_nonempty_path Γ.barycentric (Sum.inl v₀) ?_⟩
  rintro (v | x)
  · obtain ⟨p⟩ := (preconnected_iff Γ).mp hpre v₀ v
    exact ⟨subdividePath p⟩
  · obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective x
    obtain ⟨p⟩ := (preconnected_iff Γ).mp hpre v₀ (Γ.src e)
    let d : @Quiver.Hom Γ.barycentric.V Γ.barycentric.toQuiver
        (Sum.inl (Γ.src e)) (Sum.inr (Γ.toGeomEdge e)) :=
      ⟨(e, false), rfl, rfl⟩
    exact ⟨(subdividePath p).cons d⟩

private lemma path_comp_nil_serre (Γ : SerreGraph.{u, v}) {a b : Γ.V} (p : Γ.Path a b) :
    p.comp Quiver.Path.nil = p := Quiver.Path.comp_nil p

private lemma path_nil_comp_serre (Γ : SerreGraph.{u, v}) {a b : Γ.V} (p : Γ.Path a b) :
    Quiver.Path.nil.comp p = p := Quiver.Path.nil_comp p

private lemma path_comp_assoc_serre (Γ : SerreGraph.{u, v}) {a b c d : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) (r : Γ.Path c d) :
    (p.comp q).comp r = p.comp (q.comp r) := Quiver.Path.comp_assoc p q r

private lemma path_reverse_toPath_serre (Γ : SerreGraph.{u, v}) {a b : Γ.V} (e : Quiver.Hom a b) :
    (e.toPath : Γ.Path a b).reverse = (Quiver.reverse e).toPath := rfl

private instance barycentricSumQuiver (Γ : SerreGraph.{u, v}) : Quiver (Γ.V ⊕ Γ.GeomEdge) :=
  Γ.barycentric.toQuiver

private lemma collapse_inl_path {Γ : SerreGraph.{u, v}} :
    ∀ (n : ℕ) (v₁ v₂ : Γ.V) (p : Γ.barycentric.Path (Sum.inl v₁) (Sum.inl v₂)),
      p.length = n → Path.IsReduced Γ.barycentric p →
      ∃ q : Γ.Path v₁ v₂, Path.IsReduced Γ q ∧ 2 * q.length = p.length ∧
        ∀ e₀ : Γ.E, (Path.darts Γ q).getLast? = some e₀ →
          (Path.darts Γ.barycentric p).getLast? = some (Γ.rev e₀, true) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v₁ v₂ p hlen hp
    cases p with
    | nil => exact ⟨.nil, Path.isReduced_nil Γ _, rfl, by simp⟩
    | @cons w _ q_pre d₂ =>
      have hsrc₂ := d₂.2.1
      have htgt₂ := d₂.2.2
      rcases hd₂ : d₂.1 with ⟨f, b₂⟩
      rw [hd₂] at hsrc₂ htgt₂
      have hb₂ : b₂ = true := by
        cases b₂ with
        | false => simp at htgt₂
        | true => rfl
      subst hb₂
      have htgt₂' : Γ.src f = v₂ := Sum.inl.inj htgt₂
      cases q_pre with
      | nil => simp at hsrc₂
      | @cons z _ r d₁ =>
        have hsrc₁ := d₁.2.1
        have htgt₁ := d₁.2.2
        rcases hd₁ : d₁.1 with ⟨e, b₁⟩
        rw [hd₁] at hsrc₁ htgt₁
        have hb₁ : b₁ = false := by
          cases b₁ with
          | false => rfl
          | true =>
            have htgt₁' : Sum.inl (Γ.src e) = Sum.inr (Γ.toGeomEdge f) :=
              htgt₁.trans hsrc₂.symm
            simp at htgt₁'
        subst hb₁
        have hgeom : Γ.toGeomEdge e = Γ.toGeomEdge f :=
          Sum.inr.inj (htgt₁.trans hsrc₂.symm)
        have hne_fe : f ≠ e := by
          have hne := ((Path.isReduced_cons_cons Γ.barycentric r d₁ d₂).mp hp).2
          intro hfe
          apply hne
          rw [hd₂, hd₁, hfe]
          rfl
        have hf_rev : f = Γ.rev e :=
          (Γ.toGeomEdge_eq_toGeomEdge_iff.mp hgeom).resolve_left hne_fe
        have hv₂_tgt : v₂ = Γ.tgt e := by
          rw [← htgt₂', hf_rev, Γ.src_rev]
        have hsrc₁' : (Sum.inl (Γ.src e) : Γ.barycentric.V) = z := hsrc₁
        subst hsrc₁'
        have hr_red : Path.IsReduced Γ.barycentric r :=
          ((hp.of_cons Γ.barycentric).of_cons Γ.barycentric)
        have hr_len : r.length < n :=
          hlen ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2)
        obtain ⟨q₀, hq₀_red, hq₀_len, hq₀_last⟩ := ih _ hr_len v₁ (Γ.src e) r rfl hr_red
        let e_hom : @Quiver.Hom Γ.V Γ.toQuiver (Γ.src e) v₂ := ⟨e, rfl, hv₂_tgt.symm⟩
        refine ⟨q₀.cons e_hom, ?_, ?_, ?_⟩
        · cases q₀ with
          | nil => exact Path.isReduced_toPath Γ e_hom
          | cons q₀' e₀ =>
            rw [Path.isReduced_cons_cons]
            refine ⟨hq₀_red, ?_⟩
            have hlast_r : (Path.darts Γ.barycentric r).getLast? = some (Γ.rev e₀.1, true) :=
              hq₀_last e₀.1 (by simp)
            have hr_cons_red : Path.IsReduced Γ.barycentric (r.comp d₁.toPath) :=
              hp.of_cons Γ.barycentric
            have hchain := (Path.isReduced_comp_iff Γ.barycentric r d₁.toPath).mp hr_cons_red
            have hdarts_d₁ : Path.darts Γ.barycentric d₁.toPath = [d₁.1] :=
              Path.darts_toPath Γ.barycentric d₁
            have hlast_d₁ : (Path.darts Γ.barycentric d₁.toPath).head? = some (e, false) :=
              congrArg List.head? (hdarts_d₁.trans (congrArg (fun x ↦ [x]) hd₁))
            have hne_step := hchain.2.2 (Γ.rev e₀.1, true) hlast_r (e, false) hlast_d₁
            intro he_eq
            apply hne_step
            exact Prod.ext he_eq rfl
        · exact congrArg (· + 2) hq₀_len
        · intro e₀ he₀
          have hq_darts : (Path.darts Γ (q₀.cons e_hom)).getLast? = some e := by
            rw [Path.darts_cons]
            simp [e_hom]
          have he₀' : e = e₀ := Option.some.inj (hq_darts.symm.trans he₀)
          subst he₀'
          have hc₁ : Path.darts Γ.barycentric (r.cons d₁) = Path.darts Γ.barycentric r ++ [d₁.1] :=
            Path.darts_cons Γ.barycentric r d₁
          have hc₂ : Path.darts Γ.barycentric ((r.cons d₁).cons d₂) =
              Path.darts Γ.barycentric (r.cons d₁) ++ [d₂.1] :=
            Path.darts_cons Γ.barycentric (r.cons d₁) d₂
          have hdarts_p : Path.darts Γ.barycentric ((r.cons d₁).cons d₂) =
              Path.darts Γ.barycentric r ++ ([(e, false), (f, true)] : List Γ.barycentric.E) := by
            calc Path.darts Γ.barycentric ((r.cons d₁).cons d₂)
              _ = Path.darts Γ.barycentric (r.cons d₁) ++ [d₂.1] := hc₂
              _ = (Path.darts Γ.barycentric r ++ [d₁.1]) ++ [d₂.1] :=
                congrArg (· ++ [d₂.1]) hc₁
              _ = Path.darts Γ.barycentric r ++ [d₁.1, d₂.1] := List.append_assoc _ _ _
              _ = Path.darts Γ.barycentric r ++ ([(e, false), (f, true)] : List Γ.barycentric.E) :=
                hd₁ ▸ hd₂ ▸ rfl
          rw [hdarts_p, List.getLast?_append_of_ne_nil _ (by simp), ← hf_rev]
          rfl

/-- Barycentric subdivision preserves acyclicity of Serre graphs. -/
theorem IsAcyclic.barycentric {Γ : SerreGraph.{u, v}} (hA : Γ.IsAcyclic) :
    Γ.barycentric.IsAcyclic := by
  have h_inl : ∀ (v : Γ.V) (p : Γ.barycentric.Path (Sum.inl v) (Sum.inl v)),
      Path.IsReduced Γ.barycentric p → p = Quiver.Path.nil := by
    intro v p hp
    obtain ⟨q, hq_red, hq_len, _⟩ := collapse_inl_path p.length v v p rfl hp
    have hq_nil : q = Quiver.Path.nil := (isAcyclic_iff Γ).mp hA v q hq_red
    subst hq_nil
    simp only [Quiver.Path.length_nil, mul_zero] at hq_len
    exact Quiver.Path.eq_nil_of_length_zero p hq_len.symm
  rw [isAcyclic_iff]
  rintro (v | x) p hp
  · exact h_inl v p hp
  · by_contra hp_ne
    have hp_len : p.length ≠ 0 := fun h0 ↦ hp_ne (Quiver.Path.eq_nil_of_length_zero p h0)
    obtain ⟨w, d₁, p', hp_eq, -⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp hp_len
    have hw_inl : ∃ v : Γ.V, w = Sum.inl v := by
      obtain ⟨⟨e, b₁⟩, hsrc₁, htgt₁⟩ := d₁
      cases b₁ with
      | false => simp at hsrc₁
      | true => exact ⟨Γ.src e, htgt₁.symm⟩
    obtain ⟨v, rfl⟩ := hw_inl
    have hred_rot : Path.reduce Γ.barycentric (p'.comp d₁.toPath) =
        Path.reduce Γ.barycentric Quiver.Path.nil := by
      rw [h_inl v _ (Path.isReduced_reduce Γ.barycentric _)]
      exact (Path.reduce_eq_self_of_isReduced Γ.barycentric _
        (Path.isReduced_nil Γ.barycentric _)).symm
    have hhom_rot : Path.Homotopic Γ.barycentric (p'.comp d₁.toPath) Quiver.Path.nil :=
      (Path.homotopic_iff_reduce_eq Γ.barycentric).mpr hred_rot
    have hhom_p' : Path.Homotopic Γ.barycentric p' (Quiver.reverse d₁).toPath := by
      have h1 : Path.Homotopic Γ.barycentric p'
          ((p'.comp d₁.toPath).comp (Quiver.reverse d₁).toPath) := by
        have hbase := (Path.Homotopic.comp_reverse Γ.barycentric d₁.toPath).symm.comp_left
          Γ.barycentric p'
        have hleft : p'.comp Quiver.Path.nil = p' := Quiver.Path.comp_nil p'
        have hright : p'.comp (d₁.toPath.comp d₁.toPath.reverse) =
            (p'.comp d₁.toPath).comp (Quiver.reverse d₁).toPath :=
          (Quiver.Path.comp_assoc p' d₁.toPath (Quiver.reverse d₁).toPath).symm
        exact hleft ▸ hright ▸ hbase
      have h2 : Path.Homotopic Γ.barycentric
          ((p'.comp d₁.toPath).comp (Quiver.reverse d₁).toPath)
          (Quiver.reverse d₁).toPath := by
        have hright := hhom_rot.comp_right Γ.barycentric (Quiver.reverse d₁).toPath
        have hnil : Quiver.Path.nil.comp (Quiver.reverse d₁).toPath = (Quiver.reverse d₁).toPath :=
          Quiver.Path.nil_comp _
        exact hnil ▸ hright
      exact h1.trans h2
    have hp'_red : Path.IsReduced Γ.barycentric p' :=
      (hp_eq ▸ hp).of_comp_right Γ.barycentric
    have hp'_eq : p' = (Quiver.reverse d₁).toPath :=
      Path.Homotopic.eq_of_isReduced Γ.barycentric hhom_p' hp'_red
        (Path.isReduced_toPath Γ.barycentric _)
    have hp_back : p = (Quiver.Path.nil.cons d₁).cons (Quiver.reverse d₁) := by
      rw [hp_eq, hp'_eq]
      rfl
    have hnot := ((Path.isReduced_cons_cons Γ.barycentric Quiver.Path.nil d₁
      (Quiver.reverse d₁)).mp (hp_back ▸ hp)).2
    exact hnot (reverse_val Γ.barycentric d₁)

/-- Barycentric subdivision preserves the Serre tree property. -/
theorem IsTree.barycentric {Γ : SerreGraph.{u, v}} (hT : Γ.IsTree) :
    Γ.barycentric.IsTree := by
  rw [isTree_iff] at hT ⊢
  exact ⟨hT.1.barycentric, hT.2.barycentric⟩

end Barycentric

end TauCeti.SerreGraph

namespace Group

open scoped Pointwise

section BarycentricDunwoodyTree

/-- Given a nested minimal proper `S`-cut `A` in an arbitrary group `G` (without torsion-freeness),
the barycentric subdivision of `dunwoodySerreGraph` with the induced `G`-action is an
inversion-free `G`-tree. -/
@[expose] noncomputable def barycentricDunwoodyGTree {G : Type u} [Group G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A)) :
    TauCeti.GTree.{u, u, u} G where
  toSerreGraph := (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).barycentric
  isTree := (dunwoodySerreGraph_isTree hS_fin hS_symm hS_gen hA hnested).barycentric
  action := (TauCeti.SerreGraph.barycentricAutHom _).comp
    (dunwoodyAction hS_fin hS_symm hS_gen hA hnested)
  action_smul_ne_rev g d :=
    TauCeti.SerreGraph.barycentricAutHom_equivE_ne_rev
      (dunwoodyAction hS_fin hS_symm hS_gen hA hnested g) d

/-- The action of `G` on a dart of `barycentricDunwoodyGTree`. -/
theorem barycentricDunwoodyGTree_smul_dart {G : Type u} [Group G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (g : G) (d : (barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA hnested).E) :
    (g • d : dunwoodyDirectedCut A × Bool) = (dunwoodySmulDart g d.1, d.2) := by
  rw [TauCeti.GTree.smul_dart_def, TauCeti.SerreGraph.Aut.smul_dart_def]
  rfl

/-- The action of `G` on a vertex of `barycentricDunwoodyGTree` mapped from `Sum.inl O`. -/
theorem barycentricDunwoodyGTree_smul_vertex_inl {G : Type u} [Group G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (g : G) (v : (barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA hnested).V)
    (O : DunwoodyConsistentOrientation A)
    (hv : (v : DunwoodyConsistentOrientation A ⊕
      (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).GeomEdge) = Sum.inl O) :
    (g • v : DunwoodyConsistentOrientation A ⊕
        (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).GeomEdge) =
      Sum.inl (dunwoodySmulOrientation hS_fin hS_symm hS_gen hA g O) := by
  rw [TauCeti.GTree.smul_vertex_def, TauCeti.SerreGraph.Aut.smul_vertex_def]
  change ((dunwoodyAction hS_fin hS_symm hS_gen hA hnested g).barycentric.equivV) v = _
  rw [hv]
  rfl

/-- The action of `G` on a vertex of `barycentricDunwoodyGTree` mapped from a midpoint
`Sum.inr ((dunwoodySerreGraph ...).toGeomEdge E)`. -/
theorem barycentricDunwoodyGTree_smul_vertex_inr {G : Type u} [Group G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (g : G) (v : (barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA hnested).V)
    (E : dunwoodyDirectedCut A)
    (hv : (v : DunwoodyConsistentOrientation A ⊕
        (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).GeomEdge) =
      Sum.inr ((dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).toGeomEdge E)) :
    (g • v : DunwoodyConsistentOrientation A ⊕
        (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).GeomEdge) =
      Sum.inr ((dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).toGeomEdge
        (dunwoodySmulDart g E)) := by
  rw [TauCeti.GTree.smul_vertex_def, TauCeti.SerreGraph.Aut.smul_vertex_def]
  change ((dunwoodyAction hS_fin hS_symm hS_gen hA hnested g).barycentric.equivV) v = _
  rw [hv]
  exact TauCeti.SerreGraph.Aut.barycentric_equivV_inr_toGeomEdge
    (dunwoodyAction hS_fin hS_symm hS_gen hA hnested g) E

/-- Every dart stabilizer in `barycentricDunwoodyGTree` is finite: any element stabilizing `(E, b)`
stabilizes the proper `S`-almost invariant cut `E.1`. -/
theorem finite_stabilizer_barycentricDunwoodyGTree_dart {G : Type u} [Group G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (d : (barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA hnested).E) :
    Finite (MulAction.stabilizer G d) := by
  have hE_prop : IsProperAlmostInvariant S d.1.1 :=
    ((isMinimalProperCut_iff S d.1.1).mp
      (isMinimalProperCut_of_mem_dunwoodyDirectedCut hA d.1.2)).1
  have hfin_set : {g : G | g • d.1.1 = d.1.1 ∨ g • d.1.1 = d.1.1ᶜ}.Finite :=
    finite_smul_eq_or_compl hS_symm hS_gen hE_prop
  have hsub : (MulAction.stabilizer G d : Set G) ⊆
      {g : G | g • d.1.1 = d.1.1 ∨ g • d.1.1 = d.1.1ᶜ} := by
    intro g hg
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hg
    have hg' : (g • d : dunwoodyDirectedCut A × Bool) = (d : dunwoodyDirectedCut A × Bool) := hg
    rw [barycentricDunwoodyGTree_smul_dart] at hg'
    have hE_eq : dunwoodySmulDart g d.1 = d.1 := (Prod.mk.inj hg').1
    exact .inl (congrArg Subtype.val hE_eq)
  exact (hfin_set.subset hsub).to_subtype

/-- `G` has no global fixed vertex in `barycentricDunwoodyGTree`. -/
theorem not_isEllipticSubgroup_top_barycentricDunwoodyGTree {G : Type u} [Group G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A)) :
    ¬ (barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA hnested).IsEllipticSubgroup ⊤ := by
  intro hell
  rw [TauCeti.GTree.isEllipticSubgroup_iff_forall] at hell
  have hA_proper : IsProperCut A :=
    ((isProperAlmostInvariant_iff S A).mp ((isMinimalProperCut_iff S A).mp hA).1).2
  obtain ⟨v, hv⟩ := hell
  rcases hv_sum : (v : DunwoodyConsistentOrientation A ⊕
      (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).GeomEdge) with O | x
  · have hv' : ∀ g : G, dunwoodySmulOrientation hS_fin hS_symm hS_gen hA g O = O := fun g ↦ by
      have hfix := congrArg (fun u : (barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA hnested).V ↦
        (u : DunwoodyConsistentOrientation A ⊕
          (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).GeomEdge))
        (hv g (Subgroup.mem_top g))
      rw [barycentricDunwoodyGTree_smul_vertex_inl hS_fin hS_symm hS_gen hA hnested g v O hv_sum,
        hv_sum] at hfix
      exact Sum.inl.inj hfix
    let d₀ : dunwoodyDirectedCut A := ⟨A, mem_dunwoodyDirectedCut_self A⟩
    obtain ⟨E, hE_mem, hE_cuts⟩ : ∃ E : dunwoodyDirectedCut A, E ∈ O.carrier ∧ IsProperCut E.1 := by
      by_cases hA_mem : d₀ ∈ O.carrier
      · exact ⟨d₀, hA_mem, hA_proper⟩
      · exact ⟨dunwoodyRev d₀,
          by_contra fun hnot ↦ hA_mem ((O.mem_iff_notMem_rev d₀).mpr hnot),
          isProperCut_compl_iff.mpr hA_proper⟩
    let f : G → dunwoodyDirectedCut A := fun x ↦ dunwoodySmulDart x⁻¹ E
    have hmap : ∀ x ∈ E.1ᶜ, f x ∈ O.carrier \ dunwoodyPrincipalSet A 1 := by
      intro x hx
      refine ⟨?_, ?_⟩
      · change dunwoodySmulDart x⁻¹ E ∈ O.carrier
        rw [← hv' x⁻¹]
        change dunwoodySmulDart (x⁻¹)⁻¹ (dunwoodySmulDart x⁻¹ E) ∈ O.carrier
        rw [← dunwoodySmulDart_mul, inv_inv, mul_inv_cancel, dunwoodySmulDart_one]
        exact hE_mem
      · intro hx1
        change (1 : G) ∈ x⁻¹ • E.1 at hx1
        rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mul_one] at hx1
        exact hx hx1
    have hE_prop : IsProperAlmostInvariant S E.1 :=
      ((isMinimalProperCut_iff S E.1).mp (isMinimalProperCut_of_mem_dunwoodyDirectedCut hA E.2)).1
    have hH_fin : {g : G | g • E.1 = E.1 ∨ g • E.1 = E.1ᶜ}.Finite :=
      finite_smul_eq_or_compl hS_symm hS_gen hE_prop
    have hfiber_fin : ∀ F : dunwoodyDirectedCut A, {x : G | f x = F}.Finite := by
      intro F
      by_cases hne : {x : G | f x = F}.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hinj : Set.InjOn (fun x : G ↦ x₀ * x⁻¹) {x : G | f x = F} := by
          intro x₁ _ x₂ _ heq
          exact inv_injective (mul_left_cancel heq)
        refine (hH_fin.subset ?_).of_finite_image hinj
        rintro _ ⟨x, hx, rfl⟩
        left
        have hfx : x⁻¹ • E.1 = x₀⁻¹ • E.1 := congrArg Subtype.val (hx.trans hx₀.symm)
        rw [mul_smul, hfx, smul_inv_smul]
      · exact Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.finite_empty
    have hfin_im : (O.carrier \ dunwoodyPrincipalSet A 1).Finite := O.finite_sdiff_one
    have hsub_union : E.1ᶜ ⊆ ⋃ F ∈ O.carrier \ dunwoodyPrincipalSet A 1, {x : G | f x = F} :=
      fun x hx ↦ Set.mem_biUnion (hmap x hx) rfl
    have hEc_fin : E.1ᶜ.Finite := (hfin_im.biUnion fun F _ ↦ hfiber_fin F).subset hsub_union
    exact ((isProperCut_iff E.1).mp hE_cuts).2 hEc_fin
  · obtain ⟨E, rfl⟩ :=
      (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).toGeomEdge_surjective x
    have hE_prop : IsProperAlmostInvariant S E.1 :=
      ((isMinimalProperCut_iff S E.1).mp (isMinimalProperCut_of_mem_dunwoodyDirectedCut hA E.2)).1
    have hH_fin : {g : G | g • E.1 = E.1 ∨ g • E.1 = E.1ᶜ}.Finite :=
      finite_smul_eq_or_compl hS_symm hS_gen hE_prop
    have hall : (Set.univ : Set G) ⊆ {g : G | g • E.1 = E.1 ∨ g • E.1 = E.1ᶜ} := by
      intro g _
      have hfix := congrArg (fun u : (barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA hnested).V ↦
        (u : DunwoodyConsistentOrientation A ⊕
          (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).GeomEdge))
        (hv g (Subgroup.mem_top g))
      rw [barycentricDunwoodyGTree_smul_vertex_inr hS_fin hS_symm hS_gen hA hnested g v E hv_sum,
        hv_sum] at hfix
      have hgeom :=
        (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).toGeomEdge_eq_toGeomEdge_iff.mp
          (Sum.inr.inj hfix)
      rcases hgeom with heq | heq
      · exact .inl (congrArg Subtype.val heq).symm
      · exact .inr (by
          have hval : E.1 = (g • E.1)ᶜ := congrArg Subtype.val heq
          rw [← compl_compl (g • E.1), ← hval])
    have hG_fin : (Set.univ : Set G).Finite := hH_fin.subset hall
    exact ((isProperCut_iff A).mp hA_proper).1 (hG_fin.subset (Set.subset_univ A))

end BarycentricDunwoodyTree

section VirtuallyFreeCuts

private lemma norm_le_of_startsWith_xor {α : Type*} [DecidableEq α] {w : α × Bool}
    {u d : FreeGroup α} (hu : u ∈ FreeGroup.startsWith w) (hud : u * d ∉ FreeGroup.startsWith w) :
    FreeGroup.norm u ≤ FreeGroup.norm d := by
  have hnorm := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength u (u * d)
  have hmul : u⁻¹ * (u * d) = d := inv_mul_cancel_left u d
  rw [hmul] at hnorm
  have hpref : List.commonPrefixLength u.toWord (u * d).toWord = 0 := by
    by_contra hne0
    have hpos : 0 < List.commonPrefixLength u.toWord (u * d).toWord := Nat.pos_of_ne_zero hne0
    obtain ⟨l₁, hl₁⟩ := FreeGroup.mem_startsWith_iff_exists_toWord_eq_cons.mp hu
    cases h2 : (u * d).toWord with
    | nil => simp [hl₁, h2] at hpos
    | cons b l₂ =>
      rw [hl₁, h2, List.commonPrefixLength_cons_cons] at hpos
      split_ifs at hpos with hwb
      · subst hwb
        exact hud (FreeGroup.mem_startsWith_iff_exists_toWord_eq_cons.mpr ⟨l₂, h2⟩)
      · simp at hpos
  rw [hpref, mul_zero, add_zero] at hnorm
  omega

private lemma finite_list_length_le {α : Type*} [Finite α] (M : ℕ) :
    {L : List α | L.length ≤ M}.Finite := by
  induction M with
  | zero =>
    refine (Set.finite_singleton ([] : List α)).subset ?_
    intro L hL
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hL)
  | succ m ih =>
    refine ((Set.finite_singleton ([] : List α)).union
      ((Set.finite_univ.prod ih).image (fun p : α × List α ↦ p.1 :: p.2))).subset ?_
    intro L hL
    cases L with
    | nil => exact .inl rfl
    | cons a t =>
      exact .inr ⟨(a, t), ⟨trivial, Nat.succ_le_succ_iff.mp hL⟩, rfl⟩

private lemma finite_norm_le_freeGroup_fin (r M : ℕ) :
    {u : FreeGroup (Fin r) | FreeGroup.norm u ≤ M}.Finite := by
  have hlist : {L : List (Fin r × Bool) | L.length ≤ M}.Finite :=
    finite_list_length_le M
  refine hlist.preimage (f := fun u : FreeGroup (Fin r) ↦ u.toWord) ?_
  intro u₁ _ u₂ _ heq
  exact FreeGroup.toWord_injective heq

/-- Every infinite virtually free group `G` with a finite symmetric generating set `S` admits a
proper `S`-almost invariant cut `A ⊆ G`. -/
theorem exists_properAlmostInvariant_of_infinite_isVirtuallyFree {G : Type u} [Group G]
    [Infinite G] [IsVirtuallyFree G] {S : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤) :
    ∃ A : Set G, IsProperAlmostInvariant S A := by
  classical
  have : Group.FG G := Group.fg_iff.mpr ⟨S, hS_gen, hS_fin⟩
  obtain ⟨H, r, hH_FI, ⟨e⟩⟩ :=
    (isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin G).mp ‹IsVirtuallyFree G›
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let sec : (G ⧸ H) → G := Function.surjInv QuotientGroup.mk_surjective
  let t : (G ⧸ H) → G := fun q ↦ (sec q)⁻¹
  let q_of : G → (G ⧸ H) := fun g ↦ QuotientGroup.mk g⁻¹
  have hmem_H : ∀ g : G, g * (t (q_of g))⁻¹ ∈ H := by
    intro g
    dsimp only [t, q_of]
    rw [inv_inv]
    have hmk : QuotientGroup.mk (sec (QuotientGroup.mk g⁻¹)) = QuotientGroup.mk g⁻¹ :=
      Function.surjInv_eq QuotientGroup.mk_surjective (QuotientGroup.mk g⁻¹)
    have hq : (sec (QuotientGroup.mk g⁻¹))⁻¹ * g⁻¹ ∈ H := QuotientGroup.eq.mp hmk
    have hinv := H.inv_mem hq
    simpa [mul_inv_rev, inv_inv] using hinv
  let n_of : G → H := fun g ↦ ⟨g * (t (q_of g))⁻¹, hmem_H g⟩
  have hdecomp : ∀ g : G, (n_of g : G) * t (q_of g) = g := fun g ↦ by
    simp [n_of]
  have hdecomp_unique : ∀ (g : G) (n : H) (q : G ⧸ H),
      (n : G) * t q = g → n = n_of g ∧ q = q_of g := by
    intro g n q hng
    have hmk_eq : QuotientGroup.mk g⁻¹ = q := by
      have h1 : g⁻¹ = (t q)⁻¹ * (n : G)⁻¹ := by
        rw [← hng, mul_inv_rev]
      rw [h1]
      have h2 : (QuotientGroup.mk ((t q)⁻¹ * (n : G)⁻¹) : G ⧸ H) =
          QuotientGroup.mk (t q)⁻¹ := by
        rw [QuotientGroup.eq]
        simp [mul_assoc]
      rw [h2]
      dsimp only [t]
      rw [inv_inv]
      exact Function.surjInv_eq QuotientGroup.mk_surjective q
    have hq_eq : q = q_of g := hmk_eq.symm
    subst hq_eq
    refine ⟨Subtype.ext ?_, rfl⟩
    have := congrArg (· * (t (q_of g))⁻¹) hng
    simpa [n_of, mul_assoc] using this
  have h_inf_H : Infinite H := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have hfin_G : Finite G :=
      Finite.of_injective (fun g : G ↦ (n_of g, q_of g)) fun g₁ g₂ heq ↦ by
        have hn : n_of g₁ = n_of g₂ := congrArg Prod.fst heq
        have hq : q_of g₁ = q_of g₂ := congrArg Prod.snd heq
        rw [← hdecomp g₁, ← hdecomp g₂, hn, hq]
    exact not_finite G
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr_eq0 : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst hr_eq0
    have hsub_H : Subsingleton H := e.symm.injective.subsingleton
    exact not_finite H
  let x₀ : Fin r := ⟨0, hr_pos⟩
  let w₀ : Fin r × Bool := (x₀, true)
  let Bplus : Set H := {h : H | e.symm h ∈ FreeGroup.startsWith w₀}
  let A : Set G := {g : G | n_of g ∈ Bplus}
  refine ⟨A, ?_⟩
  rw [isProperAlmostInvariant_iff, isProperCut_iff, isAlmostInvariant_iff]
  have hB_inf : Bplus.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ e (FreeGroup.of x₀ ^ (k + 1))) ?_ ?_
    · intro m n hmn
      have hpow := congrArg FreeGroup.norm (e.injective hmn)
      simp only [FreeGroup.norm_of_pow] at hpow
      omega
    · intro k
      change e.symm (e (FreeGroup.of x₀ ^ (k + 1))) ∈ FreeGroup.startsWith w₀
      rw [e.symm_apply_apply, FreeGroup.mem_startsWith_iff_exists_toWord_eq_cons]
      refine ⟨List.replicate k w₀, ?_⟩
      simp [FreeGroup.toWord_of_pow, w₀, List.replicate_succ]
  have hBc_inf : Bplusᶜ.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ e (FreeGroup.of x₀ ^ (-(k + 1 : ℤ)))) ?_ ?_
    · intro m n hmn
      have hpow := congrArg FreeGroup.norm (e.injective hmn)
      simp only [FreeGroup.norm_of_zpow] at hpow
      omega
    · intro k
      change ¬ (e.symm (e (FreeGroup.of x₀ ^ (-(k + 1 : ℤ)))) ∈ FreeGroup.startsWith w₀)
      rw [e.symm_apply_apply, FreeGroup.mem_startsWith_iff_head?_eq, FreeGroup.toWord_of_zpow]
      have hdec : decide ((0 : ℤ) ≤ -(k + 1 : ℤ)) = false := decide_eq_false (by omega)
      have habs : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
      rw [hdec, habs, List.replicate_succ, List.head?_cons]
      simp [w₀]
  let q₀ : G ⧸ H := QuotientGroup.mk 1
  have hinj_q₀ : Function.Injective (fun h : H ↦ (h : G) * t q₀) := fun h₁ h₂ heq ↦
    Subtype.ext (mul_right_cancel heq)
  have hA_inf : A.Infinite := by
    refine (hB_inf.image hinj_q₀.injOn).mono ?_
    rintro _ ⟨h, hh, rfl⟩
    have hn_eq : n_of ((h : G) * t q₀) = h := (hdecomp_unique _ h q₀ rfl).1.symm
    change n_of ((h : G) * t q₀) ∈ Bplus
    rwa [hn_eq]
  have hAc_inf : Aᶜ.Infinite := by
    refine (hBc_inf.image hinj_q₀.injOn).mono ?_
    rintro _ ⟨h, hh, rfl⟩
    have hn_eq : n_of ((h : G) * t q₀) = h := (hdecomp_unique _ h q₀ rfl).1.symm
    change n_of ((h : G) * t q₀) ∉ Bplus
    rwa [hn_eq]
  refine ⟨?_, hA_inf, hAc_inf⟩
  let outBnd : Set (G × G) := {p : G × G | p.2 ∈ S ∧ p.1 ∈ A ∧ p.1 * p.2 ∉ A}
  have hsub_cut : cutBoundary S A ⊆
      outBnd ∪ ((fun p : G × G ↦ (p.1 * p.2, p.2⁻¹)) '' outBnd) := by
    rintro ⟨g, s⟩ hgs
    rw [mem_cutBoundary_iff] at hgs
    rcases hgs with ⟨hs, ⟨hgA, hgsA⟩ | ⟨hgA, hgsA⟩⟩
    · exact .inl ⟨hs, hgA, hgsA⟩
    · refine .inr ⟨(g * s, s⁻¹), ⟨hS_symm (Set.inv_mem_inv.mpr hs), hgsA, ?_⟩, ?_⟩
      · simpa [mul_assoc] using hgA
      · simp [mul_assoc]
  have hfin_out : outBnd.Finite := by
    let F_c := (Set.univ : Set (G ⧸ H)) ×ˢ S
    have hF_c_fin : F_c.Finite := Set.finite_univ.prod hS_fin
    let M : ℕ := hF_c_fin.toFinset.sup fun qs : (G ⧸ H) × G ↦
      FreeGroup.norm (e.symm (n_of (t qs.1 * qs.2)))
    let U_M : Set (FreeGroup (Fin r)) := {u : FreeGroup (Fin r) | FreeGroup.norm u ≤ M}
    have hU_M_fin : U_M.Finite := finite_norm_le_freeGroup_fin r M
    let G_M : Set G := (fun p : (G ⧸ H) × FreeGroup (Fin r) ↦ (e p.2 : G) * t p.1) ''
      ((Set.univ : Set (G ⧸ H)) ×ˢ U_M)
    have hG_M_fin : G_M.Finite := (Set.finite_univ.prod hU_M_fin).image _
    refine (hG_M_fin.prod hS_fin).subset ?_
    rintro ⟨g, s⟩ ⟨hsS, hgA, hgsA⟩
    refine ⟨?_, hsS⟩
    have hstep : (n_of g : G) * (t (q_of g) * s) = g * s := by
      rw [← mul_assoc, hdecomp g]
    have hstep2 : ((n_of g * n_of (t (q_of g) * s) : H) : G) * t (q_of (t (q_of g) * s)) =
        g * s := by
      rw [Subgroup.coe_mul, mul_assoc, hdecomp (t (q_of g) * s), hstep]
    have hngs : n_of (g * s) = n_of g * n_of (t (q_of g) * s) :=
      (hdecomp_unique (g * s) (n_of g * n_of (t (q_of g) * s))
        (q_of (t (q_of g) * s)) hstep2).1.symm
    let u : FreeGroup (Fin r) := e.symm (n_of g)
    let d : FreeGroup (Fin r) := e.symm (n_of (t (q_of g) * s))
    have hu_mem : u ∈ FreeGroup.startsWith w₀ := hgA
    have hud_nmem : u * d ∉ FreeGroup.startsWith w₀ := by
      change e.symm (n_of g) * e.symm (n_of (t (q_of g) * s)) ∉ FreeGroup.startsWith w₀
      rw [← map_mul, ← hngs]
      exact hgsA
    have hnorm_le : FreeGroup.norm u ≤ FreeGroup.norm d :=
      norm_le_of_startsWith_xor hu_mem hud_nmem
    have hd_le_M : FreeGroup.norm d ≤ M := by
      have hmem_fin : (q_of g, s) ∈ hF_c_fin.toFinset :=
        hF_c_fin.mem_toFinset.mpr ⟨trivial, hsS⟩
      exact Finset.le_sup (f := fun qs : (G ⧸ H) × G ↦
        FreeGroup.norm (e.symm (n_of (t qs.1 * qs.2)))) hmem_fin
    refine ⟨(q_of g, u), ⟨trivial, hnorm_le.trans hd_le_M⟩, ?_⟩
    dsimp only [u]
    rw [e.apply_symm_apply, hdecomp g]
  exact (hfin_out.union (hfin_out.image _)).subset hsub_cut

/-- Every infinite finitely generated virtually free group `G` admits an inversion-free `G`-tree
with finite dart stabilizers and no global fixed vertex. -/
theorem exists_gTree_finite_dartStabilizer_of_infinite_fg_isVirtuallyFree
    {G : Type u} [Group G] [Infinite G] [Group.FG G] [IsVirtuallyFree G] :
    ∃ T : TauCeti.GTree.{u, u, u} G,
      (∀ e : T.E, Finite (MulAction.stabilizer G e)) ∧ ¬ T.IsEllipticSubgroup ⊤ := by
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  let S : Set G := S₀ ∪ S₀⁻¹
  have hS_fin : S.Finite := hS₀_fin.union hS₀_fin.inv
  have hS_symm : S⁻¹ ⊆ S := by
    intro x hx
    simp only [S, Set.mem_inv, Set.mem_union, inv_inv] at hx ⊢
    exact hx.symm
  have hS_gen : Subgroup.closure S = ⊤ :=
    top_le_iff.mp (hS₀_gen ▸ Subgroup.closure_mono Set.subset_union_left)
  have hex : ∃ A : Set G, IsProperAlmostInvariant S A :=
    exists_properAlmostInvariant_of_infinite_isVirtuallyFree hS_fin hS_symm hS_gen
  obtain ⟨A, hA_min, hnested, _⟩ :=
    exists_nested_minimalProperCut hS_fin hS_symm hS_gen hex
  refine ⟨barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA_min hnested, ?_, ?_⟩
  · exact finite_stabilizer_barycentricDunwoodyGTree_dart hS_fin hS_symm hS_gen hA_min hnested
  · exact not_isEllipticSubgroup_top_barycentricDunwoodyGTree hS_fin hS_symm hS_gen hA_min hnested

end VirtuallyFreeCuts

section Witnesses

private theorem zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl

private noncomputable def dihedAddHom : Multiplicative ℤ →* Equiv.Perm ℤ where
  toFun k := Equiv.addRight k.toAdd
  map_one' := by ext n; simp
  map_mul' x y := by ext n; simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, toAdd_mul]; omega

private def dihedReflOne : Equiv.Perm ℤ where
  toFun n := 1 - n
  invFun n := 1 - n
  left_inv n := by dsimp only; omega
  right_inv n := by dsimp only; omega

private lemma dihedReflOne_apply (n : ℤ) : dihedReflOne n = 1 - n := rfl

private noncomputable def dihedPermHom :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) →* Equiv.Perm ℤ :=
  Monoid.Coprod.lift
    { toFun := fun x ↦ if x.toAdd = 0 then 1 else Equiv.neg ℤ
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        obtain hx | hx := zmodTwo_eq_zero_or_one x.toAdd <;>
          obtain hy | hy := zmodTwo_eq_zero_or_one y.toAdd <;>
          ext n <;> simp [hx, hy, h11] }
    { toFun := fun y ↦ if y.toAdd = 0 then 1 else dihedReflOne
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        obtain hx | hx := zmodTwo_eq_zero_or_one x.toAdd <;>
          obtain hy | hy := zmodTwo_eq_zero_or_one y.toAdd <;>
          ext n <;> simp [hx, hy, h11, dihedReflOne_apply] }

private lemma dihedPermHom_ba_zpow (k : ℤ) :
    dihedPermHom ((Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (.ofAdd 1)) ^ k) 0 = k := by
  have hba : dihedPermHom (Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (.ofAdd 1)) =
      dihedAddHom (.ofAdd 1) := by
    ext n
    simp only [map_mul, Equiv.Perm.mul_apply, dihedPermHom, Monoid.Coprod.lift_apply_inr,
      Monoid.Coprod.lift_apply_inl, dihedAddHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      Equiv.coe_addRight]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, dihedReflOne_apply, Equiv.neg_apply]
    omega
  rw [map_zpow, hba, ← map_zpow]
  have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
    apply Multiplicative.toAdd.injective; simp
  rw [hpow]
  simp [dihedAddHom]

private lemma infiniteDihedral_normal_form :
    ∀ g : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)),
      ∃ k : ℤ,
        g = (Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (.ofAdd 1)) ^ k ∨
        g = (Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (.ofAdd 1)) ^ k *
          Monoid.Coprod.inl (.ofAdd 1) := by
  let D := Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  let a : D := Monoid.Coprod.inl (.ofAdd 1)
  let b : D := Monoid.Coprod.inr (.ofAdd 1)
  let t : D := b * a
  have ha2 : a * a = 1 := by
    dsimp only [a]; rw [← map_mul]
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
      apply Multiplicative.toAdd.injective; decide
    rw [h11, map_one]
  have hb2 : b * b = 1 := by
    dsimp only [b]; rw [← map_mul]
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
      apply Multiplicative.toAdd.injective; decide
    rw [h11, map_one]
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hata : a * t * a⁻¹ = t⁻¹ := by
    dsimp only [t]
    rw [hainv, mul_inv_rev, hainv, hbinv]
    calc a * (b * a) * a = a * (b * (a * a)) := by simp only [mul_assoc]
      _ = a * b := by rw [ha2, mul_one]
  have hat_zpow : ∀ k : ℤ, a * t ^ k = t ^ (-k) * a := fun k ↦ by
    calc a * t ^ k = (a * t ^ k * a⁻¹) * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = (a * t * a⁻¹) ^ k * a := by rw [conj_zpow]
      _ = t ^ (-k) * a := by rw [hata, inv_zpow, zpow_neg]
  intro g
  refine Monoid.Coprod.induction_on g (fun x ↦ ?_) (fun y ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
  · obtain hx | hx := zmodTwo_eq_zero_or_one x.toAdd
    · have hx1 : x = 1 := Multiplicative.toAdd.injective hx
      exact ⟨0, .inl (by rw [hx1, map_one, zpow_zero])⟩
    · have hxa : Monoid.Coprod.inl x = a :=
        congrArg Monoid.Coprod.inl (Multiplicative.toAdd.injective hx)
      exact ⟨0, .inr (by rw [hxa, zpow_zero, one_mul])⟩
  · obtain hy | hy := zmodTwo_eq_zero_or_one y.toAdd
    · have hy1 : y = 1 := Multiplicative.toAdd.injective hy
      exact ⟨0, .inl (by rw [hy1, map_one, zpow_zero])⟩
    · have hyb : Monoid.Coprod.inr y = b :=
        congrArg Monoid.Coprod.inr (Multiplicative.toAdd.injective hy)
      refine ⟨1, .inr ?_⟩
      rw [hyb, zpow_one]
      change b = b * a * a
      rw [mul_assoc, ha2, mul_one]
  · rcases h₁ with ⟨k₁, rfl | rfl⟩ <;> rcases h₂ with ⟨k₂, rfl | rfl⟩
    · exact ⟨k₁ + k₂, .inl (zpow_add t k₁ k₂).symm⟩
    · exact ⟨k₁ + k₂, .inr (by rw [← mul_assoc, zpow_add])⟩
    · refine ⟨k₁ - k₂, .inr ?_⟩
      rw [mul_assoc, hat_zpow, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
    · refine ⟨k₁ - k₂, .inl ?_⟩
      rw [mul_assoc, ← mul_assoc a (t ^ k₂) a, hat_zpow, mul_assoc, ha2, mul_one,
        ← zpow_add, sub_eq_add_neg]

/-- The infinite dihedral group `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))`
is infinite. -/
theorem infinite_infiniteDihedral :
    Infinite (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
  let t : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
    Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (.ofAdd 1)
  refine Infinite.of_injective (fun k : ℤ ↦ t ^ k) fun k₁ k₂ heq ↦ ?_
  have h1 : dihedPermHom (t ^ k₁) 0 = dihedPermHom (t ^ k₂) 0 :=
    congrArg (fun g ↦ dihedPermHom g 0) heq
  rwa [dihedPermHom_ba_zpow k₁, dihedPermHom_ba_zpow k₂] at h1

/-- The infinite dihedral group `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))`
is virtually free (having an index-`2` infinite cyclic subgroup). -/
theorem isVirtuallyFree_infiniteDihedral :
    IsVirtuallyFree (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
  let D := Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  let a : D := Monoid.Coprod.inl (.ofAdd 1)
  let b : D := Monoid.Coprod.inr (.ofAdd 1)
  let t : D := b * a
  let φ : D →* Multiplicative (ZMod 2) := Monoid.Coprod.lift (MonoidHom.id _) (MonoidHom.id _)
  have hφa : φ a = Multiplicative.ofAdd 1 := rfl
  have hφt : φ t = 1 := by
    change φ (b * a) = 1
    rw [map_mul, hφa]
    have hφb : φ b = Multiplicative.ofAdd 1 := rfl
    rw [hφb]
    apply Multiplicative.toAdd.injective; decide
  let ι : Multiplicative ℤ →* φ.ker :=
    { toFun := fun k ↦ ⟨t ^ k.toAdd, by simp [MonoidHom.mem_ker, hφt]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp [zpow_add]) }
  have hι_bij : Function.Bijective ι := by
    refine ⟨fun x y heq ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · have hval := congrArg (fun z : φ.ker ↦ dihedPermHom z.1 0) heq
      have hx : dihedPermHom (t ^ x.toAdd) 0 = x.toAdd := dihedPermHom_ba_zpow x.toAdd
      have hy : dihedPermHom (t ^ y.toAdd) 0 = y.toAdd := dihedPermHom_ba_zpow y.toAdd
      exact Multiplicative.toAdd.injective (hx.symm.trans (hval.trans hy))
    · obtain ⟨k, hgk⟩ := infiniteDihedral_normal_form g
      change g = t ^ k ∨ g = t ^ k * a at hgk
      rcases hgk with rfl | rfl
      · exact ⟨.ofAdd k, Subtype.ext (by simp [ι])⟩
      · exfalso
        have hmem : φ (t ^ k * a) = 1 := hg
        rw [map_mul, map_zpow, hφt, one_zpow, one_mul, hφa] at hmem
        exact one_ne_zero (congrArg Multiplicative.toAdd hmem)
  exact isVirtuallyFree_of_finiteIndex_mulEquiv_multiplicative_int φ.ker
    (MulEquiv.ofBijective ι hι_bij)

/-- The infinite dihedral group `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))`
has `2`-torsion and hence is not torsion-free. -/
theorem not_isMulTorsionFree_infiniteDihedral :
    ¬ IsMulTorsionFree (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
  let a : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
    Monoid.Coprod.inl (.ofAdd 1)
  have ha_ne : a ≠ 1 := fun h1 ↦ by
    have hfst := congrArg
      (Monoid.Coprod.fst : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) →*
        Multiplicative (ZMod 2)) h1
    simp only [a, Monoid.Coprod.fst_apply_inl, map_one] at hfst
    exact one_ne_zero (congrArg Multiplicative.toAdd hfst)
  have ha2 : a ^ 2 = 1 := by
    dsimp only [a]; rw [← map_pow]
    have h11 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective; decide
    rw [h11, map_one]
  intro htf
  exact ha_ne (sq_eq_one.mp ha2)

/-- Positive torsion witness: the infinite dihedral group is nontrivial, infinite, finitely
generated, virtually free with `2`-torsion, admits a proper almost-invariant cut for a finite
symmetric generating set, and admits a `G`-tree with finite dart stabilizers and no global fixed
vertex. -/
theorem exists_barycentricDunwoodyGTree_infiniteDihedral :
    let D := Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
    Nontrivial D ∧ Infinite D ∧ Group.FG D ∧ IsVirtuallyFree D ∧ ¬ IsMulTorsionFree D ∧
      (∃ S : Set D, S.Finite ∧ S⁻¹ ⊆ S ∧ Subgroup.closure S = ⊤ ∧
        ∃ A : Set D, IsProperAlmostInvariant S A) ∧
      (∃ T : TauCeti.GTree.{0, 0, 0} D,
        (∀ e : T.E, Finite (MulAction.stabilizer D e)) ∧ ¬ T.IsEllipticSubgroup ⊤) := by
  let D := Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  let a : D := Monoid.Coprod.inl (.ofAdd 1)
  let b : D := Monoid.Coprod.inr (.ofAdd 1)
  have h_inf : Infinite D := infinite_infiniteDihedral
  have h_nt : Nontrivial D := inferInstance
  have h_fg : Group.FG D := by
    refine Group.fg_iff.mpr ⟨{a, b}, (Subgroup.eq_top_iff' _).mpr fun g ↦ ?_, by simp⟩
    have ha_mem : a ∈ Subgroup.closure ({a, b} : Set D) :=
      Subgroup.subset_closure (by simp)
    have hb_mem : b ∈ Subgroup.closure ({a, b} : Set D) :=
      Subgroup.subset_closure (by simp)
    have ht_mem : b * a ∈ Subgroup.closure ({a, b} : Set D) :=
      Subgroup.mul_mem _ hb_mem ha_mem
    obtain ⟨k, hgk⟩ := infiniteDihedral_normal_form g
    change g = (b * a) ^ k ∨ g = (b * a) ^ k * a at hgk
    rcases hgk with rfl | rfl
    · exact Subgroup.zpow_mem _ ht_mem k
    · exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ ht_mem k) ha_mem
  have h_vf : IsVirtuallyFree D := isVirtuallyFree_infiniteDihedral
  have h_ntf : ¬ IsMulTorsionFree D := not_isMulTorsionFree_infiniteDihedral
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp h_fg
  let S : Set D := S₀ ∪ S₀⁻¹
  have hS_fin : S.Finite := hS₀_fin.union hS₀_fin.inv
  have hS_symm : S⁻¹ ⊆ S := fun x hx ↦ by
    simp only [S, Set.mem_inv, Set.mem_union, inv_inv] at hx ⊢
    exact hx.symm
  have hS_gen : Subgroup.closure S = ⊤ :=
    top_le_iff.mp (hS₀_gen ▸ Subgroup.closure_mono Set.subset_union_left)
  exact ⟨h_nt, h_inf, h_fg, h_vf, h_ntf,
    ⟨S, hS_fin, hS_symm, hS_gen,
      exists_properAlmostInvariant_of_infinite_isVirtuallyFree hS_fin hS_symm hS_gen⟩,
    exists_gTree_finite_dartStabilizer_of_infinite_fg_isVirtuallyFree⟩

/-- Existential `[Nontrivial]` torsion witness for `barycentricDunwoodyGTree`. -/
theorem exists_nontrivial_torsion_gTree_finite_dartStabilizer :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
      Infinite G ∧ Group.FG G ∧ IsVirtuallyFree G ∧ ¬ IsMulTorsionFree G ∧
      (∃ T : TauCeti.GTree.{0, 0, 0} G,
        (∀ e : T.E, Finite (MulAction.stabilizer G e)) ∧ ¬ T.IsEllipticSubgroup ⊤) := by
  let D := Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  obtain ⟨h_nt, h_inf, h_fg, h_vf, h_ntf, _, hT⟩ :=
    exists_barycentricDunwoodyGTree_infiniteDihedral
  exact ⟨D, inferInstance, h_nt, h_inf, h_fg, h_vf, h_ntf, hT⟩

/-- Positive torsion-free witness: `Multiplicative ℤ` satisfies the hypotheses and conclusions of
`exists_gTree_finite_dartStabilizer_of_infinite_fg_isVirtuallyFree`. -/
theorem exists_gTree_finite_dartStabilizer_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
      Group.FG (Multiplicative ℤ) ∧ IsVirtuallyFree (Multiplicative ℤ) ∧
      (∃ T : TauCeti.GTree.{0, 0, 0} (Multiplicative ℤ),
        (∀ e : T.E, Finite (MulAction.stabilizer (Multiplicative ℤ) e)) ∧
          ¬ T.IsEllipticSubgroup ⊤) := by
  have h_fg : Group.FG (Multiplicative ℤ) := by
    refine Group.fg_iff.mpr ⟨{Multiplicative.ofAdd 1}, ?_, Set.finite_singleton _⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd := by ext; simp
    rw [hx]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) x.toAdd
  exact ⟨inferInstance, inferInstance, h_fg, isVirtuallyFree_multiplicative_int,
    exists_gTree_finite_dartStabilizer_of_infinite_fg_isVirtuallyFree⟩

private lemma isElliptic_of_isOfFinOrder {G : Type*} [Group G] (T : TauCeti.GTree G) {g : G}
    (hg : IsOfFinOrder g) : T.IsElliptic g := by
  obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  obtain ⟨x, hx⟩ := T.exists_dist_eq_translationLength g
  by_contra hnot
  have hgx_ne : g • x ≠ x := fun heq ↦
    hnot ((TauCeti.GTree.isElliptic_iff (T := T)).mpr ⟨x, heq⟩)
  have hacyc := TauCeti.SerreGraph.IsTree.isAcyclic T.toSerreGraph T.isTree
  obtain ⟨p, hp_red, -⟩ : ∃ p : T.Path x (g • x),
      TauCeti.SerreGraph.Path.IsReduced T.toSerreGraph p ∧
        p = TauCeti.SerreGraph.Path.reduce T.toSerreGraph (T.nonempty_path x (g • x)).some :=
    ⟨_, TauCeti.SerreGraph.Path.isReduced_reduce T.toSerreGraph _, rfl⟩
  have hp_len_eq : T.dist x (g • x) = p.length := hacyc.dist_eq_length hp_red
  have hcancel : ∃ e ∈ (TauCeti.SerreGraph.Path.darts T.toSerreGraph p).getLast?,
      ∃ f ∈ (TauCeti.SerreGraph.Path.darts T.toSerreGraph p).head?, g • f = T.rev e := by
    by_contra hno
    push Not at hno
    have hpow := TauCeti.GTree.dist_pow_smul_eq_mul hp_red hno n
    rw [hn_pow, one_smul, TauCeti.SerreGraph.dist_self] at hpow
    have hpos_dist : 0 < T.dist x (g • x) :=
      Nat.pos_of_ne_zero fun h0 ↦ hgx_ne ((TauCeti.SerreGraph.dist_eq_zero_iff
        (T.nonempty_path _ _)).mp h0).symm
    have hzero : n * T.dist x (g • x) = 0 := hpow.symm
    rcases mul_eq_zero.mp hzero with rfl | h0 <;> omega
  obtain ⟨e, he, f, hf, hgf⟩ := hcancel
  have hp_ne : p.length ≠ 0 := fun h0 ↦ hgx_ne (p.eq_of_length_zero h0).symm
  obtain ⟨y, p₀, e', rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp hp_ne
  have he_eq : e = e'.1 := (by simpa using he : e'.1 = e).symm
  subst he_eq
  cases p₀ with
  | nil =>
    have hf_eq : f = e'.1 := (by simpa using hf : e'.1 = f).symm
    subst hf_eq
    exact T.smul_ne_rev g e'.1 hgf
  | cons p₁ d₁ =>
    obtain ⟨c, f', q, hq_len, hp₀⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ
      (p₁.cons d₁) rfl
    have hf_eq : f = f'.1 := by
      have hdarts : (TauCeti.SerreGraph.Path.darts T.toSerreGraph
          ((p₁.cons d₁).cons e')).head? = some f'.1 := by
        have hp_eq : (p₁.cons d₁).cons e' = f'.toPath.comp (q.cons e') := by
          rw [← Quiver.Path.comp_toPath_eq_cons, hp₀, Quiver.Path.comp_assoc,
            Quiver.Path.comp_toPath_eq_cons]
        rw [hp_eq, TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_toPath,
          List.singleton_append, List.head?_cons]
      rw [hdarts] at hf
      exact (Option.mem_some_iff.mp hf).symm
    subst hf_eq
    have hgc : g • c = y := by
      have htgt := congrArg T.tgt hgf
      rw [TauCeti.GTree.tgt_smul, TauCeti.SerreGraph.tgt_rev, f'.2.2, e'.2.1] at htgt
      exact htgt
    have hdist_c : T.dist c (g • c) ≤ p₁.length := by
      rw [hgc, ← hq_len]
      exact TauCeti.SerreGraph.dist_le_length q
    have hle := T.translationLength_le g c
    rw [← hx, hp_len_eq, Quiver.Path.length_cons, Quiver.Path.length_cons] at hle
    omega

/-- Hypothesis-sharpness witness (`[Infinite G]` cannot be dropped): `Multiplicative (ZMod 2)` is
nontrivial, finitely generated, and virtually free, yet is finite, admits no proper cut, and acts
elliptically on every `G`-tree. -/
theorem sharpness_not_infinite_multiplicative_zmodTwo :
    Nontrivial (Multiplicative (ZMod 2)) ∧ ¬ Infinite (Multiplicative (ZMod 2)) ∧
      Group.FG (Multiplicative (ZMod 2)) ∧ IsVirtuallyFree (Multiplicative (ZMod 2)) ∧
      (¬ ∃ (S A : Set (Multiplicative (ZMod 2))), IsProperAlmostInvariant S A) ∧
      (∀ T : TauCeti.GTree.{0, 0, 0} (Multiplicative (ZMod 2)), T.IsEllipticSubgroup ⊤) := by
  refine ⟨inferInstance, not_infinite_iff_finite.mpr inferInstance, inferInstance,
    inferInstance, ?_, fun T ↦ ?_⟩
  · rintro ⟨S, A, hproper⟩
    have hcut : IsProperCut A := ((isProperAlmostInvariant_iff S A).mp hproper).2
    exact ((isProperCut_iff A).mp hcut).1 (Set.toFinite A)
  · have hfg_top : (⊤ : Subgroup (Multiplicative (ZMod 2))).FG :=
      Subgroup.isMulFG_iff.mpr ⟨Finset.univ, by simp⟩
    exact TauCeti.GTree.IsEllipticSubgroup.of_fg hfg_top
      fun g _ ↦ isElliptic_of_isOfFinOrder T (isOfFinOrder_of_finite g)

/-- Hypothesis-sharpness witness (`[IsVirtuallyFree G]` cannot be dropped):
`Multiplicative (ℤ × ℤ)` is nontrivial, infinite, and finitely generated, yet is not virtually
free and admits no proper `z2StdSymmGen`-almost invariant cut. -/
theorem sharpness_not_isVirtuallyFree_multiplicative_prod_int :
    Nontrivial (Multiplicative (ℤ × ℤ)) ∧ Infinite (Multiplicative (ℤ × ℤ)) ∧
      Group.FG (Multiplicative (ℤ × ℤ)) ∧ ¬ IsVirtuallyFree (Multiplicative (ℤ × ℤ)) ∧
      ¬ ∃ A : Set (Multiplicative (ℤ × ℤ)), IsProperAlmostInvariant z2StdSymmGen A :=
  ⟨inferInstance, inferInstance, fg_multiplicative_prod_int,
    not_isVirtuallyFree_multiplicative_prod_int, not_exists_isProperAlmostInvariant_z2⟩

end Witnesses

end Group
end
