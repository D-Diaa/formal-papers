module

public import PaperLib.GroupTheory.AsymptoticRigidity.ShalomNormalSubgroup

import PaperLib.GroupTheory.BassSerre.SegmentSplitting
import PaperLib.GroupTheory.GraphOfGroups.BassSerreTree
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import TauCeti.GroupTheory.Index.Comap

/-!
# Burger--Mozes Simple Tree-Product Lattices (`BurgerMozesSimple`)

Construction (under standard Lean axioms) of the Burger--Mozes infinite, finitely generated,
torsion-free simple
cocompact tree-product lattices `bmSimpleLattice f₀` together with their Bass--Serre equal-factor
amalgamated free product splitting `F *_{G₁ ≃* G₂} F ≃* Γ` with `f₀ ≤ Group.rank F` and
`4 ≤ G₁.index`, proving `Group.burgerMozes_simpleTreeLattice`.

## Main declarations

- `Group.BurgerMozes.bmSimpleLattice`: the finite-index residual intersection
  `⋂ [Γ₀(f₀) : H] < ∞` inside `burgerMozesAmbient f₀`.
- `Group.BurgerMozes.bmSimpleLatticeIsSimpleGroup`: `bmSimpleLattice f₀` is an infinite,
  finitely generated, torsion-free simple group (`IsSimpleGroup`, `Infinite`, `Group.FG`,
  `IsMulTorsionFree`).
- `Group.BurgerMozes.bmSimpleLattice_isFreeCocompactTreeProductAction`: free cocompact
  `(2 * |BMA|, 2 * |BMB f₀|)`-regular tree-product lattice action of `bmSimpleLattice f₀`.
- `Group.BurgerMozes.burgerMozes_simpleTreeLattice_proof`: complete proof (under standard Lean
  axioms) of the
  Burger--Mozes Simple Tree-Product Lattice Theorem.
-/

@[expose] public section

open SimpleGraph

namespace Group.BurgerMozes

/-! ### 1. Simple-Graph to Serre-Tree Bridge -/

section SerreBridge

private def simpleGraphIsoToSerreAut {V : Type*} (G : SimpleGraph V) :
    (G ≃g G) →* G.toSerreGraph.Aut where
  toFun φ :=
    { equivV := φ.toEquiv
      equivE :=
        { toFun := fun d ↦ ⟨(φ d.fst, φ d.snd), φ.map_rel_iff.mpr d.adj⟩
          invFun := fun d ↦ ⟨(φ.symm d.fst, φ.symm d.snd), φ.symm.map_rel_iff.mpr d.adj⟩
          left_inv := fun d ↦ SimpleGraph.Dart.ext _ _ (Prod.ext (φ.symm_apply_apply d.fst)
            (φ.symm_apply_apply d.snd))
          right_inv := fun d ↦ SimpleGraph.Dart.ext _ _ (Prod.ext (φ.apply_symm_apply d.fst)
            (φ.apply_symm_apply d.snd)) }
      map_src := fun _ ↦ rfl
      map_rev := fun _ ↦ rfl }
  map_one' := TauCeti.SerreGraph.Iso.ext (fun _ ↦ rfl) (fun _ ↦ SimpleGraph.Dart.ext _ _ rfl)
  map_mul' _ _ := TauCeti.SerreGraph.Iso.ext (fun _ ↦ rfl) (fun _ ↦ SimpleGraph.Dart.ext _ _ rfl)

private def serrePathToWalk {V : Type*} (G : SimpleGraph V) {u : G.toSerreGraph.V} :
    ∀ {v : G.toSerreGraph.V}, G.toSerreGraph.Path u v → G.Walk u v
  | _, .nil => .nil
  | _, .cons (b := b) (c := c) p e =>
    (serrePathToWalk G p).concat (show G.Adj b c from by
      let d : G.Dart := e.1
      have hs : d.fst = b := e.2.1
      have ht : d.snd = c := e.2.2
      exact hs ▸ ht ▸ d.adj)

private lemma serrePathToWalk_length {V : Type*} (G : SimpleGraph V) {u : G.toSerreGraph.V} :
    ∀ {v : G.toSerreGraph.V} (p : G.toSerreGraph.Path u v),
      (serrePathToWalk G p).length = p.length
  | _, .nil => rfl
  | _, .cons p _ =>
    (SimpleGraph.Walk.length_concat (serrePathToWalk G p) _).trans
      (congrArg (· + 1) (serrePathToWalk_length G p))

private lemma serrePathToWalk_edges_getLast?_cons {V : Type*} (G : SimpleGraph V)
    {a b c : V} (p : G.toSerreGraph.Path a b)
    (e : @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver b c) :
    (serrePathToWalk G (p.cons e)).edges.getLast? = some s(b, c) := by
  have h : (serrePathToWalk G (p.cons e)).edges =
      (serrePathToWalk G p).edges ++ [s(b, c)] :=
    (SimpleGraph.Walk.edges_concat (serrePathToWalk G p) _).trans List.concat_eq_append
  rw [h, List.getLast?_concat]

private lemma serrePathToWalk_isChain {V : Type*} (G : SimpleGraph V) {u : V} :
    ∀ {v : V} (p : G.toSerreGraph.Path u v),
      TauCeti.SerreGraph.Path.IsReduced G.toSerreGraph p →
      (serrePathToWalk G p).edges.IsChain (· ≠ ·)
  | _, .nil, _ => List.isChain_nil
  | v, .cons .nil e, _ => by
    have h : (serrePathToWalk G (Quiver.Path.nil.cons e)).edges = [s(u, v)] := by
      change (SimpleGraph.Walk.nil.concat _).edges = _
      rw [SimpleGraph.Walk.edges_concat]
      rfl
    rw [h]
    exact List.isChain_singleton _
  | _, .cons (.cons p e) f, hred => by
    obtain ⟨hred_pe, hne_rev⟩ := (TauCeti.SerreGraph.Path.isReduced_cons_cons _ p e f).mp hred
    have hih := serrePathToWalk_isChain G (p.cons e) hred_pe
    have hedges : (serrePathToWalk G ((p.cons e).cons f)).edges =
        (serrePathToWalk G (p.cons e)).edges ++ [s(_, _)] :=
      (SimpleGraph.Walk.edges_concat (serrePathToWalk G (p.cons e)) _).trans List.concat_eq_append
    rw [hedges, List.isChain_append]
    refine ⟨hih, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
    have hlast := serrePathToWalk_edges_getLast?_cons G p e
    rw [hlast] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx hy
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hsrc : e.1.fst = e.1.snd := by
        change G.toSerreGraph.src e.1 = G.toSerreGraph.tgt e.1
        rw [e.2.1, e.2.2, h1]
      exact G.ne_of_adj e.1.adj hsrc
    · apply hne_rev
      have hf1 : f.1.fst = e.1.snd := f.2.1.trans e.2.2.symm
      have hf2 : f.1.snd = e.1.fst := f.2.2.trans (h1.symm.trans e.2.1.symm)
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hf1 hf2)

private lemma serreGraph_isTree_of_simpleGraph {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) :
    G.toSerreGraph.IsTree := by
  rw [TauCeti.SerreGraph.isTree_iff, TauCeti.SerreGraph.connected_iff,
    TauCeti.SerreGraph.preconnected_iff, TauCeti.SerreGraph.isAcyclic_iff]
  have hconn : G.Connected := hG.1
  refine ⟨⟨hconn.nonempty, fun a b ↦ ?_⟩, ?_⟩
  · obtain ⟨w⟩ := hconn.preconnected a b
    induction w with
    | nil => exact ⟨.nil⟩
    | @cons x y z h w' ih =>
      obtain ⟨q⟩ := ih
      exact ⟨(TauCeti.SerreGraph.dart G.toSerreGraph ⟨(x, y), h⟩).toPath.comp q⟩
  · intro u p hp
    have hpath : (serrePathToWalk G p).IsPath :=
      (hG.isAcyclic.isPath_iff_isChain _).mpr (serrePathToWalk_isChain G p hp)
    have hnil : serrePathToWalk G p = .nil := by
      cases hw : serrePathToWalk G p with
      | nil => rfl
      | cons h w' =>
        rw [hw] at hpath
        have hnodup : (u :: w'.support).Nodup := hpath.support_nodup
        rw [List.nodup_cons] at hnodup
        exact absurd w'.end_mem_support hnodup.1
    have hlen : p.length = 0 := by rw [← serrePathToWalk_length G p, hnil]; rfl
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen

end SerreBridge

/-! ### 2. The Burger--Mozes Simple Tree-Product Lattice -/

section SimpleLattice

/-- The finite-index residual intersection `Γ(f₀) = ⋂ [Γ₀(f₀) : H] < ∞` inside
`burgerMozesAmbient f₀`. By Burger--Mozes and Shalom's normal subgroup theorem, `bmSimpleLattice f₀`
is an infinite, finitely generated, torsion-free simple cocompact tree-product lattice. -/
noncomputable def bmSimpleLattice (f₀ : ℕ) : Subgroup (burgerMozesAmbient f₀) :=
  ⨅ (H : Subgroup (burgerMozesAmbient f₀)) (_ : H.FiniteIndex), H

@[simp] lemma mem_bmSimpleLattice_iff (f₀ : ℕ) (g : burgerMozesAmbient f₀) :
    g ∈ bmSimpleLattice f₀ ↔
      ∀ (H : Subgroup (burgerMozesAmbient f₀)), H.FiniteIndex → g ∈ H := by
  simp [bmSimpleLattice]

lemma bmSimpleLattice_le_of_finiteIndex (f₀ : ℕ)
    (H : Subgroup (burgerMozesAmbient f₀)) [hH : H.FiniteIndex] :
    bmSimpleLattice f₀ ≤ H :=
  fun _ hg ↦ (mem_bmSimpleLattice_iff f₀ _).mp hg H hH

lemma bmSimpleLattice_normal_bmw (f₀ : ℕ) :
    ((bmSimpleLattice f₀).map (burgerMozesAmbient f₀).subtype).Normal := by
  let D := burgerMozesComplex f₀
  let Γ₀ := burgerMozesAmbient f₀
  have hΓ₀_norm : Γ₀.Normal := MonoidHom.normal_ker (BMWGroup.parityHom D)
  refine ⟨fun n hn t ↦ ?_⟩
  rcases hn with ⟨x, hx, rfl⟩
  let ct : Γ₀ ≃* Γ₀ :=
    { toFun := fun g ↦ ⟨t * g.1 * t⁻¹, hΓ₀_norm.conj_mem g.1 g.2 t⟩
      invFun := fun g ↦ ⟨t⁻¹ * g.1 * t, by
        simpa using hΓ₀_norm.conj_mem g.1 g.2 t⁻¹⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by
        change t * (g₁.1 * g₂.1) * t⁻¹ = (t * g₁.1 * t⁻¹) * (t * g₂.1 * t⁻¹); group) }
  refine ⟨ct x, (mem_bmSimpleLattice_iff f₀ (ct x)).mpr fun H hH ↦ ?_, rfl⟩
  have hfi : (H.comap ct.toMonoidHom).FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective H ct.surjective]
    exact hH.index_ne_zero⟩
  exact (mem_bmSimpleLattice_iff f₀ x).mp hx (H.comap ct.toMonoidHom) hfi

instance bmSimpleLatticeNormal (f₀ : ℕ) : (bmSimpleLattice f₀).Normal := by
  have hnorm := bmSimpleLattice_normal_bmw f₀
  refine ⟨fun x hx g ↦ ?_⟩
  have hmem : g.1 * x.1 * g.1⁻¹ ∈ (bmSimpleLattice f₀).map (burgerMozesAmbient f₀).subtype :=
    hnorm.conj_mem x.1 ⟨x, hx, rfl⟩ g.1
  rcases hmem with ⟨y, hy, hyeq⟩
  have : y = g * x * g⁻¹ := Subtype.ext hyeq
  rwa [← this]

lemma bmWitness₁_mem_bmSimpleLattice (f₀ : ℕ) : bmWitness₁ f₀ ∈ bmSimpleLattice f₀ := by
  rw [mem_bmSimpleLattice_iff]
  intro H hH
  let N := H.normalCore
  have _ : N.FiniteIndex := @Subgroup.finiteIndex_normalCore _ _ H hH
  have _ : Finite (burgerMozesAmbient f₀ ⧸ N) :=
    @Subgroup.finite_quotient_of_finiteIndex _ _ N inferInstance
  have h1 : QuotientGroup.mk' N (bmWitness₁ f₀) = 1 :=
    bmWitness₁_mem_ker_of_finite (QuotientGroup.mk' N)
  exact H.normalCore_le ((QuotientGroup.eq_one_iff _).mp h1)

lemma bmSimpleLattice_ne_bot (f₀ : ℕ) : bmSimpleLattice f₀ ≠ ⊥ := fun hbot ↦
  bmWitness₁_ne_one f₀ (by simpa [hbot] using bmWitness₁_mem_bmSimpleLattice f₀)

instance bmSimpleLatticeFiniteIndex (f₀ : ℕ) : (bmSimpleLattice f₀).FiniteIndex := by
  let Γ₀ := burgerMozesAmbient f₀
  let T : Subgroup Γ₀ := ⊤
  let N : Subgroup T := (bmSimpleLattice f₀).comap T.subtype
  have _ : N.Normal := (bmSimpleLatticeNormal f₀).comap T.subtype
  have hN_ne : N ≠ ⊥ := fun hbot ↦ by
    have hmem : (⟨bmWitness₁ f₀, trivial⟩ : T) ∈ N := bmWitness₁_mem_bmSimpleLattice f₀
    rw [hbot, Subgroup.mem_bot] at hmem
    exact bmWitness₁_ne_one f₀ (congrArg Subtype.val hmem)
  have hN_fi : N.FiniteIndex := normalSubgroupTheorem T N hN_ne
  have hmap : N.map T.subtype = bmSimpleLattice f₀ := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩
  refine ⟨?_⟩
  rw [← hmap, Subgroup.index_map_subtype]
  exact mul_ne_zero hN_fi.index_ne_zero (by simp [T])

instance bmSimpleLatticeIsSimpleGroup (f₀ : ℕ) : IsSimpleGroup (bmSimpleLattice f₀) := by
  have _ : Nontrivial (bmSimpleLattice f₀) :=
    ⟨⟨⟨bmWitness₁ f₀, bmWitness₁_mem_bmSimpleLattice f₀⟩, 1,
      fun h ↦ bmWitness₁_ne_one f₀ (congrArg Subtype.val h)⟩⟩
  refine ⟨fun N hN ↦ ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    have hN_fi : N.FiniteIndex := normalSubgroupTheorem (bmSimpleLattice f₀) N hbot
    let H : Subgroup (burgerMozesAmbient f₀) := N.map (bmSimpleLattice f₀).subtype
    have hH_fi : H.FiniteIndex := ⟨by
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hN_fi.index_ne_zero (bmSimpleLatticeFiniteIndex f₀).index_ne_zero⟩
    rw [Subgroup.eq_top_iff']
    intro x
    have hxH : x.1 ∈ H := bmSimpleLattice_le_of_finiteIndex f₀ H x.2
    rcases hxH with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy

instance bmSimpleLatticeFG (f₀ : ℕ) : Group.FG (bmSimpleLattice f₀) := by
  have _ : Group.FG (burgerMozesAmbient f₀) := burgerMozesAmbient_fg f₀
  exact Subgroup.fg_of_index_ne_zero (bmSimpleLattice f₀)

theorem bmSimpleLattice_isFreeCocompactTreeProductAction (f₀ : ℕ) :
    IsFreeCocompactTreeProductAction (freeCayleyTree BMA) (freeCayleyTree (BMB f₀))
      (2 * Fintype.card BMA) (2 * Fintype.card (BMB f₀))
      (((BMWGroup.pr₁ (burgerMozesComplex f₀)).comp
        (burgerMozesAmbient f₀).subtype).comp (bmSimpleLattice f₀).subtype)
      (((BMWGroup.pr₂ (burgerMozesComplex f₀)).comp
        (burgerMozesAmbient f₀).subtype).comp (bmSimpleLattice f₀).subtype) := by
  let D := burgerMozesComplex f₀
  let Γ₀ := burgerMozesAmbient f₀
  let Γ := bmSimpleLattice f₀
  let α₁₀ := (BMWGroup.pr₁ D).comp Γ₀.subtype
  let α₂₀ := (BMWGroup.pr₂ D).comp Γ₀.subtype
  have h0 := burgerMozesAmbient_isFreeCocompactTreeProductAction f₀
  refine ⟨h0.isTree_left, h0.isTree_right, h0.three_le_deg₁, h0.three_le_deg₂,
    fun v ↦ ⟨h0.finite_neighborSet₁ v, h0.ncard_neighborSet₁ v⟩,
    fun v ↦ ⟨h0.finite_neighborSet₂ v, h0.ncard_neighborSet₂ v⟩,
    fun γ u v huv h ↦ h0.isInversionFreeAction_left γ.1 u v huv h,
    fun γ u v huv h ↦ h0.isInversionFreeAction_right γ.1 u v huv h,
    fun γ v₁ v₂ h1 h2 ↦ Subtype.ext (h0.eq_one_of_fix h1 h2), ?_⟩
  obtain ⟨S₀, hS₀_fin, hS₀_trans⟩ := h0.exists_finite_orbit_transversal
  have _ : Finite (Γ₀ ⧸ Γ) := @Subgroup.finite_quotient_of_finiteIndex _ _ Γ inferInstance
  let R : Set Γ₀ := Set.range (Quotient.out : Γ₀ ⧸ Γ → Γ₀)
  have hR_fin : R.Finite := Set.finite_range _
  let S : Set (FreeGroup BMA × FreeGroup (BMB f₀)) :=
    (fun p : Γ₀ × (FreeGroup BMA × FreeGroup (BMB f₀)) ↦ (α₁₀ p.1 p.2.1, α₂₀ p.1 p.2.2)) ''
      (R ×ˢ S₀)
  refine ⟨S, (hR_fin.prod hS₀_fin).image _, fun p ↦ ?_⟩
  obtain ⟨q, hqS₀, g, rfl⟩ := hS₀_trans p
  let r : Γ₀ := Quotient.out (QuotientGroup.mk g : Γ₀ ⧸ Γ)
  have hrR : r ∈ R := ⟨QuotientGroup.mk g, rfl⟩
  have hmk : (QuotientGroup.mk r : Γ₀ ⧸ Γ) = QuotientGroup.mk g := Quotient.out_eq _
  have hmemΓ : r⁻¹ * g ∈ Γ := QuotientGroup.eq.mp hmk
  have hconj : g * r⁻¹ ∈ Γ := by
    have h1 : r * (r⁻¹ * g) * r⁻¹ ∈ Γ := (bmSimpleLatticeNormal f₀).conj_mem _ hmemΓ r
    rwa [mul_inv_cancel_left] at h1
  refine ⟨(α₁₀ r q.1, α₂₀ r q.2), ⟨(r, q), ⟨hrR, hqS₀⟩, rfl⟩, ⟨g * r⁻¹, hconj⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · change (α₁₀ (g * r⁻¹) * α₁₀ r) q.1 = α₁₀ g q.1
    rw [← map_mul, inv_mul_cancel_right]
  · change (α₂₀ (g * r⁻¹) * α₂₀ r) q.2 = α₂₀ g q.2
    rw [← map_mul, inv_mul_cancel_right]

instance bmSimpleLatticeIsMulTorsionFree (f₀ : ℕ) : IsMulTorsionFree (bmSimpleLattice f₀) := by
  let D := burgerMozesComplex f₀
  let Γ₀ := burgerMozesAmbient f₀
  let Γ := bmSimpleLattice f₀
  let α₁ := ((BMWGroup.pr₁ D).comp Γ₀.subtype).comp Γ.subtype
  let α₂ := ((BMWGroup.pr₂ D).comp Γ₀.subtype).comp Γ.subtype
  have hact := bmSimpleLattice_isFreeCocompactTreeProductAction f₀
  refine IsMulTorsionFree.of_not_isOfFinOrder fun γ hγ hfin ↦ hγ ?_
  have _ : Finite (Subgroup.zpowers γ) := finite_zpowers.mpr hfin
  let ρ₁ : Subgroup.zpowers γ →* (freeCayleyTree BMA).toSerreGraph.Aut :=
    ((simpleGraphIsoToSerreAut (freeCayleyTree BMA)).comp α₁).comp (Subgroup.zpowers γ).subtype
  let ρ₂ : Subgroup.zpowers γ →* (freeCayleyTree (BMB f₀)).toSerreGraph.Aut :=
    ((simpleGraphIsoToSerreAut (freeCayleyTree (BMB f₀))).comp α₂).comp (Subgroup.zpowers γ).subtype
  have hT₁ := serreGraph_isTree_of_simpleGraph hact.isTree_left
  have hT₂ := serreGraph_isTree_of_simpleGraph hact.isTree_right
  obtain ⟨v₁, hv₁⟩ := hT₁.exists_fixed_vertex_of_finite ρ₁ fun h e heq ↦
    hact.isInversionFreeAction_left h.1 e.fst e.snd e.adj
      ⟨congrArg (fun d : (freeCayleyTree BMA).Dart ↦ d.fst) heq,
        congrArg (fun d : (freeCayleyTree BMA).Dart ↦ d.snd) heq⟩
  obtain ⟨v₂, hv₂⟩ := hT₂.exists_fixed_vertex_of_finite ρ₂ fun h e heq ↦
    hact.isInversionFreeAction_right h.1 e.fst e.snd e.adj
      ⟨congrArg (fun d : (freeCayleyTree (BMB f₀)).Dart ↦ d.fst) heq,
        congrArg (fun d : (freeCayleyTree (BMB f₀)).Dart ↦ d.snd) heq⟩
  exact hact.eq_one_of_fix (hv₁ ⟨γ, Subgroup.mem_zpowers γ⟩) (hv₂ ⟨γ, Subgroup.mem_zpowers γ⟩)

instance bmSimpleLatticeInfinite (f₀ : ℕ) : Infinite (bmSimpleLattice f₀) := by
  let w : bmSimpleLattice f₀ := ⟨bmWitness₁ f₀, bmWitness₁_mem_bmSimpleLattice f₀⟩
  have hw : w ≠ 1 := fun h ↦ bmWitness₁_ne_one f₀ (congrArg Subtype.val h)
  exact Infinite.of_injective (fun n : ℕ ↦ w ^ n) fun _ _ h ↦
    (IsMulTorsionFree.pow_right_inj hw).mp h

end SimpleLattice

/-! ### 3. Bass--Serre Segment Splitting, Free Vertex Stabilizer, and Main Theorem -/

section BassSerreAmalgam

private lemma bmSimpleLattice_exists_map_even_edge (f₀ : ℕ)
    {p₁ q₁ p₂ q₂ : FreeGroup BMA}
    (hp₁ : freeGroupParity BMA p₁ = 1) (hp₂ : freeGroupParity BMA p₂ = 1)
    (h₁ : (freeCayleyTree BMA).Adj p₁ q₁) (h₂ : (freeCayleyTree BMA).Adj p₂ q₂) :
    ∃ γ : bmSimpleLattice f₀,
      BMWGroup.pr₁ (burgerMozesComplex f₀) γ.1.1 p₁ = p₂ ∧
        BMWGroup.pr₁ (burgerMozesComplex f₀) γ.1.1 q₁ = q₂ := by
  obtain ⟨k, hk1, hk2⟩ := AltTreeGroup.exists_map_even_edge card_BMA_ge hp₁ hp₂ h₁ h₂
  let U : Set (AltTreeGroup BMA) :=
    {g : AltTreeGroup BMA | g p₁ = p₂} ∩ {g : AltTreeGroup BMA | g q₁ = q₂}
  have hU_open : IsOpen U :=
    (AltTreeGroup.isOpen_eval_eq p₁ p₂).inter (AltTreeGroup.isOpen_eval_eq q₁ q₂)
  have hdense := bmProj₁_dense_of_finiteIndex f₀ (bmSimpleLattice f₀)
  have hk_cl : k ∈ closure ((bmSimpleLattice f₀).map (bmProj₁ f₀) : Set (AltTreeGroup BMA)) := by
    change k ∈ ((bmSimpleLattice f₀).map (bmProj₁ f₀)).topologicalClosure
    rw [hdense]; trivial
  obtain ⟨g, ⟨hg1, hg2⟩, ⟨x, hx, rfl⟩⟩ := mem_closure_iff.mp hk_cl U hU_open ⟨hk1, hk2⟩
  exact ⟨⟨x, hx⟩, hg1, hg2⟩

private lemma parity_eq_one_or_adj_eq_one {u v : FreeGroup BMA}
    (h : (freeCayleyTree BMA).Adj u v) :
    freeGroupParity BMA u = 1 ∨ freeGroupParity BMA v = 1 := by
  obtain ⟨l, rfl⟩ := (freeCayleyTree_adj_iff u v).mp h
  rcases eq_or_ne (freeGroupParity BMA u) 1 with hu | hu
  · exact Or.inl hu
  · right
    rw [map_mul, freeGroupParity_signedGen]
    have hcases : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have h2 : Multiplicative.toAdd (freeGroupParity BMA u) = (1 : ZMod 2) :=
      hcases _ fun h0 ↦ hu (Multiplicative.toAdd.injective h0)
    exact Multiplicative.toAdd.injective (by rw [toAdd_mul, h2, toAdd_ofAdd, toAdd_one]; decide)

private lemma parity_ne_of_adj {u v : FreeGroup BMA} (h : (freeCayleyTree BMA).Adj u v) :
    freeGroupParity BMA u ≠ freeGroupParity BMA v := by
  obtain ⟨l, rfl⟩ := (freeCayleyTree_adj_iff u v).mp h
  intro heq
  rw [map_mul, freeGroupParity_signedGen] at heq
  have h1 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
    mul_left_cancel ((mul_one _).trans heq)
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

private noncomputable def bmGTree (f₀ : ℕ) : TauCeti.GTree (bmSimpleLattice f₀) where
  toSerreGraph := (freeCayleyTree BMA).toSerreGraph
  isTree := serreGraph_isTree_of_simpleGraph (SimpleGraph.isTree_mulCayley_freeGroup BMA)
  action := (simpleGraphIsoToSerreAut (freeCayleyTree BMA)).comp
    (((BMWGroup.pr₁ (burgerMozesComplex f₀)).comp
      (burgerMozesAmbient f₀).subtype).comp (bmSimpleLattice f₀).subtype)
  action_smul_ne_rev γ e heq :=
    (bmSimpleLattice_isFreeCocompactTreeProductAction f₀).isInversionFreeAction_left
      γ e.fst e.snd e.adj
      ⟨congrArg (fun d : (freeCayleyTree BMA).Dart ↦ d.fst) heq,
        congrArg (fun d : (freeCayleyTree BMA).Dart ↦ d.snd) heq⟩

private def bmBaseLetter : BMA := Sum.inl none

private lemma bmBaseAdj : (freeCayleyTree BMA).Adj 1 (FreeGroup.of bmBaseLetter) :=
  (freeCayleyTree_adj_iff 1 (FreeGroup.of bmBaseLetter)).mpr
    ⟨(bmBaseLetter, true), by simp⟩

private def bmBaseDart (f₀ : ℕ) : (bmGTree f₀).E :=
  ⟨(1, FreeGroup.of bmBaseLetter), bmBaseAdj⟩

private lemma bmGTree_isSegmentAction (f₀ : ℕ) : (bmGTree f₀).IsSegmentAction := by
  refine ⟨⟨bmBaseDart f₀⟩, ⟨fun x y ↦ ?_⟩, fun γ e h ↦ ?_⟩
  · obtain ⟨d₁, rfl⟩ := (bmGTree f₀).toGeomEdge_surjective x
    obtain ⟨d₂, rfl⟩ := (bmGTree f₀).toGeomEdge_surjective y
    have hex_even : ∀ d : (bmGTree f₀).E,
        ∃ d' : (bmGTree f₀).E,
          (bmGTree f₀).toGeomEdge d' = (bmGTree f₀).toGeomEdge d ∧
            freeGroupParity BMA d'.fst = 1 := fun d ↦ by
      rcases parity_eq_one_or_adj_eq_one d.adj with h1 | h2
      · exact ⟨d, rfl, h1⟩
      · exact ⟨d.symm, (bmGTree f₀).toGeomEdge_rev d, h2⟩
    obtain ⟨d₁', hd₁', hp₁⟩ := hex_even d₁
    obtain ⟨d₂', hd₂', hp₂⟩ := hex_even d₂
    obtain ⟨γ, hfst, hsnd⟩ :=
      bmSimpleLattice_exists_map_even_edge f₀ hp₁ hp₂ d₁'.adj d₂'.adj
    refine ⟨γ, ?_⟩
    rw [← hd₁', ← hd₂', ← TauCeti.GTree.toGeomEdge_smul]
    congr 1
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
  · have hp := BMWGroup.evenSubgroup_preserves_parity₁ γ.1.2 e.fst
    have hh : BMWGroup.pr₁ (burgerMozesComplex f₀) γ.1.1 e.fst = e.snd := h
    exact parity_ne_of_adj e.adj (hh ▸ hp).symm

private lemma bmStabilizer_index_eq (f₀ : ℕ) :
    let T := bmGTree f₀
    let e₀ : T.E := bmBaseDart f₀
    let H₀ : Subgroup (bmSimpleLattice f₀) := MulAction.stabilizer (bmSimpleLattice f₀) (T.src e₀)
    let H₁ : Subgroup (bmSimpleLattice f₀) := MulAction.stabilizer (bmSimpleLattice f₀) (T.tgt e₀)
    let E₀ : Subgroup (bmSimpleLattice f₀) := MulAction.stabilizer (bmSimpleLattice f₀) e₀
    (E₀.comap H₀.subtype).index = 2 * Fintype.card BMA ∧
      (E₀.comap H₁.subtype).index = 2 * Fintype.card BMA := by
  have hact := bmSimpleLattice_isFreeCocompactTreeProductAction f₀
  let D := burgerMozesComplex f₀
  let Γ₀ := burgerMozesAmbient f₀
  let Γ := bmSimpleLattice f₀
  let α₁ : Γ →* (freeCayleyTree BMA ≃g freeCayleyTree BMA) :=
    ((BMWGroup.pr₁ D).comp Γ₀.subtype).comp Γ.subtype
  let T := bmGTree f₀
  let e₀ : T.E := bmBaseDart f₀
  let u₁ : FreeGroup BMA := FreeGroup.of bmBaseLetter
  let H₀ : Subgroup Γ := MulAction.stabilizer Γ (T.src e₀)
  let H₁ : Subgroup Γ := MulAction.stabilizer Γ (T.tgt e₀)
  let E₀ : Subgroup Γ := MulAction.stabilizer Γ e₀
  constructor
  · let act₁ : MulAction H₀ ((freeCayleyTree BMA).neighborSet 1) :=
      { smul := fun h v ↦ ⟨α₁ h.1 v.1, by
          have h1 : α₁ h.1 1 = 1 := h.2
          have hmap := (α₁ h.1).map_rel_iff.mpr v.2
          rwa [h1] at hmap⟩
        one_smul := fun v ↦ Subtype.ext (by
          change α₁ 1 v.1 = v.1; rw [map_one]; rfl)
        mul_smul := fun h₁ h₂ v ↦ Subtype.ext (by
          change α₁ (h₁.1 * h₂.1) v.1 = α₁ h₁.1 (α₁ h₂.1 v.1); rw [map_mul]; rfl) }
    let v₀ : (freeCayleyTree BMA).neighborSet 1 := ⟨u₁, bmBaseAdj⟩
    have hG₁_eq : E₀.comap H₀.subtype = @MulAction.stabilizer H₀ _ _ act₁ v₀ := by
      ext h; constructor
      · intro hh; exact Subtype.ext (congrArg (fun d : (freeCayleyTree BMA).Dart ↦ d.snd) hh)
      · intro hh; exact SimpleGraph.Dart.ext _ _ (Prod.ext h.2 (congrArg Subtype.val hh))
    have htrans₁ : ∀ v : (freeCayleyTree BMA).neighborSet 1,
        ∃ h : H₀, act₁.smul h v₀ = v := fun v ↦ by
      obtain ⟨γ, h1, h2⟩ := bmSimpleLattice_exists_map_even_edge f₀
        (map_one (freeGroupParity BMA)) (map_one (freeGroupParity BMA)) bmBaseAdj v.2
      exact ⟨⟨γ, h1⟩, Subtype.ext h2⟩
    let eOrb₁ : H₀ ⧸ E₀.comap H₀.subtype ≃ (freeCayleyTree BMA).neighborSet 1 :=
      (Equiv.cast (congrArg (fun S : Subgroup H₀ ↦ H₀ ⧸ S) hG₁_eq)).trans
        ((@MulAction.orbitEquivQuotientStabilizer H₀ _ _ act₁ v₀).symm.trans
          ⟨Subtype.val, fun v ↦ ⟨v, htrans₁ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    rw [Subgroup.index, Nat.card_congr eOrb₁, Nat.card_coe_set_eq]
    exact hact.ncard_neighborSet₁ 1
  · let act₂ : MulAction H₁ ((freeCayleyTree BMA).neighborSet u₁) :=
      { smul := fun h v ↦ ⟨α₁ h.1 v.1, by
          have h1 : α₁ h.1 u₁ = u₁ := h.2
          have hmap := (α₁ h.1).map_rel_iff.mpr v.2
          rwa [h1] at hmap⟩
        one_smul := fun v ↦ Subtype.ext (by
          change α₁ 1 v.1 = v.1; rw [map_one]; rfl)
        mul_smul := fun h₁ h₂ v ↦ Subtype.ext (by
          change α₁ (h₁.1 * h₂.1) v.1 = α₁ h₁.1 (α₁ h₂.1 v.1); rw [map_mul]; rfl) }
    let w₀ : (freeCayleyTree BMA).neighborSet u₁ := ⟨1, bmBaseAdj.symm⟩
    have hE₁_eq : E₀.comap H₁.subtype = @MulAction.stabilizer H₁ _ _ act₂ w₀ := by
      ext h; constructor
      · intro hh; exact Subtype.ext (congrArg (fun d : (freeCayleyTree BMA).Dart ↦ d.fst) hh)
      · intro hh; exact SimpleGraph.Dart.ext _ _ (Prod.ext (congrArg Subtype.val hh) h.2)
    have htrans₂ : ∀ v : (freeCayleyTree BMA).neighborSet u₁,
        ∃ h : H₁, act₂.smul h w₀ = v := fun v ↦ by
      have hv_par : freeGroupParity BMA v.1 = 1 := by
        rcases parity_eq_one_or_adj_eq_one v.2 with hu₁ | hv
        · exfalso
          rw [freeGroupParity_of bmBaseLetter] at hu₁
          exact absurd (congrArg Multiplicative.toAdd hu₁) (by decide)
        · exact hv
      obtain ⟨γ, h1, h2⟩ := bmSimpleLattice_exists_map_even_edge f₀
        (map_one (freeGroupParity BMA)) hv_par bmBaseAdj v.2.symm
      exact ⟨⟨γ, h2⟩, Subtype.ext h1⟩
    let eOrb₂ : H₁ ⧸ E₀.comap H₁.subtype ≃ (freeCayleyTree BMA).neighborSet u₁ :=
      (Equiv.cast (congrArg (fun S : Subgroup H₁ ↦ H₁ ⧸ S) hE₁_eq)).trans
        ((@MulAction.orbitEquivQuotientStabilizer H₁ _ _ act₂ w₀).symm.trans
          ⟨Subtype.val, fun v ↦ ⟨v, htrans₂ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    rw [Subgroup.index, Nat.card_congr eOrb₂, Nat.card_coe_set_eq]
    exact hact.ncard_neighborSet₁ u₁

private lemma bmStabilizer_free_fg_rank (f₀ : ℕ) :
    let T := bmGTree f₀
    let H₀ : Subgroup (bmSimpleLattice f₀) :=
      MulAction.stabilizer (bmSimpleLattice f₀) (T.src (bmBaseDart f₀))
    ∃ (_ : IsFreeGroup H₀) (_ : Group.FG H₀), f₀ ≤ Group.rank H₀ := by
  let D := burgerMozesComplex f₀
  let Γ₀ := burgerMozesAmbient f₀
  let Γ := bmSimpleLattice f₀
  let T := bmGTree f₀
  let H₀ : Subgroup Γ := MulAction.stabilizer Γ (T.src (bmBaseDart f₀))
  let Γ_bmw : Subgroup (BMWGroup D) := Γ.map Γ₀.subtype
  have hΓ_bmw_fi : Γ_bmw.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero (bmSimpleLatticeFiniteIndex f₀).index_ne_zero
      (BMWGroup.evenSubgroup_finiteIndex D).index_ne_zero⟩
  let K₀ : Subgroup (FreeGroup (BMB f₀)) := Γ_bmw.comap (BMWGroup.inr D)
  have hK₀_fi : K₀.FiniteIndex := ⟨by
    have hpos : 0 < K₀.index := by
      by_contra h0
      have hzero : K₀.index = 0 := by omega
      have _ : Finite (BMWGroup D ⧸ Γ_bmw) :=
        @Subgroup.finite_quotient_of_finiteIndex _ _ Γ_bmw hΓ_bmw_fi
      let emb : FreeGroup (BMB f₀) ⧸ K₀ → BMWGroup D ⧸ Γ_bmw :=
        Quotient.lift (fun v ↦ (QuotientGroup.mk (BMWGroup.inr D v) : BMWGroup D ⧸ Γ_bmw))
          fun a b hab ↦ by
            rw [QuotientGroup.eq]
            simpa [K₀, map_mul, map_inv] using QuotientGroup.leftRel_apply.mp hab
      have hemb_inj : Function.Injective emb := by
        intro q₁ q₂ hq
        induction q₁ using QuotientGroup.induction_on with | H a =>
        induction q₂ using QuotientGroup.induction_on with | H b =>
        rw [QuotientGroup.eq]
        simpa [K₀, map_mul, map_inv] using (QuotientGroup.eq.mp hq : (BMWGroup.inr D a)⁻¹ * _ ∈ _)
      have _ : Finite (FreeGroup (BMB f₀) ⧸ K₀) := Finite.of_injective emb hemb_inj
      exact (@Subgroup.finiteIndex_of_finite_quotient _ _ K₀ inferInstance).index_ne_zero hzero
    exact hpos.ne'⟩
  have hH₀_inr : ∀ x : H₀, x.1.1.1 = BMWGroup.inr D (x.1.1.1.1 (1, 1)).2 := fun x ↦ by
    have hdecomp := BMWGroup.eq_inl_mul_inr x.1.1.1
    rw [show (x.1.1.1.1 (1, 1)).1 = 1 from x.2, map_one, one_mul] at hdecomp
    exact hdecomp
  have hK₀_mem : ∀ v : K₀, ∃ γ : Γ, γ.1.1 = BMWGroup.inr D v.1 := fun v ↦
    let ⟨x, hx, hxeq⟩ := v.2; ⟨⟨x, hx⟩, hxeq⟩
  let eH₀ : H₀ ≃* K₀ :=
    { toFun := fun x ↦ ⟨(x.1.1.1.1 (1, 1)).2, by
        change BMWGroup.inr D (x.1.1.1.1 (1, 1)).2 ∈ Γ_bmw
        rw [← hH₀_inr x]; exact ⟨x.1.1, x.1.2, rfl⟩⟩
      invFun := fun v ↦ ⟨(hK₀_mem v).choose, by
        change BMWGroup.pr₁ D ((hK₀_mem v).choose).1.1 1 = 1
        rw [(hK₀_mem v).choose_spec, BMWGroup.pr₁_inr_one]⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext (by
        rw [(hK₀_mem _).choose_spec, ← hH₀_inr x])))
      right_inv := fun v ↦ Subtype.ext (BMWGroup.inr_injective (D := D) (by
        have h1 := (hK₀_mem v).choose_spec
        have h2 := hH₀_inr ⟨(hK₀_mem v).choose, by
          change BMWGroup.pr₁ D ((hK₀_mem v).choose).1.1 1 = 1
          rw [h1, BMWGroup.pr₁_inr_one]⟩
        exact h2.symm.trans h1))
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (BMWGroup.inr_injective (D := D) (by
        change BMWGroup.inr D ((x₁ * x₂).1.1.1.1 (1, 1)).2 =
          BMWGroup.inr D ((x₁.1.1.1.1 (1, 1)).2 * (x₂.1.1.1.1 (1, 1)).2)
        rw [map_mul, ← hH₀_inr x₁, ← hH₀_inr x₂, ← hH₀_inr (x₁ * x₂)]; rfl)) }
  have hfree : IsFreeGroup H₀ := IsFreeGroup.ofMulEquiv eH₀.symm
  have _ : Group.FG K₀ := Subgroup.fg_of_index_ne_zero K₀
  have hfg : Group.FG H₀ := Group.fg_of_surjective (f := eH₀.symm.toMonoidHom) eH₀.symm.surjective
  have hrank_free : 1 ≤ Group.rank (FreeGroup (BMB f₀)) := by
    rw [FreeGroup.rank_eq_card, Nat.card_eq_fintype_card, card_BMB]; omega
  refine ⟨hfree, hfg, ?_⟩
  rw [Group.rank_congr eH₀, IsFreeGroup.rank_subgroup_eq_of_pos K₀ hrank_free,
    FreeGroup.reducedRank_eq_card_sub_one, Nat.card_eq_fintype_card, card_BMB]
  have hmul := Nat.mul_le_mul_right (f₀ + 135 - 1) (Nat.pos_of_ne_zero hK₀_fi.index_ne_zero)
  omega

/-- Complete proof under standard Lean axioms of the
**Burger--Mozes Simple Tree-Product Lattice Theorem**:
for every `f₀ : ℕ`, `bmSimpleLattice f₀` is an infinite, finitely generated, torsion-free simple
cocompact tree-product lattice splitting as an equal-factor amalgamated free product
`F *_{G₁ ≃* G₂} F` of finitely generated free groups with `f₀ ≤ Group.rank F` and
`4 ≤ G₁.index`. -/
theorem burgerMozes_simpleTreeLattice_proof {f₀ : ℕ} (_hf₀ : 3 ≤ f₀) :
    ∃ (F Γ V₁ V₂ : Type) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
      (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)),
      f₀ ≤ Group.rank F ∧ 4 ≤ G₁.index ∧
        Nonempty (Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ) ∧
        IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ := by
  let D := burgerMozesComplex f₀
  let Γ₀ := burgerMozesAmbient f₀
  let Γ := bmSimpleLattice f₀
  let α₁ : Γ →* (freeCayleyTree BMA ≃g freeCayleyTree BMA) :=
    ((BMWGroup.pr₁ D).comp Γ₀.subtype).comp Γ.subtype
  let α₂ : Γ →* (freeCayleyTree (BMB f₀) ≃g freeCayleyTree (BMB f₀)) :=
    ((BMWGroup.pr₂ D).comp Γ₀.subtype).comp Γ.subtype
  have hact := bmSimpleLattice_isFreeCocompactTreeProductAction f₀
  let T := bmGTree f₀
  have _ : T.IsSegmentAction := bmGTree_isSegmentAction f₀
  let e₀ : T.E := bmBaseDart f₀
  let u₁ : FreeGroup BMA := FreeGroup.of bmBaseLetter
  let H₀ : Subgroup Γ := MulAction.stabilizer Γ (T.src e₀)
  let H₁ : Subgroup Γ := MulAction.stabilizer Γ (T.tgt e₀)
  let E₀ : Subgroup Γ := MulAction.stabilizer Γ e₀
  -- Step 1: Conjugation by `t = inl u₁` yields `ψ_H : H₀ ≃* H₁`.
  let t : BMWGroup D := BMWGroup.inl D u₁
  have hnorm_bmw := bmSimpleLattice_normal_bmw f₀
  have hconj_mem : ∀ (g : BMWGroup D) (γ : Γ),
      ∃ γ' : Γ, γ'.1.1 = g * γ.1.1 * g⁻¹ := fun g γ ↦ by
    rcases hnorm_bmw.conj_mem γ.1.1 ⟨γ.1, γ.2, rfl⟩ g with ⟨y, hy, hyeq⟩
    exact ⟨⟨y, hy⟩, hyeq⟩
  let conjT : Γ ≃* Γ :=
    { toFun := fun γ ↦ (hconj_mem t γ).choose
      invFun := fun γ ↦ (hconj_mem t⁻¹ γ).choose
      left_inv := fun γ ↦ Subtype.ext (Subtype.ext (by
        rw [(hconj_mem t⁻¹ _).choose_spec, (hconj_mem t γ).choose_spec]; group))
      right_inv := fun γ ↦ Subtype.ext (Subtype.ext (by
        rw [(hconj_mem t _).choose_spec, (hconj_mem t⁻¹ γ).choose_spec]; group))
      map_mul' := fun γ₁ γ₂ ↦ Subtype.ext (Subtype.ext (by
        change ((hconj_mem t (γ₁ * γ₂)).choose).1.1 =
          ((hconj_mem t γ₁).choose).1.1 * ((hconj_mem t γ₂).choose).1.1
        rw [(hconj_mem t _).choose_spec, (hconj_mem t γ₁).choose_spec,
          (hconj_mem t γ₂).choose_spec]
        change t * (γ₁.1.1 * γ₂.1.1) * t⁻¹ = _
        group)) }
  have hconjT_val : ∀ γ : Γ, (conjT γ).1.1 = t * γ.1.1 * t⁻¹ :=
    fun γ ↦ (hconj_mem t γ).choose_spec
  have hconjT_symm_val : ∀ γ : Γ, (conjT.symm γ).1.1 = t⁻¹ * γ.1.1 * t :=
    fun γ ↦ (hconj_mem t⁻¹ γ).choose_spec
  have hpr₁_t_inv : BMWGroup.pr₁ D t⁻¹ u₁ = 1 := by
    have h : t⁻¹ = BMWGroup.inl D u₁⁻¹ := (map_inv (BMWGroup.inl D) u₁).symm
    rw [h, BMWGroup.pr₁_inl, inv_mul_cancel]
  have hconjT_H₀ : ∀ γ : Γ, γ ∈ H₀ → conjT γ ∈ H₁ := fun γ hγ ↦ by
    change BMWGroup.pr₁ D (conjT γ).1.1 u₁ = u₁
    rw [hconjT_val, BMWGroup.pr₁_mul, BMWGroup.pr₁_mul, hpr₁_t_inv]
    have h1 : BMWGroup.pr₁ D γ.1.1 1 = 1 := hγ
    rw [h1, BMWGroup.pr₁_inl, mul_one]
  have hconjT_H₁ : ∀ γ : Γ, γ ∈ H₁ → conjT.symm γ ∈ H₀ := fun γ hγ ↦ by
    change BMWGroup.pr₁ D (conjT.symm γ).1.1 1 = 1
    rw [hconjT_symm_val, BMWGroup.pr₁_mul, BMWGroup.pr₁_mul, BMWGroup.pr₁_inl, mul_one]
    have h1 : BMWGroup.pr₁ D γ.1.1 u₁ = u₁ := hγ
    rw [h1, hpr₁_t_inv]
  let ψ_H : H₀ ≃* H₁ :=
    { toFun := fun x ↦ ⟨conjT x.1, hconjT_H₀ x.1 x.2⟩
      invFun := fun y ↦ ⟨conjT.symm y.1, hconjT_H₁ y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (conjT.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (conjT.apply_symm_apply y.1)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul conjT x₁.1 x₂.1) }
  -- Step 2: Equal-factor amalgam `Subgroup.AmalgamatedProduct H₀ H₀ G₁ G₂ ϕ ≃* Γ`.
  let G₁ : Subgroup H₀ := E₀.comap H₀.subtype
  let G₂ : Subgroup H₀ := E₀.comap (H₁.subtype.comp ψ_H.toMonoidHom)
  let ι₁ : E₀ →* H₀ := Subgroup.inclusion (T.stabilizer_dart_le_src e₀)
  let ι₂ : E₀ →* H₁ := Subgroup.inclusion (T.stabilizer_dart_le_tgt e₀)
  let eG₁ : E₀ ≃* G₁ :=
    { toFun := fun x ↦ ⟨ι₁ x, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eG₂ : E₀ ≃* G₂ :=
    { toFun := fun x ↦ ⟨ψ_H.symm (ι₂ x), by
        change (ψ_H (ψ_H.symm (ι₂ x))).1 ∈ E₀
        rw [ψ_H.apply_symm_apply]; exact x.2⟩
      invFun := fun y ↦ ⟨(ψ_H y.1).1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (show (ψ_H (ψ_H.symm (ι₂ x))).1 = x.1 from
        congrArg Subtype.val (ψ_H.apply_symm_apply (ι₂ x)))
      right_inv := fun y ↦ Subtype.ext (ψ_H.symm_apply_apply y.1)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul ψ_H.symm (ι₂ x₁) (ι₂ x₂)) }
  let ϕ : G₁ ≃* G₂ := eG₁.symm.trans eG₂
  let ψ_bs := TauCeti.GTree.IsSegmentAction.pushoutIEquiv (T := T) e₀
  have hpush_bs : IsPushoutSquare.{0} ι₁ ι₂ H₀.subtype H₁.subtype := by
    let φ := TauCeti.GraphOfGroups.segmentMaps ι₁ ι₂
      (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)
    rw [Group.isPushoutSquare_iff]
    refine ⟨(MonoidHom.isCommutingSquare_iff ι₁ ι₂ H₀.subtype H₁.subtype).mpr
      (MonoidHom.ext fun _ ↦ rfl), fun {K} _ f₁ f₂ hcomm ↦ ?_⟩
    let f : ∀ b : TauCeti.SerreGraph.segment.V, (TauCeti.GraphOfGroups.segment ι₁ ι₂
        (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)).vertexGroup b →* K :=
      Bool.rec (motive := fun b : TauCeti.SerreGraph.segment.V ↦
        (TauCeti.GraphOfGroups.segment ι₁ ι₂
          (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)).vertexGroup b →* K)
        f₁ f₂
    have hf : ∀ b : TauCeti.SerreGraph.segment.V, (f b).comp (φ b) = f₁.comp ι₁ :=
      Bool.rec (motive := fun b : TauCeti.SerreGraph.segment.V ↦ (f b).comp (φ b) = f₁.comp ι₁)
        (by dsimp only [φ]; rw [TauCeti.GraphOfGroups.segmentMaps_false]; rfl)
        (by dsimp only [φ]; rw [TauCeti.GraphOfGroups.segmentMaps_true]; exact hcomm.w.symm)
    let L := Monoid.PushoutI.lift (φ := φ) f (f₁.comp ι₁) hf
    refine ⟨L.comp ψ_bs.symm.toMonoidHom, ⟨?_, ?_⟩, fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ ?_⟩
    · ext a
      change L (ψ_bs.symm (H₀.subtype a)) = f₁ a
      have ha : ψ_bs (Monoid.PushoutI.of (φ := φ) false a) = H₀.subtype a :=
        TauCeti.GTree.IsSegmentAction.pushoutIEquiv_of_false e₀ a
      rw [← ha, ψ_bs.symm_apply_apply]
      exact Monoid.PushoutI.lift_of (φ := φ) (i := false) f (f₁.comp ι₁) hf a
    · ext b
      change L (ψ_bs.symm (H₁.subtype b)) = f₂ b
      have hb : ψ_bs (Monoid.PushoutI.of (φ := φ) true b) = H₁.subtype b :=
        TauCeti.GTree.IsSegmentAction.pushoutIEquiv_of_true e₀ b
      rw [← hb, ψ_bs.symm_apply_apply]
      exact Monoid.PushoutI.lift_of (φ := φ) (i := true) f (f₁.comp ι₁) hf b
    · have : Nonempty TauCeti.SerreGraph.segment.V := ⟨(false : TauCeti.SerreGraph.segment.V)⟩
      have hcomp : Ψ.comp ψ_bs.toMonoidHom = L :=
        Monoid.PushoutI.hom_ext_nonempty fun b ↦ MonoidHom.ext fun x ↦ by
          cases b with
          | false =>
            change Ψ (ψ_bs (Monoid.PushoutI.of (φ := φ) false x)) =
              L (Monoid.PushoutI.of (φ := φ) false x)
            rw [TauCeti.GTree.IsSegmentAction.pushoutIEquiv_of_false e₀ x,
              Monoid.PushoutI.lift_of (φ := φ) (i := false) f (f₁.comp ι₁) hf x]
            exact DFunLike.congr_fun hΨ₁ x
          | true =>
            change Ψ (ψ_bs (Monoid.PushoutI.of (φ := φ) true x)) =
              L (Monoid.PushoutI.of (φ := φ) true x)
            rw [TauCeti.GTree.IsSegmentAction.pushoutIEquiv_of_true e₀ x,
              Monoid.PushoutI.lift_of (φ := φ) (i := true) f (f₁.comp ι₁) hf x]
            exact DFunLike.congr_fun hΨ₂ x
      ext g
      have h := DFunLike.congr_fun hcomp (ψ_bs.symm g)
      simpa using h
  have hpush_eq : IsPushoutSquare.{0} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)
      H₀.subtype (H₁.subtype.comp ψ_H.toMonoidHom) :=
    hpush_bs.of_mulEquiv (e₀ := eG₁) (e₁ := MulEquiv.refl H₀) (e₂ := ψ_H.symm)
      (e := MulEquiv.refl Γ)
      (MonoidHom.ext fun _ ↦ rfl)
      (MonoidHom.ext fun x ↦ by
        change ψ_H.symm (ι₂ x) = (G₂.subtype (ϕ (eG₁ x)))
        simp [ϕ, eG₂])
      (MonoidHom.ext fun _ ↦ rfl)
      (MonoidHom.ext fun y ↦ by
        change y.1 = (ψ_H (ψ_H.symm y)).1
        rw [ψ_H.apply_symm_apply])
  have hpush_ap : IsPushoutSquare.{0} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)
      (Subgroup.amalgamInl ϕ) (Subgroup.amalgamInr ϕ) :=
    (Subgroup.isGroupAmalgam_amalgamatedProduct ϕ).isPushoutSquare
  let ψ_amalg : Subgroup.AmalgamatedProduct H₀ H₀ G₁ G₂ ϕ ≃* Γ := hpush_ap.mulEquiv hpush_eq
  -- Step 3: `H₀` is free, finitely generated, and of rank `≥ f₀`.
  obtain ⟨hH₀_free, hH₀_fg, hrank_H₀⟩ := bmStabilizer_free_fg_rank f₀
  have _ : IsFreeGroup H₀ := hH₀_free
  have _ : Group.FG H₀ := hH₀_fg
  -- Step 4: `G₁.index = 2 * Fintype.card BMA = 270 ≥ 4` and `G₁.FiniteIndex`, `G₂.FiniteIndex`.
  obtain ⟨hG₁_ind, hE₁_ind⟩ := bmStabilizer_index_eq f₀
  have hG₁_fi : G₁.FiniteIndex := ⟨by rw [hG₁_ind, card_BMA]; decide⟩
  have hG₁_ge : 4 ≤ G₁.index := by rw [hG₁_ind, card_BMA]; omega
  have hG₂_ind : G₂.index = 2 * Fintype.card BMA := by
    have hcomap : G₂ = (E₀.comap H₁.subtype).comap ψ_H.toMonoidHom := rfl
    rw [hcomap, Subgroup.index_comap_of_surjective _ ψ_H.surjective, hE₁_ind]
  have hG₂_fi : G₂.FiniteIndex := ⟨by rw [hG₂_ind, card_BMA]; decide⟩
  exact ⟨H₀, Γ, FreeGroup BMA, FreeGroup (BMB f₀), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    G₁, G₂, hG₁_fi, hG₂_fi, ϕ,
    freeCayleyTree BMA, freeCayleyTree (BMB f₀),
    2 * Fintype.card BMA, 2 * Fintype.card (BMB f₀), α₁, α₂,
    hrank_H₀, hG₁_ge, ⟨ψ_amalg⟩, hact⟩

end BassSerreAmalgam

end Group.BurgerMozes
