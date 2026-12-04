module

public import PaperLib.GroupTheory.Ends.KarrassPietrowskiSolitar
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.GroupTheory.Ends.GrushkoRank
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.TriangleGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Karrass–Pietrowski–Solitar Characterization and Virtual Freeness of `SL(2, ℤ)`

This module completes the Karrass–Pietrowski–Solitar structure theory built on
`PaperLib.GroupTheory.Ends.KarrassPietrowskiSolitar`:

1. **Karrass–Pietrowski–Solitar characterization**
   (`Group.exists_finite_graphOfGroups_pi1Tree_mulEquiv_of_fg_isVirtuallyFree`): every finitely
   generated virtually free group `G` is isomorphic to `π₁Tree 𝒢 T.darts` for a graph of groups
   `𝒢` over a finite connected Serre graph `Γ` with finite vertex groups and spanning tree `T`.
2. **Virtual freeness and finite presentation of `SL(2, ℤ)`** (`Group.isVirtuallyFree_sl2z`):
   `SL(2, ℤ)` is finitely generated, finitely presented, and virtually free (via
   `PSL(2, ℤ) ≃* Δ(3, 2, ∞) ≃* (ℤ/3ℤ) ∗ (ℤ/2ℤ)` and congruence level-`5` subgroup `Γ(5)`), yet
   contains `4`-torsion `ModularGroup.S` and is not a free group.

## Main declarations

* `Group.exists_finite_graphOfGroups_pi1Tree_mulEquiv_of_fg_isVirtuallyFree`
* `Group.isVirtuallyFree_sl2z`
-/

public section

open scoped MatrixGroups
open TauCeti

universe w

namespace Group

section KarrassPietrowskiSolitar

private theorem eq_one_of_isMulTorsionFree {M : Type*} [Monoid M] [IsMulTorsionFree M] {a : M}
    (hfin : IsOfFinOrder a) : a = 1 :=
  let ⟨_, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  (pow_eq_one_iff_left (Nat.ne_of_gt hn)).mp hp

private theorem finite_of_finiteIndex_of_subsingleton {G : Type*} [Group G]
    (N : Subgroup G) [N.FiniteIndex] [Subsingleton N] : Finite G := by
  have : Finite (G ⧸ N) := inferInstance
  have heq : N = ⊥ := eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1))
  let e : G ≃ G ⧸ N :=
    { toFun := QuotientGroup.mk
      invFun := Quotient.out
      left_inv := fun g ↦ by
        have hrel : QuotientGroup.leftRel N (Quotient.out (QuotientGroup.mk g)) g :=
          Quotient.exact (Quotient.out_eq (QuotientGroup.mk g))
        rw [QuotientGroup.leftRel_apply] at hrel
        have hmem : (Quotient.out (QuotientGroup.mk g))⁻¹ * g ∈ (⊥ : Subgroup G) :=
          (congrArg ((Quotient.out (QuotientGroup.mk g))⁻¹ * g ∈ ·) heq).mp hrel
        rw [Subgroup.mem_bot] at hmem
        exact inv_mul_eq_one.mp hmem
      right_inv := Quotient.out_eq }
  exact Finite.of_equiv (G ⧸ N) e.symm

/-- **The Karrass–Pietrowski–Solitar Structure Theorem**: every finitely generated virtually free
group `G` is isomorphic to the fundamental group `π₁Tree 𝒢 T.darts` of a graph of groups `𝒢` over a
finite connected Serre graph `Γ` with finite vertex groups and spanning tree `T`. -/
theorem exists_finite_graphOfGroups_pi1Tree_mulEquiv_of_fg_isVirtuallyFree
    (G : Type w) [Group G] [Group.FG G] [Group.IsVirtuallyFree G] :
    ∃ (Γ : SerreGraph.{w, w}) (𝒢 : GraphOfGroups.{w, w, w, w} Γ) (T : Γ.SpanningTree),
      Finite Γ.V ∧ Finite Γ.E ∧ (∀ v : Γ.V, Finite (𝒢.vertexGroup v)) ∧
        Nonempty (G ≃* GraphOfGroups.π₁Tree 𝒢 T.darts) := by
  suffices h_ind : ∀ (r : ℕ) (G : Type w) [Group G] [Group.FG G] (N : Subgroup G)
      [N.Normal] [N.FiniteIndex] [IsFreeGroup N] [Group.FG N],
      Group.rank N = r →
      ∃ (Γ : SerreGraph.{w, w}) (𝒢 : GraphOfGroups.{w, w, w, w} Γ) (T : Γ.SpanningTree),
        Finite Γ.V ∧ Finite Γ.E ∧ (∀ v : Γ.V, Finite (𝒢.vertexGroup v)) ∧
          Nonempty (G ≃* GraphOfGroups.π₁Tree 𝒢 T.darts) by
    obtain ⟨H, hH_fin, hH_free⟩ := ‹Group.IsVirtuallyFree G›
    let N : Subgroup G := H.normalCore
    have hN_norm : N.Normal := Subgroup.normalCore_normal H
    have hN_fin : N.FiniteIndex := Subgroup.finiteIndex_normalCore H
    have hN_le : N ≤ H := Subgroup.normalCore_le H
    let eNH : N ≃* N.subgroupOf H := (Subgroup.subgroupOfEquivOfLe hN_le).symm
    have hN_free : IsFreeGroup N := IsFreeGroup.ofMulEquiv eNH.symm
    have hN_fg : Group.FG N := Subgroup.fg_of_index_ne_zero N
    exact h_ind (Group.rank N) G N rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro G _ _ N hN_norm hN_fin hN_free hN_fg hr
    have : Group.IsVirtuallyFree G := ⟨N, hN_fin, hN_free⟩
    cases r with
    | zero =>
      have hN_sub : Subsingleton N := by
        obtain ⟨S, hcard, hS⟩ := Group.rank_spec N
        rw [hr, Finset.card_eq_zero] at hcard
        subst hcard
        rw [Finset.coe_empty, Subgroup.closure_empty] at hS
        refine ⟨fun a b ↦ ?_⟩
        have ha : a ∈ (⊤ : Subgroup N) := trivial
        have hb : b ∈ (⊤ : Subgroup N) := trivial
        rw [← hS, Subgroup.mem_bot] at ha hb
        exact ha.trans hb.symm
      have hG_fin : Finite G := finite_of_finiteIndex_of_subsingleton N
      let Γ₀ : SerreGraph.{w, w} :=
        { V := PUnit.{w + 1}
          E := PEmpty.{w + 1}
          src := fun e ↦ PEmpty.elim e
          rev := fun e ↦ PEmpty.elim e
          rev_rev := fun e ↦ PEmpty.elim e
          rev_ne := fun e ↦ PEmpty.elim e }
      let 𝒢₀ : GraphOfGroups.{w, w, w, w} Γ₀ :=
        { vertexGroup := fun _ ↦ G
          instGroupVertexGroup := fun _ ↦ inferInstance
          edgeGroup := fun _ ↦ PUnit.{w + 1}
          instGroupEdgeGroup := fun _ ↦ inferInstance
          ω := fun _ ↦ 1
          ω_injective := fun _ ↦ Function.injective_of_subsingleton _ }
      let T₀ : Γ₀.SpanningTree :=
        { darts := ∅
          rev_mem := fun e ↦ PEmpty.elim e
          isTree :=
            (Γ₀.restrict ∅ (fun e ↦ PEmpty.elim e)).isTree_iff.mpr
              ⟨(Γ₀.restrict ∅ _).connected_iff.mpr
                  ⟨⟨PUnit.unit⟩, (Γ₀.restrict ∅ _).preconnected_iff.mpr
                    fun ⟨⟩ ⟨⟩ ↦ ⟨@Quiver.Path.nil _ (Γ₀.restrict ∅ _).toQuiver _⟩⟩,
               (Γ₀.restrict ∅ _).isAcyclic_iff.mpr fun _ p _ ↦ by
                 cases p with
                 | nil => rfl
                 | cons _ d => exact PEmpty.elim d.1.1⟩ }
      let e₀ : G ≃* GraphOfGroups.π₁Tree 𝒢₀ T₀.darts :=
        MonoidHom.toMulEquiv
          (GraphOfGroups.π₁Tree.of (𝔸 := 𝒢₀) T₀.darts PUnit.unit)
          (GraphOfGroups.π₁Tree.lift (𝔸 := 𝒢₀) (T := T₀.darts)
            (fun _ ↦ MonoidHom.id G) (fun e ↦ PEmpty.elim e)
            (fun e ↦ PEmpty.elim e) (fun e ↦ PEmpty.elim e) (fun e ↦ PEmpty.elim e))
          (MonoidHom.ext fun g ↦ by
            dsimp only [MonoidHom.comp_apply]
            exact GraphOfGroups.π₁Tree.lift_of ..)
          (GraphOfGroups.π₁Tree.hom_ext
            (fun ⟨⟩ ↦ MonoidHom.ext fun g ↦ by
              dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
              exact congrArg (GraphOfGroups.π₁Tree.of (𝔸 := 𝒢₀) T₀.darts PUnit.unit)
                (GraphOfGroups.π₁Tree.lift_of ..))
            (fun e ↦ PEmpty.elim e))
      exact ⟨Γ₀, 𝒢₀, T₀, inferInstanceAs (Finite PUnit.{w + 1}),
        inferInstanceAs (Finite PEmpty.{w + 1}), fun _ ↦ hG_fin, ⟨e₀⟩⟩
    | succ k =>
      have hN_nt : Nontrivial N := by
        by_contra hnot
        rw [not_nontrivial_iff_subsingleton] at hnot
        have : Group.rank N = 0 := Group.rank_eq_zero N
        omega
      have hN_tf : IsMulTorsionFree N := by
        refine IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ ?_
        let eN := (IsFreeGroup.basis N).repr
        have hx1 : eN x = 1 :=
          eq_one_of_isMulTorsionFree (eN.toMonoidHom.isOfFinOrder hfin)
        exact hx (eN.injective (hx1.trans (map_one eN).symm))
      have hG_inf : Infinite G := by
        obtain ⟨n₀, hn₀_ne⟩ := exists_ne (1 : N)
        have hN_inf : Infinite N := by
          refine Infinite.of_injective (fun m : ℕ ↦ n₀ ^ m) fun a b hab ↦ ?_
          dsimp only at hab
          wlog hle : a ≤ b generalizing a b
          · exact (this b a hab.symm (le_of_not_ge hle)).symm
          have hpow : n₀ ^ (b - a) = 1 := by
            apply mul_left_cancel (a := n₀ ^ a)
            rw [← pow_add, Nat.add_sub_of_le hle, hab, mul_one]
          by_contra hne_ab
          have hpos : 0 < b - a := by omega
          have hfin_n₀ : IsOfFinOrder n₀ := isOfFinOrder_iff_pow_eq_one.mpr ⟨b - a, hpos, hpow⟩
          exact hn₀_ne (eq_one_of_isMulTorsionFree hfin_n₀)
        exact Infinite.of_injective (Subtype.val : N → G) Subtype.val_injective
      obtain ⟨T₀, hstab₀, hno_fix₀⟩ :=
        Group.exists_gTree_finite_dartStabilizer_of_infinite_fg_isVirtuallyFree (G := G)
      let hhyp : ∃ g : G, T₀.IsHyperbolic g := T₀.exists_isHyperbolic_of_fg hno_fix₀
      let T_min : GTree.{w, w} G := T₀.minimalSubtree hhyp
      have hmin : T_min.IsMinimal := T₀.minimalSubtree_isMinimal hhyp
      have hstab_min : ∀ e : T_min.E, Finite (MulAction.stabilizer G e) := fun e ↦ by
        have heq : MulAction.stabilizer G e = MulAction.stabilizer G e.1 := by
          ext g
          exact Subtype.ext_iff
        rw [heq]
        exact hstab₀ e.1
      have hno_fix_min : ∀ x : T_min.V, ∃ g : G, g • x ≠ x := by
        intro x
        by_contra hfix
        push Not at hfix
        exact hno_fix₀ (T₀.isEllipticSubgroup_iff_forall.mpr
          ⟨x.1, fun g _ ↦ congrArg Subtype.val (hfix g)⟩)
      let Δ := T_min.toSerreGraph.quotientGraph G
      have : Finite Δ.V := hmin.finite_quotientGraph_V
      have : Finite Δ.E := hmin.finite_quotientGraph_E
      obtain ⟨T_Δ, L, ⟨φ_G⟩⟩ :=
        SerreGraph.exists_quotientGraphOfGroups_equiv T_min.toSerreGraph G T_min.isTree
      let 𝒟 := L.quotientGraphOfGroups
      have h𝒟_edge_fin : ∀ y : Δ.GeomEdge, Finite (𝒟.edgeGroup y) := fun y ↦ by
        obtain ⟨d, rfl⟩ := Δ.toGeomEdge_surjective y
        have hset : (L.edgeStabilizer (Δ.toGeomEdge d) : Set G) =
            (MulAction.stabilizer G (L.liftDart d) : Set G) :=
          congrArg SetLike.coe (L.edgeStabilizer_toGeomEdge d)
        let eStab : 𝒟.edgeGroup (Δ.toGeomEdge d) ≃ MulAction.stabilizer G (L.liftDart d) :=
          { toFun := fun c ↦ ⟨c.1, SetLike.mem_coe.mp (hset ▸ c.2)⟩
            invFun := fun c ↦ ⟨c.1, SetLike.mem_coe.mp (hset.symm ▸ c.2)⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        exact Finite.of_equiv _ eStab.symm
      have hstab_N : ∀ e : T_min.E, MulAction.stabilizer N e = ⊥ := by
        intro e
        refine eq_bot_iff.mpr fun n hn ↦ Subgroup.mem_bot.mpr ?_
        have : Finite (MulAction.stabilizer G e) := hstab_min e
        have : Finite ((MulAction.stabilizer G e).subgroupOf N) :=
          Finite.of_injective (fun z : (MulAction.stabilizer G e).subgroupOf N ↦
            (⟨z.1.1, z.2⟩ : MulAction.stabilizer G e))
            (fun a b (h : (⟨a.1.1, a.2⟩ : MulAction.stabilizer G e) = ⟨b.1.1, b.2⟩) ↦
              Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.stabilizer G e ↦ z.1) h)))
        have : Finite (MulAction.stabilizer N e) :=
          Finite.of_injective (fun z : MulAction.stabilizer N e ↦
            (⟨z.1, z.2⟩ : (MulAction.stabilizer G e).subgroupOf N))
            (fun a b (h : (⟨a.1, a.2⟩ : (MulAction.stabilizer G e).subgroupOf N) = ⟨b.1, b.2⟩) ↦
              Subtype.ext (congrArg (fun z : (MulAction.stabilizer G e).subgroupOf N ↦ z.1) h))
        have hfin_n : IsOfFinOrder (⟨n, hn⟩ : MulAction.stabilizer N e) := isOfFinOrder_of_finite _
        have hfin_N : IsOfFinOrder n := Submonoid.isOfFinOrder_coe.mpr hfin_n
        exact eq_one_of_isMulTorsionFree hfin_N
      let T_min_N : GTree.{w, w} N := T_min.restrictSubgroup N
      have hstab_N_res : ∀ e : T_min_N.E, MulAction.stabilizer N e = ⊥ := hstab_N
      let Q_N := T_min_N.toSerreGraph.quotientGraph (⊤ : Subgroup N)
      obtain ⟨T_N⟩ := Q_N.exists_spanningTree
        (T_min_N.toSerreGraph.quotientGraph_connected (⊤ : Subgroup N) T_min_N.isTree.connected)
      obtain ⟨L_N⟩ := SerreGraph.exists_quotientLift T_min_N.toSerreGraph (⊤ : Subgroup N) T_N
      obtain ⟨O_N, hO_N⟩ := SerreGraph.exists_isOrientation Q_N
      let eStabTop : ∀ w : Q_N.V,
          ↥(MulAction.stabilizer (⊤ : Subgroup N) (L_N.liftV w)) ≃*
            ↥(MulAction.stabilizer N (L_N.liftV w)) := fun w ↦
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, trivial⟩, x.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_mul' := fun _ _ ↦ Subtype.ext rfl }
      let eCoprodTop :
          (Monoid.CoprodI fun w : Q_N.V ↦
            ↥(MulAction.stabilizer (⊤ : Subgroup N) (L_N.liftV w))) ≃*
            (Monoid.CoprodI fun w : Q_N.V ↦
              ↥(MulAction.stabilizer N (L_N.liftV w))) :=
        MonoidHom.toMulEquiv
          (Monoid.CoprodI.lift fun w ↦ (Monoid.CoprodI.of (i := w)).comp (eStabTop w).toMonoidHom)
          (Monoid.CoprodI.lift fun w ↦
            (Monoid.CoprodI.of (i := w)).comp (eStabTop w).symm.toMonoidHom)
          (Monoid.CoprodI.ext_hom _ _ fun w ↦ MonoidHom.ext fun x ↦ by simp)
          (Monoid.CoprodI.ext_hom _ _ fun w ↦ MonoidHom.ext fun x ↦ by simp)
      let kuroshIso :
          N ≃* Monoid.Coprod
            (Monoid.CoprodI fun w : Q_N.V ↦
              ↥(MulAction.stabilizer N (L_N.liftV w)))
            (FreeGroup ↥(O_N \ T_N.darts)) :=
        (Subgroup.topEquiv (G := N)).symm.trans
          ((T_min_N.kuroshSubgroupEquiv hstab_N_res ⊤ hO_N L_N).trans
            (MulEquiv.coprodCongr eCoprodTop (MulEquiv.refl _)))
      have h_vertex_ind : ∀ v : Δ.V,
          ∃ (Γ_v : SerreGraph.{w, w}) (𝒢_v : GraphOfGroups.{w, w, w, w} Γ_v)
            (T_v : Γ_v.SpanningTree),
            Finite Γ_v.V ∧ Finite Γ_v.E ∧ (∀ u : Γ_v.V, Finite (𝒢_v.vertexGroup u)) ∧
              Nonempty (𝒟.vertexGroup v ≃* GraphOfGroups.π₁Tree 𝒢_v T_v.darts) := by
        intro v
        let D_v : Subgroup G := MulAction.stabilizer G (L.liftV v)
        let N_v : Subgroup D_v := N.subgroupOf D_v
        have hNv_norm : N_v.Normal := Subgroup.normal_subgroupOf
        have hNv_fin : N_v.FiniteIndex := inferInstance
        let eNv_subN : N_v ≃* ↥((N ⊓ D_v).subgroupOf N) :=
          { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.2, x.1.2⟩
            invFun := fun x ↦ ⟨⟨x.1.1, x.2.2⟩, x.2.1⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
        have hNv_free : IsFreeGroup N_v := IsFreeGroup.ofMulEquiv eNv_subN.symm
        let w_v : Q_N.V :=
          (T_min_N.toSerreGraph.quotientHom (⊤ : Subgroup N)).mapV (L.liftV v)
        obtain ⟨n₀_top, hn₀⟩ :=
          (TauCeti.SerreGraph.quotientHom_mapV_eq_iff
            (Γ := T_min_N.toSerreGraph) (G := (⊤ : Subgroup N))).mp (L_N.mapV_liftV w_v)
        let n₀ : N := n₀_top.1
        have hn₀' : n₀ • L_N.liftV w_v = L.liftV v := hn₀
        let StabN_w : Subgroup N := MulAction.stabilizer N (L_N.liftV w_v)
        let conjStab : StabN_w ≃* N_v :=
          { toFun := fun m ↦ ⟨⟨n₀.1 * m.1.1 * n₀.1⁻¹, by
              rw [MulAction.mem_stabilizer_iff, ← hn₀']
              change ((n₀ * m.1 * n₀⁻¹) • (n₀ • L_N.liftV w_v) : T_min_N.V) = n₀ • L_N.liftV w_v
              rw [mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp m.2]⟩,
              hN_norm.conj_mem (n := m.1.1) m.1.2 n₀.1⟩
            invFun := fun m ↦ ⟨⟨n₀.1⁻¹ * m.1.1 * n₀.1,
              hN_norm.conj_mem' (n := m.1.1) (Subgroup.mem_subgroupOf.mp m.2) n₀.1⟩, by
              rw [MulAction.mem_stabilizer_iff]
              change ((n₀⁻¹ * ⟨m.1.1, Subgroup.mem_subgroupOf.mp m.2⟩ * n₀) •
                L_N.liftV w_v : T_min_N.V) = L_N.liftV w_v
              rw [mul_smul, mul_smul, hn₀']
              have hm_fix : (m.1.1 : G) • L.liftV v = L.liftV v :=
                MulAction.mem_stabilizer_iff.mp m.1.2
              change n₀⁻¹ • ((m.1.1 : G) • L.liftV v : T_min_N.V) = L_N.liftV w_v
              rw [hm_fix, ← hn₀']
              exact inv_smul_smul (n₀ : N) (L_N.liftV w_v : T_min_N.V)⟩
            left_inv := fun m ↦ Subtype.ext (Subtype.ext (by group))
            right_inv := fun m ↦ Subtype.ext (Subtype.ext (by group))
            map_mul' := fun m₁ m₂ ↦ Subtype.ext (Subtype.ext (by
              dsimp only [Subgroup.coe_mul]; group)) }
        let W_rest := { w : Q_N.V // w ≠ w_v }
        let K_rest := Monoid.Coprod
          (Monoid.CoprodI fun s : W_rest ↦ ↥(MulAction.stabilizer N (L_N.liftV s.1)))
          (FreeGroup ↥(O_N \ T_N.darts))
        let splitCoprodI :
            (Monoid.CoprodI fun w : Q_N.V ↦
              ↥(MulAction.stabilizer N (L_N.liftV w))) ≃*
              Monoid.Coprod ↥StabN_w
                (Monoid.CoprodI fun s : W_rest ↦ ↥(MulAction.stabilizer N (L_N.liftV s.1))) := by
          classical
          exact MonoidHom.toMulEquiv
            (Monoid.CoprodI.lift fun w ↦
              if hw : w = w_v then
                Monoid.Coprod.inl.comp (MulEquiv.cast (M := fun u ↦
                  ↥(MulAction.stabilizer N (L_N.liftV u))) hw).toMonoidHom
              else
                Monoid.Coprod.inr.comp
                  (Monoid.CoprodI.of (M := fun s : W_rest ↦
                    ↥(MulAction.stabilizer N (L_N.liftV s.1))) (i := (⟨w, hw⟩ : W_rest))))
            (Monoid.Coprod.lift
              (Monoid.CoprodI.of (M := fun u : Q_N.V ↦
                ↥(MulAction.stabilizer N (L_N.liftV u))) (i := w_v))
              (Monoid.CoprodI.lift fun s : W_rest ↦
                Monoid.CoprodI.of (M := fun u : Q_N.V ↦
                  ↥(MulAction.stabilizer N (L_N.liftV u))) (i := s.1)))
            (Monoid.CoprodI.ext_hom _ _ fun w ↦ MonoidHom.ext fun g ↦ by
              simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
              rw [Monoid.CoprodI.lift_of]
              split_ifs with hw
              · subst hw
                rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.cast_apply,
                  cast_eq, Monoid.Coprod.lift_apply_inl]
              · rw [MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inr, Monoid.CoprodI.lift_of])
            (Monoid.Coprod.hom_ext
              (MonoidHom.ext fun g ↦ by
                simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
                rw [Monoid.Coprod.lift_apply_inl, Monoid.CoprodI.lift_of]
                split_ifs with h
                · rfl
                · exact absurd rfl h)
              (Monoid.CoprodI.ext_hom _ _ fun s ↦ MonoidHom.ext fun g ↦ by
                simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
                rw [Monoid.Coprod.lift_apply_inr, Monoid.CoprodI.lift_of, Monoid.CoprodI.lift_of]
                split_ifs with h
                · exact absurd h s.2
                · rfl))
        let assocIso :
            Monoid.Coprod
              (Monoid.Coprod ↥StabN_w
                (Monoid.CoprodI fun s : W_rest ↦ ↥(MulAction.stabilizer N (L_N.liftV s.1))))
              (FreeGroup ↥(O_N \ T_N.darts)) ≃*
              Monoid.Coprod ↥StabN_w K_rest :=
          MonoidHom.toMulEquiv
            (Monoid.Coprod.lift
              (Monoid.Coprod.lift Monoid.Coprod.inl
                (Monoid.Coprod.inr.comp Monoid.Coprod.inl))
              (Monoid.Coprod.inr.comp Monoid.Coprod.inr))
            (Monoid.Coprod.lift
              (Monoid.Coprod.inl.comp Monoid.Coprod.inl)
              (Monoid.Coprod.lift
                (Monoid.Coprod.inl.comp Monoid.Coprod.inr)
                Monoid.Coprod.inr))
            (Monoid.Coprod.hom_ext
              (Monoid.Coprod.hom_ext
                (MonoidHom.ext fun x ↦ by
                  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
                  rw [Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inl]
                  rfl)
                (Monoid.CoprodI.ext_hom _ _ fun s ↦ MonoidHom.ext fun g ↦ by
                  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
                  rw [Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr]
                  rfl))
              (MonoidHom.ext fun x ↦ by
                simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
                rw [Monoid.Coprod.lift_apply_inr]
                rfl))
            (Monoid.Coprod.hom_ext
              (MonoidHom.ext fun x ↦ by
                simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
                rw [Monoid.Coprod.lift_apply_inl]
                rfl)
              (Monoid.Coprod.hom_ext
                (Monoid.CoprodI.ext_hom _ _ fun s ↦ MonoidHom.ext fun g ↦ by
                  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
                  rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]
                  rfl)
                (MonoidHom.ext fun x ↦ by
                  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
                  rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inr]
                  rfl)))
        let eN_split : N ≃* Monoid.Coprod ↥N_v K_rest :=
          kuroshIso.trans ((MulEquiv.coprodCongr splitCoprodI (MulEquiv.refl _)).trans
            (assocIso.trans (MulEquiv.coprodCongr conjStab (MulEquiv.refl K_rest))))
        have h_fg_and_lt : ∃ (_ : Group.FG N_v), Group.rank N_v < k + 1 := by
          by_cases hnt_Nv : Nontrivial N_v
          · by_cases hnt_K : Nontrivial K_rest
            · obtain ⟨hfg_Nv, _, hlt, _⟩ := Group.rank_lt_of_mulEquiv_coprod eN_split
              exact ⟨hfg_Nv, hr ▸ hlt⟩
            · exfalso
              rw [not_nontrivial_iff_subsingleton] at hnt_K
              have hsurj_inl : Function.Surjective (Monoid.Coprod.inl : N_v →*
                  Monoid.Coprod N_v K_rest) := by
                intro z
                induction z using Monoid.Coprod.induction_on with
                | inl a => exact ⟨a, rfl⟩
                | inr b =>
                  rw [Subsingleton.elim b 1, map_one]
                  exact ⟨1, map_one _⟩
                | mul _ _ ha hb =>
                  obtain ⟨a, rfl⟩ := ha
                  obtain ⟨b, rfl⟩ := hb
                  exact ⟨a * b, map_mul _ a b⟩
              have hStab_top : StabN_w = ⊤ := by
                rw [eq_top_iff]
                intro n _
                obtain ⟨m, hm⟩ := hsurj_inl (eN_split n)
                have h_eq : eN_split.symm (Monoid.Coprod.inl m) = n :=
                  eN_split.symm_apply_eq.mpr hm
                have hmem_stab : eN_split.symm (Monoid.Coprod.inl m) ∈ StabN_w := by
                  have h1 : eN_split.symm (Monoid.Coprod.inl m) =
                      ((T_min_N.kuroshSubgroupEquiv hstab_N_res ⊤ hO_N L_N).symm
                        (Monoid.Coprod.inl
                          (Monoid.CoprodI.of ((eStabTop w_v).symm (conjStab.symm m)))) : N) := by
                    change ((T_min_N.kuroshSubgroupEquiv hstab_N_res ⊤ hO_N L_N).symm
                      (Monoid.Coprod.inl (eCoprodTop.symm
                        (Monoid.CoprodI.of (M := fun w : Q_N.V ↦
                          ↥(MulAction.stabilizer N (L_N.liftV w)))
                          (i := w_v) (conjStab.symm m)))) : N) = _
                    have hlift : eCoprodTop.symm
                        (Monoid.CoprodI.of (M := fun w : Q_N.V ↦
                          ↥(MulAction.stabilizer N (L_N.liftV w)))
                          (i := w_v) (conjStab.symm m)) =
                        Monoid.CoprodI.of (M := fun w : Q_N.V ↦
                          ↥(MulAction.stabilizer (↥(⊤ : Subgroup N)) (L_N.liftV w)))
                          (i := w_v) ((eStabTop w_v).symm (conjStab.symm m)) := by
                      rw [MulEquiv.symm_apply_eq]
                      change Monoid.CoprodI.of (M := fun w : Q_N.V ↦
                          ↥(MulAction.stabilizer N (L_N.liftV w)))
                          (i := w_v) (conjStab.symm m) =
                        (Monoid.CoprodI.lift fun w : Q_N.V ↦
                          Monoid.CoprodI.of.comp (eStabTop w).toMonoidHom)
                          (Monoid.CoprodI.of (M := fun w : Q_N.V ↦
                            ↥(MulAction.stabilizer (↥(⊤ : Subgroup N)) (L_N.liftV w)))
                            (i := w_v) ((eStabTop w_v).symm (conjStab.symm m)))
                      rw [Monoid.CoprodI.lift_of]
                      dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
                      rw [MulEquiv.apply_symm_apply]
                    rw [hlift]
                  rw [h1, T_min_N.kuroshSubgroupEquiv_symm_inl_of hstab_N_res ⊤ hO_N L_N w_v
                    ((eStabTop w_v).symm (conjStab.symm m))]
                  exact (conjStab.symm m).2
                rwa [← h_eq]
              have hfix_Lv : ∀ n : N, n • L.liftV v = L.liftV v := by
                intro n
                have h1 : (n₀⁻¹ * n * n₀) • L_N.liftV w_v = L_N.liftV w_v := by
                  have hmem_top : (n₀⁻¹ * n * n₀) ∈ StabN_w := by
                    rw [hStab_top]; trivial
                  exact MulAction.mem_stabilizer_iff.mp hmem_top
                rw [← hn₀]
                calc
                  n • (n₀ • L_N.liftV w_v) = (n * n₀) • L_N.liftV w_v := (mul_smul _ _ _).symm
                  _ = n₀ • ((n₀⁻¹ * n * n₀) • L_N.liftV w_v) := by
                    rw [← mul_smul]; congr 1; group
                  _ = n₀ • L_N.liftV w_v := by rw [h1]
              obtain ⟨g₀, hg₀⟩ := hno_fix_min (L.liftV v)
              obtain ⟨n₁, hn₁⟩ := exists_ne (1 : N)
              have hfix_g₀ : ∀ n : N, n • (g₀ • L.liftV v) = g₀ • L.liftV v := by
                intro n
                let n' : N := ⟨g₀⁻¹ * n.1 * g₀, hN_norm.conj_mem' n.1 n.2 g₀⟩
                calc
                  n • (g₀ • L.liftV v) = n.1 • (g₀ • L.liftV v) := rfl
                  _ = (n.1 * g₀) • L.liftV v := (mul_smul n.1 g₀ (L.liftV v)).symm
                  _ = g₀ • (n' • L.liftV v) := by
                    change (n.1 * g₀) • L.liftV v = g₀ • ((g₀⁻¹ * n.1 * g₀) • L.liftV v)
                    rw [← mul_smul]; congr 1; group
                  _ = g₀ • L.liftV v := by rw [hfix_Lv n']
              obtain ⟨p, hp_red, -⟩ :=
                T_min.isTree.existsUnique_isReduced (L.liftV v) (g₀ • L.liftV v)
              obtain ⟨f, hf_mem⟩ :
                  ∃ f : T_min.E, f ∈ SerreGraph.Path.darts T_min.toSerreGraph p := by
                have hdarts_ne : SerreGraph.Path.darts T_min.toSerreGraph p ≠ [] := by
                  intro hemp
                  have hlen0 : p.length = 0 := by
                    rw [← SerreGraph.Path.length_darts, hemp, List.length_nil]
                  exact hg₀ (p.eq_of_length_zero hlen0).symm
                rcases List.exists_mem_of_ne_nil _ hdarts_ne with ⟨f, hf⟩
                exact ⟨f, hf⟩
              have hfix_f : n₁ • f = f := by
                change (n₁ : G) • f = f
                rw [T_min.smul_dart_def]
                exact SerreGraph.Aut.smul_eq_of_mem_darts T_min.isTree.isAcyclic
                  (T_min.action (n₁ : G))
                  (by rw [← T_min.smul_vertex_def]; exact hfix_Lv n₁)
                  (by rw [← T_min.smul_vertex_def]; exact hfix_g₀ n₁)
                  hp_red hf_mem
              have hn₁_stab : n₁ ∈ MulAction.stabilizer N f :=
                MulAction.mem_stabilizer_iff.mpr hfix_f
              rw [hstab_N f, Subgroup.mem_bot] at hn₁_stab
              exact hn₁ hn₁_stab
          · rw [not_nontrivial_iff_subsingleton] at hnt_Nv
            have hfg0 : Group.FG N_v :=
              Group.fg_iff.mpr ⟨∅, eq_top_iff.mpr fun x _ ↦
                by rw [Subsingleton.elim x 1]; exact one_mem _, Set.finite_empty⟩
            have hr0 : Group.rank N_v = 0 := Group.rank_eq_zero N_v
            exact ⟨hfg0, by omega⟩
        obtain ⟨hfg_Nv, hlt_Nv⟩ := h_fg_and_lt
        have hfg_Dv : Group.FG D_v := by
          classical
          obtain ⟨S₀, hS₀⟩ := Group.exists_of_isMulFG N_v
          let _ : Fintype (D_v ⧸ N_v) := Fintype.ofFinite _
          let S_tot : Finset D_v :=
            S₀.image N_v.subtype ∪ (Finset.univ : Finset (D_v ⧸ N_v)).image Quotient.out
          refine Group.isMulFG_iff.mpr ⟨S_tot, eq_top_iff.mpr fun g _ ↦ ?_⟩
          let q : D_v ⧸ N_v := QuotientGroup.mk g
          have hrel : (Quotient.out q)⁻¹ * g ∈ N_v :=
            QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q))
          have hmem : g * (Quotient.out q)⁻¹ ∈ N_v := by
            have hconj := hNv_norm.conj_mem (n := (Quotient.out q)⁻¹ * g) hrel (Quotient.out q)
            rwa [← mul_assoc, mul_inv_cancel, one_mul] at hconj
          have h1 : (⟨g * (Quotient.out q)⁻¹, hmem⟩ : N_v) ∈ Subgroup.closure (S₀ : Set N_v) := by
            rw [hS₀]; trivial
          have h2 : g * (Quotient.out q)⁻¹ ∈ Subgroup.closure (S_tot : Set D_v) := by
            have hmap := Subgroup.map_mono (f := N_v.subtype)
              (show Subgroup.closure (S₀ : Set N_v) ≤ Subgroup.closure (S₀ : Set N_v) from le_rfl)
            rw [MonoidHom.map_closure] at hmap
            have hsub : N_v.subtype '' (S₀ : Set N_v) ⊆ (S_tot : Set D_v) := by
              intro x hx
              simp only [S_tot, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
              exact .inl hx
            refine Subgroup.closure_mono hsub ?_
            rw [← MonoidHom.map_closure]
            exact Subgroup.mem_map.mpr ⟨⟨g * (Quotient.out q)⁻¹, hmem⟩, h1, rfl⟩
          have h3 : Quotient.out q ∈ Subgroup.closure (S_tot : Set D_v) := by
            apply Subgroup.subset_closure
            rw [Finset.mem_coe, Finset.mem_union]
            exact .inr (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
          have hmul := Subgroup.mul_mem _ h2 h3
          rwa [inv_mul_cancel_right] at hmul
        exact ih (Group.rank N_v) hlt_Nv D_v N_v rfl
      let Γ_v : Δ.V → SerreGraph.{w, w} := fun v ↦ (h_vertex_ind v).choose
      let 𝒢_v : ∀ v : Δ.V, GraphOfGroups.{w, w, w, w} (Γ_v v) :=
        fun v ↦ (h_vertex_ind v).choose_spec.choose
      let T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree :=
        fun v ↦ (h_vertex_ind v).choose_spec.choose_spec.choose
      have hΓv_V_fin : ∀ v : Δ.V, Finite (Γ_v v).V :=
        fun v ↦ (h_vertex_ind v).choose_spec.choose_spec.choose_spec.1
      have hΓv_E_fin : ∀ v : Δ.V, Finite (Γ_v v).E :=
        fun v ↦ (h_vertex_ind v).choose_spec.choose_spec.choose_spec.2.1
      have h𝒢v_fin : ∀ (v : Δ.V) (u : (Γ_v v).V), Finite ((𝒢_v v).vertexGroup u) :=
        fun v ↦ (h_vertex_ind v).choose_spec.choose_spec.choose_spec.2.2.1
      let iso_v : ∀ v : Δ.V, 𝒟.vertexGroup v ≃* GraphOfGroups.π₁Tree (𝒢_v v) (T_v v).darts :=
        fun v ↦ (h_vertex_ind v).choose_spec.choose_spec.choose_spec.2.2.2.some
      obtain ⟨Γ, 𝒢, T, hΓV, hΓE, h𝒢V, ⟨ψ_blow⟩⟩ :=
        GraphOfGroups.exists_vertexBlowup_pi1Tree_mulEquiv 𝒟 T_Δ Γ_v 𝒢_v T_v iso_v
      exact ⟨Γ, 𝒢, T, hΓV, hΓE, h𝒢V, ⟨φ_G.symm.trans ψ_blow⟩⟩

end KarrassPietrowskiSolitar

section ModularGroupSL2Z

private def triangle320ToCoprod :
    TauCeti.TriangleGroup 3 2 0 →*
      Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) :=
  TauCeti.TriangleGroup.lift
    (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 3)))
    (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2)))
    ((Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2)) *
      Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 3)))⁻¹)
    (by
      rw [← map_pow, ← ofAdd_nsmul]
      have h3 : (3 : ℕ) • (1 : ZMod 3) = 0 := by decide
      rw [h3, ofAdd_zero, map_one])
    (by
      rw [← map_pow, ← ofAdd_nsmul]
      have h2 : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
      rw [h2, ofAdd_zero, map_one])
    (pow_zero _)
    (by rw [mul_assoc]; exact inv_mul_cancel _)

private def coprodToTriangle320 :
    Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) →*
      TauCeti.TriangleGroup 3 2 0 :=
  Monoid.Coprod.lift
    { toFun := fun a ↦ (TauCeti.TriangleGroup.x 3 2 0) ^ a.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hmod : (a.toAdd + b.toAdd).val = (a.toAdd.val + b.toAdd.val) % 3 :=
          ZMod.val_add a.toAdd b.toAdd
        have hdiv : a.toAdd.val + b.toAdd.val =
            3 * ((a.toAdd.val + b.toAdd.val) / 3) + (a.toAdd.val + b.toAdd.val) % 3 :=
          (Nat.div_add_mod _ 3).symm
        rw [toAdd_mul, hmod]
        conv_rhs => rw [← pow_add, hdiv, pow_add, pow_mul, TauCeti.TriangleGroup.x_pow,
          one_pow, one_mul] }
    { toFun := fun b ↦ (TauCeti.TriangleGroup.y 3 2 0) ^ b.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hmod : (a.toAdd + b.toAdd).val = (a.toAdd.val + b.toAdd.val) % 2 :=
          ZMod.val_add a.toAdd b.toAdd
        have hdiv : a.toAdd.val + b.toAdd.val =
            2 * ((a.toAdd.val + b.toAdd.val) / 2) + (a.toAdd.val + b.toAdd.val) % 2 :=
          (Nat.div_add_mod _ 2).symm
        rw [toAdd_mul, hmod]
        conv_rhs => rw [← pow_add, hdiv, pow_add, pow_mul, TauCeti.TriangleGroup.y_pow,
          one_pow, one_mul] }

private def triangle320EquivCoprod :
    TauCeti.TriangleGroup 3 2 0 ≃*
      Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) :=
  MonoidHom.toMulEquiv triangle320ToCoprod coprodToTriangle320
    (TauCeti.TriangleGroup.hom_ext 3 2 0
      (by
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, triangle320ToCoprod,
          coprodToTriangle320]
        rw [TauCeti.TriangleGroup.lift_x]
        simp [ZMod.val_one])
      (by
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, triangle320ToCoprod,
          coprodToTriangle320]
        rw [TauCeti.TriangleGroup.lift_y]
        simp [ZMod.val_one]))
    (Monoid.Coprod.hom_ext
      (MonoidHom.ext fun a ↦ by
        obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective a
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, triangle320ToCoprod,
          coprodToTriangle320, Monoid.Coprod.lift_apply_inl, MonoidHom.coe_mk, OneHom.coe_mk,
          toAdd_ofAdd, map_pow, TauCeti.TriangleGroup.lift_x]
        rw [← MonoidHom.map_pow, ← ofAdd_nsmul]
        congr 2
        fin_cases k <;> rfl)
      (MonoidHom.ext fun b ↦ by
        obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective b
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, triangle320ToCoprod,
          coprodToTriangle320, Monoid.Coprod.lift_apply_inr, MonoidHom.coe_mk, OneHom.coe_mk,
          toAdd_ofAdd, map_pow, TauCeti.TriangleGroup.lift_y]
        rw [← MonoidHom.map_pow, ← ofAdd_nsmul]
        congr 2
        fin_cases k <;> rfl))

private theorem sl2z_no_torsion_two_or_three_of_mod_five
    (A : SL(2, ℤ)) (hmod : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 5)) A = 1)
    {q : ℕ} (hq : q = 2 ∨ q = 3) (hpow : A ^ q = 1) : A = 1 := by
  by_contra hne
  have hdvd1 : ∀ i j : Fin 2,
      (5 : ℤ) ∣ ((A : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
    intro i j
    have hij := congrFun (congrFun (congrArg Subtype.val hmod) i) j
    simp only [Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.map_apply, eq_intCast,
      Matrix.SpecialLinearGroup.coe_one] at hij
    have h1ij : (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod 5) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j := by
      fin_cases i <;> fin_cases j <;> rfl
    have hcast0 : (((A : Matrix (Fin 2) (Fin 2) ℤ) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod 5) = 0 := by
      simp only [Int.cast_sub]
      rw [h1ij]
      exact sub_eq_zero.mpr hij
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hcast0
  let M : Matrix (Fin 2) (Fin 2) ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ) - 1
  have hM_ne : M ≠ 0 := fun h ↦ hne (Subtype.ext (sub_eq_zero.mp h))
  have hbound : ∀ k : ℕ, (∀ i j : Fin 2, (5 : ℤ) ^ k ∣ M i j) →
      k ≤ (|M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|).natAbs := by
    intro k hk
    have hsum_pos : 0 < |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| := by
      have h0 : 0 ≤ |M 0 0| := abs_nonneg _
      have h1 : 0 ≤ |M 0 1| := abs_nonneg _
      have h2 : 0 ≤ |M 1 0| := abs_nonneg _
      have h3 : 0 ≤ |M 1 1| := abs_nonneg _
      by_contra hle
      have hzero : |M 0 0| = 0 ∧ |M 0 1| = 0 ∧ |M 1 0| = 0 ∧ |M 1 1| = 0 := by omega
      apply hM_ne
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
    have hex_ne : ∃ i j : Fin 2, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hM_ne (Matrix.ext hall)
    obtain ⟨i₀, j₀, hij₀⟩ := hex_ne
    have hdvd_abs : ((5 : ℤ) ^ k).natAbs ∣ (M i₀ j₀).natAbs :=
      Int.natAbs_dvd_natAbs.mpr (hk i₀ j₀)
    have hle_nat : (5 : ℕ) ^ k ≤ (M i₀ j₀).natAbs := by
      simpa using Nat.le_of_dvd (Int.natAbs_pos.mpr hij₀) hdvd_abs
    have hlt_pow : k < (5 : ℕ) ^ k := Nat.lt_pow_self (by decide : 1 < 5)
    have hij_le : (M i₀ j₀).natAbs ≤ (|M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|).natAbs := by
      have hsum_nonneg : 0 ≤ |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| :=
        add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
          (abs_nonneg _)
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hsum_nonneg, Int.natCast_natAbs]
      have h0 : 0 ≤ |M 0 0| := abs_nonneg _
      have h1 : 0 ≤ |M 0 1| := abs_nonneg _
      have h2 : 0 ≤ |M 1 0| := abs_nonneg _
      have h3 : 0 ≤ |M 1 1| := abs_nonneg _
      have hcase : |M i₀ j₀| = |M 0 0| ∨ |M i₀ j₀| = |M 0 1| ∨
          |M i₀ j₀| = |M 1 0| ∨ |M i₀ j₀| = |M 1 1| := by
        fin_cases i₀ <;> fin_cases j₀ <;> simp
      omega
    omega
  let P : ℕ → Prop := fun k ↦ ∀ i j : Fin 2, (5 : ℤ) ^ k ∣ M i j
  have hP1 : P 1 := fun i j ↦ by simpa [M] using hdvd1 i j
  have hex_max : ∃ k : ℕ, P k ∧ ¬ P (k + 1) := by
    by_contra hnot
    push Not at hnot
    have hall : ∀ k : ℕ, P k := by
      intro k
      induction k with
      | zero => intro i j; simp
      | succ k ih => exact hnot k ih
    let B := (|M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|).natAbs + 1
    have := hbound B (hall B)
    omega
  obtain ⟨k, hPk, hnotPk1⟩ := hex_max
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ M i j / (5 : ℤ) ^ k
  have hM_eq : M = (5 : ℤ) ^ k • B := by
    ext i j
    simp only [B, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hPk i j)).symm
  have hA_mat : (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 + (5 : ℤ) ^ k • B := by
    dsimp [M] at hM_eq
    exact sub_eq_iff_eq_add'.mp hM_eq
  have hAq_mat : ((A ^ q : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [hpow, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.SpecialLinearGroup.coe_pow, hA_mat] at hAq_mat
  have hdvd_qB : ∀ i j : Fin 2, (5 : ℤ) ∣ (q : ℤ) * B i j := by
    rcases hq with rfl | rfl
    · have hexp : (1 + (5 : ℤ) ^ k • B) ^ 2 =
          1 + (5 : ℤ) ^ k • ((2 : ℤ) • B + (5 : ℤ) ^ k • (B ^ 2)) := by
        simp only [sq, mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
          smul_add]
        rw [show (2 : ℤ) • B = B + B by
          rw [show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul]]
        simp only [smul_add, smul_smul]
        abel
      rw [hexp] at hAq_mat
      have h0 : (5 : ℤ) ^ k • ((2 : ℤ) • B + (5 : ℤ) ^ k • (B ^ 2)) = 0 := by
        have hsub := congrArg (· - 1) hAq_mat
        rwa [add_sub_cancel_left, sub_self] at hsub
      have h5k_ne : (5 : ℤ) ^ k ≠ 0 := by positivity
      intro i j
      have hij := congrFun (congrFun h0 i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] at hij
      have hzero_ij : (2 : ℤ) * B i j + (5 : ℤ) ^ k * (B ^ 2) i j = 0 :=
        (mul_eq_zero.mp hij).resolve_left h5k_ne
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact absurd hP1 hnotPk1
      · refine ⟨-(5 : ℤ) ^ (k - 1) * (B ^ 2) i j, ?_⟩
        have h5k : (5 : ℤ) ^ k = 5 * (5 : ℤ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
        calc
          (2 : ℤ) * B i j =
              ((2 : ℤ) * B i j + (5 : ℤ) ^ k * (B ^ 2) i j) -
                5 * ((5 : ℤ) ^ (k - 1) * (B ^ 2) i j) := by
            rw [h5k]; ring
          _ = 5 * (-(5 : ℤ) ^ (k - 1) * (B ^ 2) i j) := by
            rw [hzero_ij]; ring
    · have hexp : (1 + (5 : ℤ) ^ k • B) ^ 3 =
          1 + (5 : ℤ) ^ k •
            ((3 : ℤ) • B + (5 : ℤ) ^ k • ((3 : ℤ) • (B ^ 2) + (5 : ℤ) ^ k • (B ^ 3))) := by
        simp only [pow_three, pow_two, mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul,
          Matrix.mul_smul, smul_add]
        rw [show (3 : ℤ) • B = B + B + B by
            rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul],
          show (3 : ℤ) • (B * B) = B * B + B * B + B * B by
            rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
        simp only [smul_add, smul_smul]
        abel
      rw [hexp] at hAq_mat
      have h0 : (5 : ℤ) ^ k •
          ((3 : ℤ) • B + (5 : ℤ) ^ k • ((3 : ℤ) • (B ^ 2) + (5 : ℤ) ^ k • (B ^ 3))) = 0 := by
        have hsub := congrArg (· - 1) hAq_mat
        rwa [add_sub_cancel_left, sub_self] at hsub
      have h5k_ne : (5 : ℤ) ^ k ≠ 0 := by positivity
      intro i j
      have hij := congrFun (congrFun h0 i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] at hij
      have hzero_ij :
          (3 : ℤ) * B i j + (5 : ℤ) ^ k * ((3 : ℤ) * (B ^ 2) i j + (5 : ℤ) ^ k * (B ^ 3) i j) =
            0 :=
        (mul_eq_zero.mp hij).resolve_left h5k_ne
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact absurd hP1 hnotPk1
      · refine ⟨-(5 : ℤ) ^ (k - 1) * ((3 : ℤ) * (B ^ 2) i j + (5 : ℤ) ^ k * (B ^ 3) i j), ?_⟩
        have h5k : (5 : ℤ) ^ k = 5 * (5 : ℤ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
        calc
          (3 : ℤ) * B i j =
              ((3 : ℤ) * B i j +
                (5 : ℤ) ^ k * ((3 : ℤ) * (B ^ 2) i j + (5 : ℤ) ^ k * (B ^ 3) i j)) -
                5 * ((5 : ℤ) ^ (k - 1) * ((3 : ℤ) * (B ^ 2) i j + (5 : ℤ) ^ k * (B ^ 3) i j)) := by
            rw [h5k]; ring
          _ = 5 * (-(5 : ℤ) ^ (k - 1) * ((3 : ℤ) * (B ^ 2) i j + (5 : ℤ) ^ k * (B ^ 3) i j)) := by
            rw [hzero_ij]; ring
  apply hnotPk1
  intro i j
  have h5B : (5 : ℤ) ∣ B i j := by
    have hd := hdvd_qB i j
    rcases hq with rfl | rfl
    · omega
    · change (5 : ℤ) ∣ 3 * B i j at hd
      omega
  rw [hM_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, pow_succ]
  exact mul_dvd_mul_left ((5 : ℤ) ^ k) h5B

/-- **Virtual Freeness and Finite Presentation of `SL(2, ℤ)`**: the integral modular group
`SL(2, ℤ)` is finitely generated, finitely presented, and virtually free, yet contains elements of
finite order (`ModularGroup.S` of order `4`) and is not a free group. -/
theorem isVirtuallyFree_sl2z :
    Group.FG SL(2, ℤ) ∧ Group.IsFinitelyPresented SL(2, ℤ) ∧
      Group.IsVirtuallyFree SL(2, ℤ) ∧ ¬ IsFreeGroup SL(2, ℤ) := by
  have hfg : Group.FG SL(2, ℤ) :=
    Group.fg_iff.mpr ⟨{ModularGroup.S, ModularGroup.T * ModularGroup.S},
      TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S, by simp⟩
  have hnot_free : ¬ IsFreeGroup SL(2, ℤ) := by
    intro hfree
    let eFree := (IsFreeGroup.basis SL(2, ℤ)).repr
    have hS_fin : IsOfFinOrder (eFree (ModularGroup.S : SL(2, ℤ))) :=
      eFree.toMonoidHom.isOfFinOrder
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, TauCeti.ModularGroup.S_pow_four⟩)
    have hS1 : (ModularGroup.S : SL(2, ℤ)) = 1 :=
      eFree.injective ((eq_one_of_isMulTorsionFree hS_fin).trans (map_one _).symm)
    have hS2 : (ModularGroup.S : SL(2, ℤ)) ^ 2 = -1 := TauCeti.ModularGroup.S_sq
    rw [hS1, one_pow] at hS2
    have h00 := congrFun (congrFun (congrArg Subtype.val hS2) 0) 0
    simp at h00
  let mod5 : SL(2, ℤ) →* SL(2, ZMod 5) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 5))
  let Γ5 : Subgroup SL(2, ℤ) := mod5.ker
  have hΓ5_fin : Γ5.FiniteIndex := Subgroup.finiteIndex_ker mod5
  let π : SL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.mk' (Subgroup.center SL(2, ℤ))
  let ψ : SL(2, ℤ) →* Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) :=
    triangle320EquivCoprod.toMonoidHom.comp
      (TauCeti.ModularGroup.triangleGroupEquiv.symm.toMonoidHom.comp π)
  let ψ5 : Γ5 →* Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) :=
    ψ.comp Γ5.subtype
  have hψ5_inj : Function.Injective ψ5 := by
    refine (injective_iff_map_eq_one ψ5).mpr fun A hA ↦ ?_
    dsimp [ψ5, ψ] at hA
    have htri1 : TauCeti.ModularGroup.triangleGroupEquiv.symm (π A.1) = 1 :=
      triangle320EquivCoprod.injective (hA.trans (map_one triangle320EquivCoprod).symm)
    have hπA : π A.1 = 1 :=
      TauCeti.ModularGroup.triangleGroupEquiv.symm.injective
        (htri1.trans (map_one TauCeti.ModularGroup.triangleGroupEquiv.symm).symm)
    have hcent : A.1 ∈ Subgroup.center SL(2, ℤ) :=
      (QuotientGroup.eq_one_iff A.1).mp hπA
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hcent with h1 | hm1
    · exact Subtype.ext h1
    · exfalso
      have hker : mod5 A.1 = 1 := A.2
      rw [hm1] at hker
      have h00 := congrFun (congrFun (congrArg Subtype.val hker) 0) 0
      simp only [mod5, Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.map_apply, eq_intCast,
        Matrix.SpecialLinearGroup.coe_one] at h00
      exact absurd h00 (by decide)
  have hΓ5_tf : IsMulTorsionFree Γ5 := by
    refine IsMulTorsionFree.of_not_isOfFinOrder fun A hne hfin ↦ ?_
    have hψ_fin : IsOfFinOrder (ψ A.1) := ψ.isOfFinOrder (Submonoid.isOfFinOrder_coe.mpr hfin)
    let fam : Bool → Type := fun b ↦
      cond b (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
    let eBool := Group.coprodEquivCoprodIBool (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2))
    let T₀ := SerreGraph.spanningTreeOfIsTree (Monoid.CoprodI.starSerreGraph_isTree Bool)
    let eTree := (Monoid.CoprodI.starπ₁TreeEquivCoprodI fam).symm
    have htree_fin : IsOfFinOrder (eTree (eBool (ψ A.1))) :=
      (eTree.toMonoidHom.comp eBool.toMonoidHom).isOfFinOrder hψ_fin
    obtain ⟨v, g, _, hconj⟩ := (GraphOfGroups.π₁Tree.isOfFinOrder_iff T₀).mp htree_fin
    have hconj' : IsConj ((GraphOfGroups.π₁Tree.of Set.univ v) g) (eTree (eBool (ψ A.1))) :=
      hconj
    have hconj_cop :
        IsConj ((Monoid.CoprodI.starπ₁TreeEquivCoprodI fam)
          (GraphOfGroups.π₁Tree.of Set.univ v g)) (eBool (ψ A.1)) := by
      obtain ⟨c, hc⟩ := hconj'
      refine ⟨Units.map (Monoid.CoprodI.starπ₁TreeEquivCoprodI fam).toMonoidHom c, ?_⟩
      simpa only [Units.coe_map, MulEquiv.coe_toMonoidHom, eTree, MulEquiv.apply_symm_apply]
        using hc.map (Monoid.CoprodI.starπ₁TreeEquivCoprodI fam).toMonoidHom
    have hof6_cop :
        ((Monoid.CoprodI.starπ₁TreeEquivCoprodI fam)
          (GraphOfGroups.π₁Tree.of Set.univ v g)) ^ 6 = 1 :=
      Option.rec (motive := fun w : (Monoid.CoprodI.starSerreGraph Bool).V ↦
        ∀ u : (Monoid.CoprodI.starGraphOfGroups fam).vertexGroup w,
          ((Monoid.CoprodI.starπ₁TreeEquivCoprodI fam)
            (GraphOfGroups.π₁Tree.of Set.univ w u)) ^ 6 = 1)
        (fun u ↦ by
          have h0 : (Monoid.CoprodI.starπ₁TreeEquivCoprodI fam)
              (GraphOfGroups.π₁Tree.of Set.univ
                (none : (Monoid.CoprodI.starSerreGraph Bool).V) u) = 1 :=
            Monoid.CoprodI.starπ₁TreeEquivCoprodI_of_none fam u
          rw [h0, one_pow])
        (fun b u ↦ by
          have hs : (Monoid.CoprodI.starπ₁TreeEquivCoprodI fam)
              (GraphOfGroups.π₁Tree.of Set.univ
                (some b : (Monoid.CoprodI.starSerreGraph Bool).V) u) =
              Monoid.CoprodI.of (M := fam) (i := b) u :=
            Monoid.CoprodI.starπ₁TreeEquivCoprodI_of_some fam b u
          rw [hs]
          cases b
          · let u₀ : Multiplicative (ZMod 3) := u
            change (Monoid.CoprodI.of (M := fam) (i := false) u₀) ^ (6 : ℕ) = 1
            rw [← map_pow]
            obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective u₀
            have h1 : (Multiplicative.ofAdd k) ^ (6 : ℕ) = 1 := by
              rw [← ofAdd_nsmul]
              congr 1
              fin_cases k <;> rfl
            rw [h1, map_one]
          · let u₀ : Multiplicative (ZMod 2) := u
            change (Monoid.CoprodI.of (M := fam) (i := true) u₀) ^ (6 : ℕ) = 1
            rw [← map_pow]
            obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective u₀
            have h1 : (Multiplicative.ofAdd k) ^ (6 : ℕ) = 1 := by
              rw [← ofAdd_nsmul]
              congr 1
              fin_cases k <;> rfl
            rw [h1, map_one])
        v g
    have hψ6 : (ψ A.1) ^ 6 = 1 := by
      obtain ⟨w, hw⟩ := isConj_iff.mp hconj_cop
      have hw6 : (w * (Monoid.CoprodI.starπ₁TreeEquivCoprodI fam)
          (GraphOfGroups.π₁Tree.of Set.univ v g) * w⁻¹) ^ 6 = 1 := by
        rw [conj_pow, hof6_cop, mul_one, mul_inv_cancel]
      exact eBool.injective
        (by rw [map_pow]; exact (congrArg (· ^ 6) hw.symm).trans (hw6.trans (map_one eBool).symm))
    have hA6 : A ^ 6 = 1 := hψ5_inj (by rw [map_pow, map_one]; exact hψ6)
    have hA6_val : A.1 ^ 6 = 1 := congrArg Subtype.val hA6
    have hA3_sq : (A.1 ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact hA6_val
    have hA3_mod : mod5 (A.1 ^ 3) = 1 := by rw [map_pow, A.2, one_pow]
    have hA3_1 : A.1 ^ 3 = 1 :=
      sl2z_no_torsion_two_or_three_of_mod_five (A.1 ^ 3) hA3_mod (.inl rfl) hA3_sq
    have hA_1 : A.1 = 1 := sl2z_no_torsion_two_or_three_of_mod_five A.1 A.2 (.inr rfl) hA3_1
    exact hne (Subtype.ext hA_1)
  let H_img : Subgroup (Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2))) :=
    ψ5.range
  let eΓ5_H : Γ5 ≃* H_img := MulEquiv.ofBijective ψ5.rangeRestrict
    ⟨fun a b h ↦ hψ5_inj (congrArg Subtype.val h), ψ5.rangeRestrict_surjective⟩
  have hH_tf : IsMulTorsionFree H_img :=
    IsMulTorsionFree.of_not_isOfFinOrder fun x hne hfin ↦
      hne (eΓ5_H.apply_symm_apply x ▸
        (congrArg eΓ5_H
          (eq_one_of_isMulTorsionFree (eΓ5_H.symm.toMonoidHom.isOfFinOrder hfin))).trans
          (map_one _))
  let fam : Bool → Type := fun b ↦
    cond b (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
  let eBool := Group.coprodEquivCoprodIBool (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2))
  let H_cop : Subgroup (Monoid.CoprodI fam) := H_img.map eBool.toMonoidHom
  obtain ⟨J, K, B, hK_spec, ⟨hKurosh⟩⟩ := Monoid.CoprodI.exists_kurosh_decomposition fam H_cop
  have hK_sub : ∀ j : J, Subsingleton (K j) := by
    intro j
    obtain ⟨i, g, hKj⟩ := hK_spec j
    refine ⟨fun a b ↦ ?_⟩
    have ha_map : H_cop.subtype a ∈ (K j).map H_cop.subtype := ⟨a, a.2, rfl⟩
    have hb_map : H_cop.subtype b ∈ (K j).map H_cop.subtype := ⟨b, b.2, rfl⟩
    rw [hKj, Subgroup.mem_inf] at ha_map hb_map
    have hfin_fam : Finite (fam i) := by
      cases i
      · exact inferInstanceAs (Finite (Multiplicative (ZMod 3)))
      · exact inferInstanceAs (Finite (Multiplicative (ZMod 2)))
    have hfin_a : IsOfFinOrder (H_cop.subtype a) := by
      obtain ⟨_, ⟨k, rfl⟩, hu_eq⟩ := ha_map.2
      rw [← hu_eq]
      exact (MulAut.conj g).toMonoidHom.isOfFinOrder
        ((Monoid.CoprodI.of (M := fam) (i := i)).isOfFinOrder (isOfFinOrder_of_finite k))
    have hfin_b : IsOfFinOrder (H_cop.subtype b) := by
      obtain ⟨_, ⟨k, rfl⟩, hu_eq⟩ := hb_map.2
      rw [← hu_eq]
      exact (MulAut.conj g).toMonoidHom.isOfFinOrder
        ((Monoid.CoprodI.of (M := fam) (i := i)).isOfFinOrder (isOfFinOrder_of_finite k))
    have ha_mem_H : eBool.symm (H_cop.subtype a) ∈ H_img := by
      obtain ⟨y, hy, hy_eq⟩ := ha_map.1
      have : eBool.symm (H_cop.subtype a) = y :=
        eBool.injective ((eBool.apply_symm_apply _).trans hy_eq.symm)
      rwa [this]
    have hb_mem_H : eBool.symm (H_cop.subtype b) ∈ H_img := by
      obtain ⟨y, hy, hy_eq⟩ := hb_map.1
      have : eBool.symm (H_cop.subtype b) = y :=
        eBool.injective ((eBool.apply_symm_apply _).trans hy_eq.symm)
      rwa [this]
    have ha1_sub : (⟨eBool.symm (H_cop.subtype a), ha_mem_H⟩ : H_img) = 1 :=
      eq_one_of_isMulTorsionFree
        (Submonoid.isOfFinOrder_coe.mp (eBool.symm.toMonoidHom.isOfFinOrder hfin_a))
    have hb1_sub : (⟨eBool.symm (H_cop.subtype b), hb_mem_H⟩ : H_img) = 1 :=
      eq_one_of_isMulTorsionFree
        (Submonoid.isOfFinOrder_coe.mp (eBool.symm.toMonoidHom.isOfFinOrder hfin_b))
    have ha1 : eBool.symm (H_cop.subtype a) = 1 := congrArg Subtype.val ha1_sub
    have hb1 : eBool.symm (H_cop.subtype b) = 1 := congrArg Subtype.val hb1_sub
    have ha_eq : H_cop.subtype a = 1 := eBool.symm.injective (ha1.trans (map_one _).symm)
    have hb_eq : H_cop.subtype b = 1 := eBool.symm.injective (hb1.trans (map_one _).symm)
    exact Subtype.ext (Subtype.ext (ha_eq.trans hb_eq.symm))
  have hCopK_sub : Subsingleton (Monoid.CoprodI fun j : J ↦ ↥(K j)) := by
    refine ⟨fun x y ↦ ?_⟩
    have hx1 : ∀ z : Monoid.CoprodI fun j : J ↦ ↥(K j), z = 1 := by
      intro z
      induction z using Monoid.CoprodI.induction_on with
      | one => rfl
      | of j k =>
        have := hK_sub j
        rw [Subsingleton.elim k 1, map_one]
      | mul _ _ hx hy => rw [hx, hy, mul_one]
    exact (hx1 x).trans (hx1 y).symm
  let toFreeB : Monoid.Coprod (Monoid.CoprodI fun j : J ↦ ↥(K j)) (FreeGroup B) ≃* FreeGroup B :=
    MonoidHom.toMulEquiv
      (Monoid.Coprod.lift 1 (MonoidHom.id _))
      Monoid.Coprod.inr
      (Monoid.Coprod.hom_ext
        (MonoidHom.ext fun z ↦ by rw [Subsingleton.elim z 1, map_one, map_one])
        (MonoidHom.ext fun _ ↦ rfl))
      (MonoidHom.ext fun _ ↦ rfl)
  let eH_Hcop : H_img ≃* H_cop :=
    { toFun := fun x ↦ ⟨eBool x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨eBool.symm y.1, by
        obtain ⟨x, hx, heq⟩ := y.2
        have hx' : x = eBool.symm y.1 := eBool.injective (heq.trans (eBool.apply_symm_apply _).symm)
        rwa [← hx']⟩
      left_inv := fun x ↦ Subtype.ext (eBool.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eBool.apply_symm_apply y.1)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul eBool x₁.1 x₂.1) }
  have hΓ5_free : IsFreeGroup Γ5 :=
    (FreeGroupBasis.ofRepr (eΓ5_H.trans (eH_Hcop.trans (hKurosh.trans toFreeB)))).isFreeGroup
  have hvfree : Group.IsVirtuallyFree SL(2, ℤ) := ⟨Γ5, hΓ5_fin, hΓ5_free⟩
  obtain ⟨Γ, 𝒢, T, _, _, _, ⟨e_gog⟩⟩ :=
    exists_finite_graphOfGroups_pi1Tree_mulEquiv_of_fg_isVirtuallyFree SL(2, ℤ)
  obtain ⟨hfp_gog, _, _⟩ := GraphOfGroups.pi1Tree_fg_and_isVirtuallyFree_of_finite 𝒢 T
  exact ⟨hfg, Group.IsFinitelyPresented.equiv e_gog.symm, hvfree, hnot_free⟩

end ModularGroupSL2Z

end Group
end
