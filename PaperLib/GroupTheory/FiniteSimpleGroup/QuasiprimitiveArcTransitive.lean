module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ArcTransitiveGraph
public import PaperLib.GroupTheory.FiniteSimpleGroup.QuasiprimitiveArcTransitive.Basic
public import PaperLib.Meta.Megatheorem

import PaperLib.GroupTheory.FiniteSimpleGroup.ThompsonWielandt
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerTwoArc
import PaperLib.GroupTheory.FiniteSimpleGroup.ZStarTheorem

/-!
# Quasiprimitive $2$-Arc-Transitive Graphs and Local Stabilizer Megatheorems

Re-exports the (under standard Lean axioms) classification, non-bipartite reduction, Sabidussi
Cayley
graph
realization, local neighborhood action, and edge kernel API from
`QuasiprimitiveArcTransitive.Basic`, and establishes the canonical Praeger (1993) and
Thompson–Wielandt–Weiss (1979) megatheorems with `@[megatheorem_corollary]` consequences and
(under standard Lean axioms) base-case and hypothesis-sharpness witnesses.

## Main declarations

- Re-exported from `QuasiprimitiveArcTransitive.Basic`: `Subgroup.coordFactorHom`,
  `Subgroup.coordFactorSubgroup`, `SimpleGraph.QuasiprimitiveArcType`,
  `SimpleGraph.HasQuasiprimitiveArcType`, `SimpleGraph.isPreprimitive_of_isHolomorphAffine`,
  `SimpleGraph.eq_of_hasQuasiprimitiveArcType`,
  `SimpleGraph.not_isBipartite_of_isQuasiPreprimitive`,
  `SimpleGraph.exists_normalQuotient_isQuasiPreprimitive_of_not_isBipartite`,
  `SimpleGraph.mulCayleyIsoOfRegular`, `SimpleGraph.localNeighborPermHom`,
  `SimpleGraph.localNeighborGroup`, `SimpleGraph.isMultiplyPretransitive_two_localNeighborGroup`,
  `SimpleGraph.edgePointwiseKernel`, `SimpleGraph.PraegerQuasiprimitiveTwoArcStatement`,
  `SimpleGraph.WeissTwoArcEdgeKernelStatement`.
- Megatheorems & corollaries: `PaperLib.SimpleGraph.praeger_quasiprimitive_twoArc`,
  `PaperLib.SimpleGraph.weiss_twoArc_edgeKernel`,
  `PaperLib.SimpleGraph.praegerQuasiprimitiveTwoArcStatement`,
  `PaperLib.SimpleGraph.existsUnique_hasQuasiprimitiveArcType_of_twoArc`,
  `PaperLib.SimpleGraph.exists_normalQuotient_hasQuasiprimitiveArcType_of_not_isBipartite`,
  `PaperLib.SimpleGraph.weissTwoArcEdgeKernelStatement`,
  `PaperLib.SimpleGraph.isNilpotent_edgePointwiseKernel`,
  `PaperLib.SimpleGraph.isSolvable_edgePointwiseKernel`.
- Base cases & sharpness: `PaperLib.SimpleGraph.permMulEquivCompleteGraphAut`,
  `PaperLib.SimpleGraph.praeger_baseCase_completeGraph_fin_five`,
  `PaperLib.SimpleGraph.praeger_baseCase_completeGraph_zmod_three`,
  `PaperLib.SimpleGraph.praeger_sharpness_cycleGraph_four`,
  `PaperLib.SimpleGraph.weiss_baseCase_completeGraph_fin_four`,
  `PaperLib.SimpleGraph.weiss_baseCase_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.disjointCompleteGraphFinFour`,
  `PaperLib.SimpleGraph.weiss_sharpness_disjoint_completeGraph_fin_four`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Canonical Praeger and Thompson–Wielandt–Weiss megatheorems and corollaries -/

/-- **Praeger's Quasiprimitive $2$-Arc-Transitive Classification** (Praeger 1993, *J. London Math.
Soc.* (2) **47**, 227–239): if $\Gamma$ is a finite connected simple graph on $|V| \ge 3$ vertices
that is $(G, 2)$-arc-transitive with $G \le (\Gamma \simeq_g \Gamma)$ acting quasiprimitively on
$V$, then $(G, V)$ belongs to one of the four O'Nan–Scott quasiprimitive types $\mathrm{HA}$,
$\mathrm{AS}$, $\mathrm{TW}$, or $\mathrm{PA}$. -/
theorem praeger_quasiprimitive_twoArc.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    {G : Subgroup (Γ ≃g Γ)} (hconn : Γ.Connected) (hcard : 3 ≤ Nat.card V)
    (h2 : Γ.IsGroupSArcTransitive G 2) [MulAction.IsQuasiPreprimitive G V] :
    ∃ t : QuasiprimitiveArcType, HasQuasiprimitiveArcType t G V := by
  have _ : Nonempty V := Finite.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcoord : ∀ {N : Subgroup G} {ℓ : ℕ} {T : Subgroup G} (e : N ≃* (Fin ℓ → T))
      (i : Fin ℓ), PraegerSocle.coordSubgroup e i = Subgroup.coordFactorSubgroup e i :=
    fun _ _ ↦ Subgroup.ext fun _ ↦ Iff.rfl
  rcases PraegerSocle.praeger_four_way_of_no_isolatedInvolution hconn hcard v₀
      (localNeighborPermHom Γ G v₀) (fun _ _ ↦ rfl)
      (isMultiplyPretransitive_two_localNeighborGroup h2 v₀)
      (fun T _ _ _ ↦ PraegerSocle.not_hasIsolatedInvolution_of_isNonabelianSimple T) with
    hHA | hAS | hTW | hPA
  · exact ⟨.holomorphAffine, hHA⟩
  · exact ⟨.almostSimple, hAS⟩
  · simp_rw [hcoord] at hTW
    exact ⟨.twistedWreath, hTW⟩
  · simp_rw [hcoord] at hPA
    exact ⟨.productAction, hPA⟩

/-- **Thompson–Wielandt–Weiss Edge-Kernel Theorem** (Thompson 1970, Wielandt 1971, Weiss 1979,
*Nagoya Math. J.* **74**, 1–21): in any finite connected $d$-regular ($d \ge 3$)
$(G, 2)$-arc-transitive simple graph $\Gamma$, for every edge $v \sim w$, the edge pointwise kernel
$G_v^{[1]} \cap G_w^{[1]}$ is a $p$-group for some prime $p$. -/
theorem weiss_twoArc_edgeKernel.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d : ℕ} (hconn : Γ.Connected) (hd : 3 ≤ d)
    (hreg : Γ.IsRegularOfDegree d) (h2 : Γ.IsGroupSArcTransitive G 2) {v w : V}
    (hadj : Γ.Adj v w) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p (edgePointwiseKernel Γ G v w) := by
  have : Finite (Γ ≃g Γ) :=
    Finite.of_injective (fun f : Γ ≃g Γ ↦ (f : V → V)) DFunLike.coe_injective
  have : Finite G := Subtype.finite
  let G₁ : Subgroup G := MulAction.stabilizer G v
  let G₂ : Subgroup G := MulAction.stabilizer G w
  let N₁ : Subgroup G := fixingSubgroup G (insert v (Γ.neighborSet v))
  let N₂ : Subgroup G := fixingSubgroup G (insert w (Γ.neighborSet w))
  have hN₁_le : N₁ ≤ G₁ ⊓ G₂ := fun _ hg ↦ by
    rw [mem_fixingSubgroup_iff] at hg
    exact ⟨hg v (Set.mem_insert v _), hg w (Set.mem_insert_of_mem v hadj)⟩
  have hN₂_le : N₂ ≤ G₁ ⊓ G₂ := fun _ hg ↦ by
    rw [mem_fixingSubgroup_iff] at hg
    exact ⟨hg v (Set.mem_insert_of_mem w hadj.symm), hg w (Set.mem_insert w _)⟩
  have hN_norm : ∀ z : V, MulAction.stabilizer G z ≤
      Subgroup.normalizer
        ((fixingSubgroup G (insert z (Γ.neighborSet z)) : Subgroup G) : Set G) := fun z ↦ by
    have hle : fixingSubgroup G (insert z (Γ.neighborSet z)) ≤ MulAction.stabilizer G z :=
      fun _ hg ↦ by rw [mem_fixingSubgroup_iff] at hg; exact hg z (Set.mem_insert z _)
    rw [← Subgroup.normal_subgroupOf_iff_le_normalizer hle, ← ker_localNeighborPermHom Γ G z]
    exact MonoidHom.normal_ker _
  have h1 : Γ.IsGroupSArcTransitive G 1 := h2.mono (by omega) (by omega)
  have harc1 : ∀ {a₁ b₁ a₂ b₂ : V}, Γ.Adj a₁ b₁ → Γ.Adj a₂ b₂ →
      ∃ x : G, x • a₁ = a₂ ∧ x • b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h₁ h₂'
    let mk1 {a b : V} (hab : Γ.Adj a b) : Γ.SArc 1 :=
      SArc.mk (fun i ↦ if (i : ℕ) = 0 then a else b)
        ⟨fun i ↦ match i with | ⟨0, _⟩ => hab, fun _ _ hij ↦ by omega⟩
    obtain ⟨x, hx⟩ := h1.2.2.2.exists_smul_eq (mk1 h₁) (mk1 h₂')
    exact ⟨x, DFunLike.congr_fun hx 0, DFunLike.congr_fun hx 1⟩
  obtain ⟨g, hgv, hgw⟩ := harc1 hadj hadj.symm
  have hN₂_max : ∀ M : Subgroup G, M ≤ G₁ ⊓ G₂ →
      G₂ ≤ Subgroup.normalizer (M : Set G) → M ≤ N₂ := by
    intro M hMB hMnorm m hm
    rw [mem_fixingSubgroup_iff]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | huw
    · exact (hMB hm).2
    · obtain ⟨b, hbw, hbv⟩ := harc1 hadj.symm huw
      have hm' : b⁻¹ * m * b ∈ M := by
        have := (Subgroup.le_normalizer_iff.mp hMnorm) b⁻¹ (G₂.inv_mem hbw) m hm
        rwa [inv_inv] at this
      have hvfix : (b⁻¹ * m * b) • v = v := (hMB hm').1
      calc m • u = m • (b • v) := by rw [hbv]
        _ = b • ((b⁻¹ * m * b) • v) := by simp only [mul_smul, smul_inv_smul]
        _ = b • v := by rw [hvfix]
        _ = u := hbv
  have hB₂_coat : IsCoatom ((G₁ ⊓ G₂).subgroupOf G₂) := by
    have h2w := isMultiplyPretransitive_two_localNeighborGroup h2 w
    have : MulAction.IsPreprimitive (localNeighborGroup Γ G w) (Γ.neighborSet w) :=
      MulAction.isPreprimitive_of_is_two_pretransitive h2w
    have : Nontrivial (Γ.neighborSet w) := by
      have hcard : 1 < (Γ.neighborFinset w).card := by
        rw [Γ.card_neighborFinset_eq_degree, hreg w]
        omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hcard
      exact ⟨⟨⟨u₁, (Γ.mem_neighborFinset w u₁).mp hu₁⟩,
        ⟨u₂, (Γ.mem_neighborFinset w u₂).mp hu₂⟩, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
    let v₀ : Γ.neighborSet w := ⟨v, hadj.symm⟩
    have hcoatH : IsCoatom (MulAction.stabilizer (localNeighborGroup Γ G w) v₀) :=
      MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive
        (localNeighborGroup Γ G w) v₀
    let π : G₂ →* localNeighborGroup Γ G w := (localNeighborPermHom Γ G w).rangeRestrict
    have hπ_surj : Function.Surjective π := (localNeighborPermHom Γ G w).rangeRestrict_surjective
    have hcomap : (MulAction.stabilizer (localNeighborGroup Γ G w) v₀).comap π =
        (G₁ ⊓ G₂).subgroupOf G₂ := by
      ext x
      simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf,
        Subgroup.mem_inf, Subtype.ext_iff, v₀]
      change (localNeighborPermHom Γ G w x ⟨v, hadj.symm⟩ : V) = v ↔ _
      rw [coe_localNeighborPermHom_apply]
      exact ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩
    rw [← hcomap]
    refine ⟨fun htop ↦ hcoatH.1 (eq_top_iff.mpr fun y _ ↦ ?_), fun M hlt ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hπ_surj y
      have hx : x ∈ (MulAction.stabilizer (localNeighborGroup Γ G w) v₀).comap π :=
        htop ▸ Subgroup.mem_top x
      exact hx
    · have hS_lt : MulAction.stabilizer (localNeighborGroup Γ G w) v₀ < M.map π := by
        refine lt_of_le_of_ne (fun y hy ↦ ?_) fun hEq ↦ hlt.ne (le_antisymm hlt.le fun m hm ↦ ?_)
        · obtain ⟨x, rfl⟩ := hπ_surj y
          exact ⟨x, hlt.le hy, rfl⟩
        · exact hEq ▸ ⟨m, hm, rfl⟩
      have hmap_top : M.map π = ⊤ := hcoatH.2 _ hS_lt
      refine eq_top_iff.mpr fun x _ ↦ ?_
      obtain ⟨m, hm, hmx⟩ := (hmap_top ▸ Subgroup.mem_top (π x) : π x ∈ M.map π)
      have hker : m⁻¹ * x ∈ (MulAction.stabilizer (localNeighborGroup Γ G w) v₀).comap π := by
        rw [Subgroup.mem_comap, map_mul, map_inv, hmx, inv_mul_cancel]
        exact Subgroup.one_mem _
      have hmul := M.mul_mem hm (hlt.le hker)
      rwa [mul_inv_cancel_left] at hmul
  have hg_G : G₁.map (MulAut.conj g).toMonoidHom = G₂ := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      change (g * a * g⁻¹) • w = w
      have hav : a • v = v := ha
      rw [← hgv, mul_smul, mul_smul, inv_smul_smul, hav]
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, by group⟩
      change (g⁻¹ * x * g) • v = v
      have hxw : x • w = w := hx
      rw [mul_smul, mul_smul, hgv, hxw, inv_smul_eq_iff, hgv]
  have hconj_N : ∀ a : V,
      (fixingSubgroup G (insert a (Γ.neighborSet a))).map (MulAut.conj g).toMonoidHom =
        fixingSubgroup G (insert (g • a) (Γ.neighborSet (g • a))) := fun a ↦ by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩ y hy
      have hy' : g⁻¹ • y ∈ insert a (Γ.neighborSet a) := by
        rcases Set.mem_insert_iff.mp hy with rfl | hadjy
        · exact Set.mem_insert_iff.mpr (Or.inl (inv_smul_smul g a))
        · refine Set.mem_insert_of_mem a ?_
          have hrel := g.1.symm.map_rel_iff.mpr hadjy
          change Γ.Adj (g⁻¹ • (g • a)) (g⁻¹ • y) at hrel
          rwa [inv_smul_smul] at hrel
      rw [mul_smul, mul_smul, hh _ hy', smul_inv_smul]
    · intro hx
      refine ⟨g⁻¹ * x * g, fun u hu ↦ ?_, by group⟩
      have hu' : g • u ∈ insert (g • a) (Γ.neighborSet (g • a)) := by
        rcases Set.mem_insert_iff.mp hu with rfl | hadju
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (g.1.map_rel_iff.mpr hadju)
      rw [mul_smul, mul_smul, hx _ hu', inv_smul_smul]
  have hg_K : (N₁ ⊓ N₂).map (MulAut.conj g).toMonoidHom = N₁ ⊓ N₂ := by
    have h12 : N₁.map (MulAut.conj g).toMonoidHom = N₂ := by
      simpa only [N₁, N₂, hgv] using hconj_N v
    have h21 : N₂.map (MulAut.conj g).toMonoidHom = N₁ := by
      simpa only [N₁, N₂, hgw] using hconj_N w
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.mem_inf]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      exact ⟨h21 ▸ ⟨a, ha2, rfl⟩, h12 ▸ ⟨a, ha1, rfl⟩⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨a, ha2, hax⟩ := (h21.symm ▸ hx1 : x ∈ N₂.map (MulAut.conj g).toMonoidHom)
      obtain ⟨b, hb1, hbx⟩ := (h12.symm ▸ hx2 : x ∈ N₁.map (MulAut.conj g).toMonoidHom)
      have hab : a = b := (MulAut.conj g).injective (hax.trans hbx.symm)
      exact ⟨a, ⟨hab ▸ hb1, ha2⟩, hax⟩
  have hno_common : ∀ H : Subgroup G, H ≤ G₁ ⊓ G₂ →
      G₁ ≤ Subgroup.normalizer (H : Set G) →
      G₂ ≤ Subgroup.normalizer (H : Set G) → H = ⊥ := by
    intro H hHB hH₁ hH₂
    let L := G₁ ⊔ G₂
    have hL_norm : L ≤ Subgroup.normalizer (H : Set G) := sup_le hH₁ hH₂
    have hreach_walk : ∀ {a b : V}, Γ.Walk a b → b = v →
        ∃ l ∈ L, l • v = a ∨ l • w = a := by
      intro a b p
      induction p with
      | nil =>
        rintro rfl
        exact ⟨1, L.one_mem, Or.inl (one_smul G _)⟩
      | @cons u₁ u₂ _ hadju _ ih =>
        intro hb
        obtain ⟨l, hlL, hlv | hlw⟩ := ih hb
        · have hadj' : Γ.Adj v (l⁻¹ • u₁) := by
            have hrel := l.1.symm.map_rel_iff.mpr hadju.symm
            change Γ.Adj (l⁻¹ • u₂) (l⁻¹ • u₁) at hrel
            rwa [← hlv, inv_smul_smul] at hrel
          obtain ⟨a, hav, haw⟩ := harc1 hadj hadj'
          exact ⟨l * a, L.mul_mem hlL (Subgroup.mem_sup_left hav),
            Or.inr (by rw [mul_smul, haw, smul_inv_smul])⟩
        · have hadj' : Γ.Adj w (l⁻¹ • u₁) := by
            have hrel := l.1.symm.map_rel_iff.mpr hadju.symm
            change Γ.Adj (l⁻¹ • u₂) (l⁻¹ • u₁) at hrel
            rwa [← hlw, inv_smul_smul] at hrel
          obtain ⟨b, hbw, hbv⟩ := harc1 hadj.symm hadj'
          exact ⟨l * b, L.mul_mem hlL (Subgroup.mem_sup_right hbw),
            Or.inl (by rw [mul_smul, hbv, smul_inv_smul])⟩
    have hreach : ∀ x : V, ∃ l ∈ L, l • v = x ∨ l • w = x := fun x ↦
      let ⟨p⟩ := hconn x v
      hreach_walk p rfl
    rw [eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    refine eq_of_smul_eq_smul (α := V) fun x ↦ ?_
    rw [one_smul]
    obtain ⟨l, hlL, hlv | hlw⟩ := hreach x
    · have hh' : l⁻¹ * h * l ∈ H := by
        have := (Subgroup.le_normalizer_iff.mp hL_norm) l⁻¹ (L.inv_mem hlL) h hh
        rwa [inv_inv] at this
      calc h • x = h • (l • v) := by rw [hlv]
        _ = l • ((l⁻¹ * h * l) • v) := by simp only [mul_smul, smul_inv_smul]
        _ = l • v := by rw [(hHB hh').1]
        _ = x := hlv
    · have hh' : l⁻¹ * h * l ∈ H := by
        have := (Subgroup.le_normalizer_iff.mp hL_norm) l⁻¹ (L.inv_mem hlL) h hh
        rwa [inv_inv] at this
      calc h • x = h • (l • w) := by rw [hlw]
        _ = l • ((l⁻¹ * h * l) • w) := by simp only [mul_smul, smul_inv_smul]
        _ = l • w := by rw [(hHB hh').2]
        _ = x := hlw
  exact Subgroup.thompson_wielandt_isPGroup
    hN₁_le hN₂_le (hN_norm v) (hN_norm w) hN₂_max hB₂_coat hg_G hg_K hno_common

/-- Unconditional bridge from `praeger_quasiprimitive_twoArc` to
`PraegerQuasiprimitiveTwoArcStatement`. -/
theorem praegerQuasiprimitiveTwoArcStatement.{u} : PraegerQuasiprimitiveTwoArcStatement.{u} :=
  fun _ _ _ _ hconn hcard h2 hQ ↦
    @praeger_quasiprimitive_twoArc _ _ _ _ hconn hcard h2 hQ

/-- **Unique Quasiprimitive Type for $(G, s)$-Arc-Transitive Graphs ($s \ge 2$)**: combining
`praeger_quasiprimitive_twoArc` with (under standard Lean axioms) mutual exclusivity yields a unique
Praeger
`QuasiprimitiveArcType` for every finite connected quasiprimitive $(G, s)$-arc-transitive graph on
$|V| \ge 3$ vertices ($s \ge 2$). -/
theorem existsUnique_hasQuasiprimitiveArcType_of_twoArc.{u} {V : Type u} [Finite V]
    {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)} {s : ℕ} (hs : 2 ≤ s) (hconn : Γ.Connected)
    (hcard : 3 ≤ Nat.card V) (hG : Γ.IsGroupSArcTransitive G s)
    [MulAction.IsQuasiPreprimitive G V] :
    ∃! t : QuasiprimitiveArcType, HasQuasiprimitiveArcType t G V := by
  obtain ⟨t, ht⟩ := praeger_quasiprimitive_twoArc hconn hcard (hG.mono (by omega) hs)
  exact ⟨t, ht, fun _ ht' ↦ eq_of_hasQuasiprimitiveArcType ht' ht⟩

attribute [local instance] SimpleGraph.normalQuotientLocallyFinite

/-- **Praeger's Non-Bipartite Normal Quotient Four-Type Classification**: every finite connected
non-bipartite $d$-regular ($d \ge 3$) $(G, s)$-arc-transitive graph ($s \ge 2$) has a normal
subgroup $N \trianglelefteq G$ ($|V / N| \ge 3$) whose normal quotient $\Gamma_N$ is connected,
non-bipartite, $d$-regular, $(G / N, s)$-arc-transitive, and quasiprimitive of a unique Praeger
`QuasiprimitiveArcType` ($\mathrm{HA}$, $\mathrm{AS}$, $\mathrm{TW}$, or $\mathrm{PA}$). -/
theorem exists_normalQuotient_hasQuasiprimitiveArcType_of_not_isBipartite.{u} {V : Type u}
    [Finite V] {Γ : SimpleGraph V} [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d s : ℕ}
    (hd : 3 ≤ d) (hs : 2 ≤ s) (hconn : Γ.Connected) (hnb : ¬ Γ.IsBipartite)
    (hreg : Γ.IsRegularOfDegree d) (hG : Γ.IsGroupSArcTransitive G s) :
    ∃ (N : Subgroup G) (_ : N.Normal),
      3 ≤ Nat.card (MulAction.orbitRel.Quotient N V) ∧ Γ.normalQuotientActionKer N = N ∧
      (Γ.normalQuotient N).Connected ∧ ¬ (Γ.normalQuotient N).IsBipartite ∧
      (Γ.normalQuotient N).IsRegularOfDegree d ∧
      (Γ.normalQuotient N).IsGroupSArcTransitive (Γ.normalQuotientAutSubgroup N) s ∧
      MulAction.IsQuasiPreprimitive (Γ.normalQuotientAutSubgroup N)
        (MulAction.orbitRel.Quotient N V) ∧
      ∃! t : QuasiprimitiveArcType,
        HasQuasiprimitiveArcType t (Γ.normalQuotientAutSubgroup N)
          (MulAction.orbitRel.Quotient N V) := by
  obtain ⟨N, hNN, hcard, hker, hconnN, hnbN, hregN, hGN, hQN⟩ :=
    exists_normalQuotient_isQuasiPreprimitive_of_not_isBipartite hd hs hconn hnb hreg hG
  exact ⟨N, hNN, hcard, hker, hconnN, hnbN, hregN, hGN, hQN,
    @existsUnique_hasQuasiprimitiveArcType_of_twoArc _ _ _ _ _ hs hconnN hcard hGN hQN⟩

/-- Unconditional bridge from `weiss_twoArc_edgeKernel` to `WeissTwoArcEdgeKernelStatement`. -/
theorem weissTwoArcEdgeKernelStatement.{u} : WeissTwoArcEdgeKernelStatement.{u} :=
  fun _ _ _ _ _ _ hd hconn hreg h2 _ _ hadj ↦ weiss_twoArc_edgeKernel hconn hd hreg h2 hadj

/-- Every edge pointwise kernel $G_v^{[1]} \cap G_w^{[1]}$ in a finite connected $d$-regular
($d \ge 3$) $(G, 2)$-arc-transitive simple graph is nilpotent. -/
theorem isNilpotent_edgePointwiseKernel.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d : ℕ} (hconn : Γ.Connected) (hd : 3 ≤ d)
    (hreg : Γ.IsRegularOfDegree d) (h2 : Γ.IsGroupSArcTransitive G 2) {v w : V}
    (hadj : Γ.Adj v w) :
    Group.IsNilpotent (edgePointwiseKernel Γ G v w) := by
  obtain ⟨p, hp, hP⟩ := weiss_twoArc_edgeKernel hconn hd hreg h2 hadj
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Γ ≃g Γ) :=
    Finite.of_injective (fun f : Γ ≃g Γ ↦ (f : V → V)) DFunLike.coe_injective
  have : Finite G := Subtype.finite
  have : Finite (edgePointwiseKernel Γ G v w) := Subtype.finite
  exact hP.isNilpotent

/-- Every edge pointwise kernel $G_v^{[1]} \cap G_w^{[1]}$ in a finite connected $d$-regular
($d \ge 3$) $(G, 2)$-arc-transitive simple graph is solvable. -/
theorem isSolvable_edgePointwiseKernel.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d : ℕ} (hconn : Γ.Connected) (hd : 3 ≤ d)
    (hreg : Γ.IsRegularOfDegree d) (h2 : Γ.IsGroupSArcTransitive G 2) {v w : V}
    (hadj : Γ.Adj v w) :
    Group.IsSolvable (edgePointwiseKernel Γ G v w) :=
  have := isNilpotent_edgePointwiseKernel hconn hd hreg h2 hadj
  inferInstance

/-! ### 2. Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
-/

section StandardAxiomsWitnesses

/-- Canonical group isomorphism $\mathrm{Perm}(V) \simeq^* (\mathrm{completeGraph}\;V \simeq_g
\mathrm{completeGraph}\;V)$. -/
@[expose] def permMulEquivCompleteGraphAut (V : Type*) :
    Equiv.Perm V ≃* (completeGraph V ≃g completeGraph V) where
  toFun := Iso.completeGraph
  invFun φ := φ.toEquiv
  left_inv _ := Equiv.ext fun _ ↦ rfl
  right_inv _ := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

/-- Definitional equality unfolding `PaperLib.SimpleGraph.permMulEquivCompleteGraphAut`. -/
theorem permMulEquivCompleteGraphAut_def (V : Type*) (σ : Equiv.Perm V) :
    permMulEquivCompleteGraphAut V σ = Iso.completeGraph σ := rfl

/-- Evaluation of `PaperLib.SimpleGraph.permMulEquivCompleteGraphAut V σ` on a vertex `v : V`. -/
@[simp, grind =]
lemma permMulEquivCompleteGraphAut_apply {V : Type*} (σ : Equiv.Perm V) (v : V) :
    permMulEquivCompleteGraphAut V σ v = σ v := rfl

/-- Evaluation of the inverse of `PaperLib.SimpleGraph.permMulEquivCompleteGraphAut V` on a vertex
`v : V`. -/
@[simp, grind =]
lemma permMulEquivCompleteGraphAut_symm_apply {V : Type*}
    (φ : completeGraph V ≃g completeGraph V) (v : V) :
    (permMulEquivCompleteGraphAut V).symm φ v = φ v := rfl

private lemma isPreprimitive_of_isPermActionEquiv {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁]
    [MulAction G₁ Ω₁] [Group G₂] [MulAction G₂ Ω₂] [Nontrivial Ω₁] [Nontrivial Ω₂]
    (heqv : MulAction.IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) (hP : MulAction.IsPreprimitive G₂ Ω₂) :
    MulAction.IsPreprimitive G₁ Ω₁ := by
  obtain ⟨eG, eΩ, hsmul⟩ := heqv
  have htr : MulAction.IsPretransitive G₁ Ω₁ := ⟨fun x y ↦ by
    obtain ⟨g₂, hg₂⟩ := hP.toIsPretransitive.exists_smul_eq (eΩ x) (eΩ y)
    exact ⟨eG.symm g₂, eΩ.injective (by rw [hsmul, eG.apply_symm_apply, hg₂])⟩⟩
  obtain ⟨ω₁⟩ := ‹Nontrivial Ω₁›.to_nonempty
  rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer G₁ ω₁]
  refine ⟨htr, ?_⟩
  have hcoat₂ := MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G₂ (eΩ ω₁)
  have hmap : (MulAction.stabilizer G₁ ω₁).map eG.toMonoidHom =
      MulAction.stabilizer G₂ (eΩ ω₁) := by
    ext g₂; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff]
    refine ⟨fun ⟨g₁, hg₁, hEq⟩ ↦ hEq ▸ by rw [← hsmul, hg₁],
      fun hg₂ ↦ ⟨eG.symm g₂, eΩ.injective (by rw [hsmul, eG.apply_symm_apply, hg₂]),
        eG.apply_symm_apply g₂⟩⟩
  refine ⟨fun htop ↦ hcoat₂.1 (hmap ▸ htop ▸ Subgroup.map_top_of_surjective _ eG.surjective),
    fun K hlt ↦ ?_⟩
  have hlt' : MulAction.stabilizer G₂ (eΩ ω₁) < K.map eG.toMonoidHom := by
    rw [← hmap]; refine lt_of_le_of_ne (Subgroup.map_mono hlt.le) fun hEq ↦ hlt.ne ?_
    ext g₁; refine ⟨fun h ↦ hlt.le h, fun h ↦ ?_⟩
    have hm : eG g₁ ∈ K.map eG.toMonoidHom := ⟨g₁, h, rfl⟩
    rw [← hEq] at hm; obtain ⟨x, hx, hgx⟩ := hm; exact eG.injective hgx ▸ hx
  have hKtop := hcoat₂.2 (K.map eG.toMonoidHom) hlt'
  ext g₁; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨x, hx, hgx⟩ := (hKtop ▸ Subgroup.mem_top (eG g₁) : eG g₁ ∈ K.map eG.toMonoidHom)
  exact eG.injective hgx ▸ hx

private lemma exists_perm_fin_add_three {n : ℕ} {a b c : Fin (n + 3)}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ σ : Equiv.Perm (Fin (n + 3)), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  have h01 : (0 : Fin (n + 3)) ≠ 1 := by simp
  have h02 : (0 : Fin (n + 3)) ≠ 2 := by rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_two]; omega
  have h12 : (1 : Fin (n + 3)) ≠ 2 := by rw [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_two]; omega
  let σ₁ := Equiv.swap (0 : Fin (n + 3)) a
  have hb1 : σ₁.symm b ≠ 0 := fun hEq ↦ hab.symm (by
    have h := congrArg σ₁ hEq; rw [σ₁.apply_symm_apply] at h; dsimp only [σ₁] at h
    rwa [Equiv.swap_apply_left] at h)
  let σ₂ := Equiv.swap (1 : Fin (n + 3)) (σ₁.symm b); let c₂ : Fin (n + 3) := (σ₁ * σ₂).symm c
  have hc0 : c₂ ≠ 0 := fun hEq ↦ hac.symm (by
    have h := congrArg (σ₁ * σ₂) hEq; rw [(σ₁ * σ₂).apply_symm_apply, Equiv.Perm.mul_apply] at h
    dsimp only [σ₁, σ₂] at h
    rwa [Equiv.swap_apply_of_ne_of_ne h01 hb1.symm, Equiv.swap_apply_left] at h)
  have hc1 : c₂ ≠ 1 := fun hEq ↦ hbc.symm (by
    have h := congrArg (σ₁ * σ₂) hEq; rw [(σ₁ * σ₂).apply_symm_apply, Equiv.Perm.mul_apply] at h
    dsimp only [σ₂] at h; rwa [Equiv.swap_apply_left, σ₁.apply_symm_apply] at h)
  refine ⟨σ₁ * σ₂ * Equiv.swap 2 c₂, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, σ₁, σ₂]
    rw [Equiv.swap_apply_of_ne_of_ne h02 hc0.symm,
      Equiv.swap_apply_of_ne_of_ne h01 hb1.symm, Equiv.swap_apply_left]
  · simp only [Equiv.Perm.mul_apply, σ₂]
    rw [Equiv.swap_apply_of_ne_of_ne h12 hc1.symm, Equiv.swap_apply_left, σ₁.apply_symm_apply]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, c₂, Equiv.apply_symm_apply]

/-- **Base Case (under standard Lean axioms) 1 for `praeger_quasiprimitive_twoArc` (type
$\mathrm{AS}$)**: the complete
graph $K_5$ with $A_5 \le \mathrm{Aut}(K_5)$ is finite, connected, on $5 \ge 3$ vertices,
$(A_5, 2)$-arc-transitive, and quasiprimitive, and unconditionally realizes the unique Praeger
quasiprimitive type `.almostSimple`. -/
theorem praeger_baseCase_completeGraph_fin_five :
    let G : Subgroup (completeGraph (Fin 5) ≃g completeGraph (Fin 5)) :=
      (alternatingGroup (Fin 5)).map (permMulEquivCompleteGraphAut (Fin 5)).toMonoidHom
    (completeGraph (Fin 5)).Connected ∧ 3 ≤ Nat.card (Fin 5) ∧
      (completeGraph (Fin 5)).IsGroupSArcTransitive G 2 ∧
      MulAction.IsQuasiPreprimitive G (Fin 5) ∧
      HasQuasiprimitiveArcType .almostSimple G (Fin 5) ∧
      ∃! t : QuasiprimitiveArcType, HasQuasiprimitiveArcType t G (Fin 5) := by
  let eAut := permMulEquivCompleteGraphAut (Fin 5)
  let G : Subgroup (completeGraph (Fin 5) ≃g completeGraph (Fin 5)) :=
    (alternatingGroup (Fin 5)).map eAut.toMonoidHom
  let eG : G ≃* alternatingGroup (Fin 5) :=
    ((alternatingGroup (Fin 5)).equivMapOfInjective eAut.toMonoidHom eAut.injective).symm
  have hsmul : ∀ (g : G) (v : Fin 5), g • v = eG g • v := fun g v ↦ by
    obtain ⟨σ, hσ, hg⟩ := g.2
    have he : eG g = ⟨σ, hσ⟩ := by
      apply eG.symm.injective; rw [eG.symm_apply_apply]; exact Subtype.ext hg.symm
    rw [he]; exact congrFun (congrArg DFunLike.coe hg.symm) v
  have hPrim : MulAction.IsPreprimitive G (Fin 5) :=
    isPreprimitive_of_isPermActionEquiv ⟨eG, Equiv.refl _, hsmul⟩
      MulAction.almostSimple_primitive_witness_alternatingGroup_fin_five.2.1
  have hQP : MulAction.IsQuasiPreprimitive G (Fin 5) := hPrim.isQuasiPreprimitive
  have hAS : Group.IsAlmostSimple G := Group.IsAlmostSimple.of_mulEquiv eG.symm
  have hType : HasQuasiprimitiveArcType .almostSimple G (Fin 5) :=
    ⟨inferInstance, inferInstance, hQP, hAS⟩
  have h2 : (completeGraph (Fin 5)).IsGroupSArcTransitive G 2 := by
    let γ₀ : (completeGraph (Fin 5)).SArc 2 := SArc.mk (fun i ↦ ⟨i.val, by omega⟩)
      ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ by revert i j hij; decide⟩
    refine ⟨by omega, ⟨γ₀⟩, hQP.toIsPretransitive,
      (MulAction.isPretransitive_iff_base γ₀).mpr fun γ ↦ ?_⟩
    obtain ⟨σ, h0, h1, h2'⟩ := exists_perm_fin_add_three (n := 2)
      (γ.adj_castSucc_succ 0) (γ.adj_castSucc_succ 1) (γ.ne_of_val_add_two_eq rfl)
    obtain ⟨τ, hτmem, hτ0, hτ1, hτ2⟩ :
        ∃ τ ∈ alternatingGroup (Fin 5), τ 0 = γ 0 ∧ τ 1 = γ 1 ∧ τ 2 = γ 2 := by
      by_cases hsign : Equiv.Perm.sign σ = 1
      · exact ⟨σ, hsign, h0, h1, h2'⟩
      · refine ⟨σ * Equiv.swap 3 4, ?_, ?_, ?_, ?_⟩
        · have hs : Equiv.Perm.sign σ = -1 := (Int.units_eq_one_or _).resolve_left hsign
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, hs,
            Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]; decide
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h0
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h1
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h2'
    exact ⟨⟨eAut τ, τ, hτmem, rfl⟩, SArc.ext fun i ↦ match i with | 0 => hτ0 | 1 => hτ1 | 2 => hτ2⟩
  exact ⟨weiss_baseCase_completeGraph_fin_five.1, by rw [Nat.card_fin]; omega, h2, hQP, hType,
    .almostSimple, hType, fun _ ht ↦ eq_of_hasQuasiprimitiveArcType ht hType⟩

/-- **Base Case (under standard Lean axioms) 2 for `praeger_quasiprimitive_twoArc` (type
$\mathrm{HA}$)**: the complete
graph $K_3$ on $\mathrm{Fin}(1) \to \mathrm{ZMod}(3)$ with full automorphism group
$\mathrm{Aut}(K_3) \cong \mathrm{AGL}_1(\mathbb{F}_3)$ is finite, connected, on $3$ vertices,
$2$-arc-transitive, and quasiprimitive, and unconditionally realizes the unique Praeger
quasiprimitive type `.holomorphAffine`. -/
theorem praeger_baseCase_completeGraph_zmod_three :
    let W := Fin 1 → ZMod 3
    let G : Subgroup (completeGraph W ≃g completeGraph W) := ⊤
    (completeGraph W).Connected ∧ 3 ≤ Nat.card W ∧
      (completeGraph W).IsGroupSArcTransitive G 2 ∧ MulAction.IsQuasiPreprimitive G W ∧
      HasQuasiprimitiveArcType .holomorphAffine G W ∧
      ∃! t : QuasiprimitiveArcType, HasQuasiprimitiveArcType t G W := by
  let W := Fin 1 → ZMod 3
  let G : Subgroup (completeGraph W ≃g completeGraph W) := ⊤
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eW : Fin 3 ≃ W :=
    { toFun := fun i _ ↦ i
      invFun := fun w ↦ w 0
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ funext fun j ↦ by rw [Subsingleton.elim j 0] }
  have hcardW : Nat.card W = 3 := by rw [← Nat.card_congr eW, Nat.card_fin]
  have hconn : (completeGraph W).Connected := Connected.mk fun u v ↦
    if h : u = v then h ▸ Reachable.refl u else ((top_adj u v).mpr h).reachable
  have h2 : (completeGraph W).IsGroupSArcTransitive G 2 :=
    ((Iso.completeGraph eW).isSArcTransitive_iff 2).mp
      (isSArcTransitive_two_completeGraph_fin_add_three 0)
  have hTr : MulAction.IsPretransitive G W := h2.2.2.1
  have hPrim : MulAction.IsPreprimitive G W :=
    MulAction.IsPreprimitive.of_prime_card (by rw [hcardW]; exact Nat.prime_three)
  have hQP : MulAction.IsQuasiPreprimitive G W := hPrim.isQuasiPreprimitive
  let eGPerm : G ≃* Equiv.Perm (Fin 3) :=
    (Subgroup.topEquiv.trans (permMulEquivCompleteGraphAut W).symm).trans eW.symm.permCongrHom
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    MulAction.affine_socle_witness_perm_fin_three.2.2.1
  have hSolv : Group.IsSolvable G :=
    Group.isSolvable_of_surjective (f := eGPerm.symm.toMonoidHom) eGPerm.symm.surjective
  have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Finite G := Finite.of_equiv _ eGPerm.symm.toEquiv
  obtain ⟨hMin, _, hReg, ⟨p, d, hp, hd, ⟨eSoc⟩, _, hWpow⟩, _⟩ :=
    MulAction.galois_affine_socle_of_isSolvable (G := G) (Ω := W) (0 : W)
  have hpd : p = 3 ∧ d = 1 := by
    rw [hcardW] at hWpow
    have hd1 : d = 1 := by
      by_contra hne; have h2d : 2 ≤ d := by omega
      have hge : 4 ≤ p ^ d :=
        (by decide : 4 ≤ 2 ^ 2).trans
          ((Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos h2d))
      omega
    subst hd1; rw [pow_one] at hWpow; exact ⟨hWpow.symm, rfl⟩
  rcases hpd with ⟨rfl, rfl⟩
  have hComm : IsMulCommutative (Subgroup.socle G) :=
    .of_comm fun a b ↦ eSoc.injective (by rw [map_mul, map_mul, mul_comm])
  let H := AffineGeneralLinearGroup.semidirectSubgroup
    (⊤ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) W))
  let φ : H →* G :=
    { toFun := fun h ↦ ⟨Iso.completeGraph (MulAction.toPerm h), trivial⟩
      map_one' := Subtype.ext (RelIso.ext fun x ↦ one_smul H x)
      map_mul' := fun h₁ h₂ ↦ Subtype.ext (RelIso.ext fun x ↦ mul_smul h₁ h₂ x) }
  have hφ_inj : Function.Injective φ := fun h₁ h₂ hEq ↦
    eq_of_smul_eq_smul (α := W) fun x ↦ congrFun (congrArg (fun g : G ↦ (g.1 : W → W)) hEq) x
  have hcardH : Nat.card H = 6 := by
    let eH : H ≃ W × (ZMod 3)ˣ :=
      { toFun := fun h ↦ (h.1.translation, glFinOneMulEquivUnits (ZMod 3) h.1.linear)
        invFun := fun p ↦ ⟨⟨p.1, (glFinOneMulEquivUnits (ZMod 3)).symm p.2⟩, trivial⟩
        left_inv := fun h ↦ Subtype.ext (AffineGeneralLinearGroup.ext rfl
          ((glFinOneMulEquivUnits (ZMod 3)).symm_apply_apply h.1.linear))
        right_inv := fun p ↦ Prod.ext rfl
          ((glFinOneMulEquivUnits (ZMod 3)).apply_symm_apply p.2) }
    rw [Nat.card_congr eH, Nat.card_prod, hcardW, Nat.card_eq_fintype_card, ZMod.card_units]
  have hcardG : Nat.card G = 6 := by
    rw [Nat.card_congr eGPerm.toEquiv, Nat.card_perm, Nat.card_fin]; decide
  have : Finite H := Finite.of_injective φ hφ_inj
  let _ := Fintype.ofFinite H; let _ := Fintype.ofFinite G
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardH, hcardG]⟩
  let eGH : G ≃* H := (MulEquiv.ofBijective φ hφ_bij).symm
  have hPermEqv : MulAction.IsPermActionEquiv G W H W :=
    ⟨eGH, Equiv.refl W, fun g w ↦ by
      have h1 : φ (eGH g) = g := (MulEquiv.ofBijective φ hφ_bij).apply_symm_apply g
      exact (congrFun (congrArg (fun x : G ↦ (x.1 : W → W)) h1) w).symm⟩
  have hHA : HasQuasiprimitiveArcType .holomorphAffine G W :=
    ⟨hMin, hComm, hReg, 3, 1, Nat.prime_three, le_rfl, by rw [hcardW, pow_one], ⟨eSoc⟩, ⊤,
      AffineGeneralLinearGroup.isIrreducibleLinearSubgroup_fin_one ⊤, hPermEqv⟩
  exact ⟨hconn, by rw [hcardW], h2, hQP, hHA, .holomorphAffine, hHA,
    fun _ ht ↦ eq_of_hasQuasiprimitiveArcType ht hHA⟩

/-- **Hypothesis (under standard Lean axioms)-Sharpness Counterexample for
`praeger_quasiprimitive_twoArc` (dropping
`IsQuasiPreprimitive`)**: the $4$-cycle $C_4$ with $\mathrm{Aut}(C_4)$ is finite, connected, on
$|V| = 4 \ge 3$ vertices, and $2$-arc-transitive, yet not quasiprimitive (being bipartite), and
belongs to none of the four Praeger `QuasiprimitiveArcType`s. -/
theorem praeger_sharpness_cycleGraph_four :
    let G : Subgroup (cycleGraph 4 ≃g cycleGraph 4) := ⊤
    (cycleGraph 4).Connected ∧ 3 ≤ Nat.card (Fin 4) ∧
      (cycleGraph 4).IsGroupSArcTransitive G 2 ∧
      ¬ MulAction.IsQuasiPreprimitive G (Fin 4) ∧
      ¬ ∃ t : QuasiprimitiveArcType, HasQuasiprimitiveArcType t G (Fin 4) := by
  let G : Subgroup (cycleGraph 4 ≃g cycleGraph 4) := ⊤
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hcard : 3 ≤ Nat.card (Fin 4) := by rw [Nat.card_fin]; omega
  have h2 : (cycleGraph 4).IsGroupSArcTransitive G 2 := isSArcTransitive_cycleGraph_four (by omega)
  have hbip : (cycleGraph 4).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩)
      (by intro a b hadj; rw [cycleGraph_adj] at hadj; revert hadj; fin_cases a <;> fin_cases b <;>
        decide)⟩
  have hNotQP : ¬ MulAction.IsQuasiPreprimitive G (Fin 4) := fun hQ ↦
    @not_isBipartite_of_isQuasiPreprimitive _ _ hconn hcard G hQ hbip
  exact ⟨hconn, hcard, h2, hNotQP, fun ⟨_, ht⟩ ↦ hNotQP ht.isQuasiPreprimitive⟩

/-- **Base Case (under standard Lean axioms) 1 for `weiss_twoArc_edgeKernel`**: in $K_4$ ($d = 3$,
connected,
$2$-arc-transitive), the edge pointwise kernel of $0 \sim 1$ is trivial, hence a $2$-group. -/
theorem weiss_baseCase_completeGraph_fin_four :
    let G : Subgroup (completeGraph (Fin 4) ≃g completeGraph (Fin 4)) := ⊤
    (completeGraph (Fin 4)).Connected ∧ (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (completeGraph (Fin 4)).IsGroupSArcTransitive G 2 ∧ (completeGraph (Fin 4)).Adj 0 1 ∧
      edgePointwiseKernel (completeGraph (Fin 4)) G 0 1 = ⊥ ∧
      ∃ p : ℕ, p.Prime ∧ IsPGroup p (edgePointwiseKernel (completeGraph (Fin 4)) G 0 1) := by
  let G : Subgroup (completeGraph (Fin 4) ≃g completeGraph (Fin 4)) := ⊤
  have hbot : edgePointwiseKernel (completeGraph (Fin 4)) G 0 1 = ⊥ := by
    rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
    obtain ⟨⟨h0, h0n⟩, _⟩ := mem_edgePointwiseKernel_iff.mp hg
    refine Subtype.ext (RelIso.ext fun x ↦ ?_)
    by_cases hx : x = 0
    · exact hx ▸ h0
    · exact h0n x (Ne.symm hx)
  refine ⟨tutte_baseCase_completeGraph_fin_four.1, tutte_baseCase_completeGraph_fin_four.2.1,
    tutte_baseCase_completeGraph_fin_four.2.2.1, by decide, hbot, 2, Nat.prime_two, fun ⟨g, hg⟩ ↦
      ⟨0, by rw [pow_zero, pow_one]; exact Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ hg))⟩⟩

section

attribute [local instance] PaperLib.SimpleGraph.decidableRelCompleteBipartiteGraphAdj

/-- **Base Case (under standard Lean axioms) 2 for `weiss_twoArc_edgeKernel`**: in the bipartite
cubic graph $K_{3,3}$
($d = 3$, connected, $2$-arc-transitive), the edge pointwise kernel of $\mathrm{inl}\,0 \sim
\mathrm{inr}\,0$ is trivial, hence a $2$-group. -/
theorem weiss_baseCase_completeBipartiteGraph_fin_three :
    let Γ := completeBipartiteGraph (Fin 3) (Fin 3)
    let G : Subgroup (Γ ≃g Γ) := ⊤
    Γ.Connected ∧ Γ.IsRegularOfDegree 3 ∧ Γ.IsGroupSArcTransitive G 2 ∧
      Γ.Adj (.inl 0) (.inr 0) ∧ edgePointwiseKernel Γ G (.inl 0) (.inr 0) = ⊥ ∧
      ∃ p : ℕ, p.Prime ∧ IsPGroup p (edgePointwiseKernel Γ G (.inl 0) (.inr 0)) := by
  let Γ := completeBipartiteGraph (Fin 3) (Fin 3)
  let G : Subgroup (Γ ≃g Γ) := ⊤
  have hbot : edgePointwiseKernel Γ G (.inl 0) (.inr 0) = ⊥ := by
    rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
    obtain ⟨⟨_, hL⟩, ⟨_, hR⟩⟩ := mem_edgePointwiseKernel_iff.mp hg
    refine Subtype.ext (RelIso.ext fun x ↦ match x with
      | .inl i => hR (.inl i) (Or.inr ⟨rfl, rfl⟩)
      | .inr j => hL (.inr j) (Or.inl ⟨rfl, rfl⟩))
  exact ⟨tutte_baseCase_completeBipartiteGraph_fin_three.1,
    tutte_baseCase_completeBipartiteGraph_fin_three.2.1,
    tutte_baseCase_completeBipartiteGraph_fin_three.2.2.1.mono (by omega) (by omega),
    Or.inl ⟨rfl, rfl⟩, hbot, 2, Nat.prime_two, fun ⟨g, hg⟩ ↦
      ⟨0, by rw [pow_zero, pow_one]; exact Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ hg))⟩⟩

end

/-- Disjoint union $K_4 \sqcup K_4$ on `Bool × Fin 4`, used for the connectedness sharpness witness
of `weiss_twoArc_edgeKernel`. -/
@[expose] def disjointCompleteGraphFinFour : SimpleGraph (Bool × Fin 4) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩

/-- Decidability of adjacency in `PaperLib.SimpleGraph.disjointCompleteGraphFinFour`. -/
instance instDecidableRelDisjointCompleteGraphFinFour :
    DecidableRel disjointCompleteGraphFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

/-- Adjacency characterization in `PaperLib.SimpleGraph.disjointCompleteGraphFinFour`. -/
@[simp, grind =]
lemma disjointCompleteGraphFinFour_adj (u v : Bool × Fin 4) :
    disjointCompleteGraphFinFour.Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := Iff.rfl

/-- **Hypothesis (under standard Lean axioms)-Sharpness Counterexample for `weiss_twoArc_edgeKernel`
(dropping
`Γ.Connected`)**: the disconnected $3$-regular $(G, 2)$-arc-transitive graph $K_4 \sqcup K_4$ on
`Bool × Fin 4` satisfies every hypothesis of `weiss_twoArc_edgeKernel` except `Γ.Connected`, yet
the edge pointwise kernel of `(false, 0) ~ (false, 1)` contains elements of orders $2$ and $3$
(acting as $\mathrm{Sym}(4)$ on the opposite component) and is not a $p$-group for any prime $p$. -/
theorem weiss_sharpness_disjoint_completeGraph_fin_four :
    let Γ := disjointCompleteGraphFinFour
    let G : Subgroup (Γ ≃g Γ) := ⊤
    ¬ Γ.Connected ∧ Γ.IsRegularOfDegree 3 ∧ Γ.IsGroupSArcTransitive G 2 ∧
      Γ.Adj (false, 0) (false, 1) ∧
      ¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p (edgePointwiseKernel Γ G (false, 0) (false, 1)) := by
  let Γ := disjointCompleteGraphFinFour
  let G : Subgroup (Γ ≃g Γ) := ⊤
  have hNotConn : ¬ Γ.Connected := fun hconn ↦ by
    obtain ⟨p⟩ := hconn.preconnected (false, 0) (true, 0)
    have hfst : ∀ {u v : Bool × Fin 4}, Γ.Walk u v → u.1 = v.1 := fun q ↦ by
      induction q with | nil => rfl | cons hadj _ ih => exact hadj.1.trans ih
    exact absurd (hfst p) (by decide)
  have hreg : Γ.IsRegularOfDegree 3 := fun ⟨b, i⟩ ↦ by fin_cases b <;> fin_cases i <;> decide
  let mkAut (π : Equiv.Perm Bool) (σ : Equiv.Perm (Fin 4)) : Γ ≃g Γ :=
    { toEquiv := Equiv.prodCongr π σ
      map_rel_iff' := fun {u v} ↦ by
        change π u.1 = π v.1 ∧ σ u.2 ≠ σ v.2 ↔ u.1 = v.1 ∧ u.2 ≠ v.2
        simp only [π.apply_eq_iff_eq, ne_eq, σ.apply_eq_iff_eq] }
  let γ₀ : Γ.SArc 2 := SArc.mk (fun i : Fin 3 ↦ (false, ⟨i.val, by omega⟩))
    ⟨by decide, fun i j hij ↦ by revert i j hij; decide⟩
  have h2 : Γ.IsGroupSArcTransitive G 2 := by
    refine ⟨by omega, ⟨γ₀⟩, ⟨fun u v ↦ ⟨⟨mkAut (Equiv.swap u.1 v.1) (Equiv.swap u.2 v.2), trivial⟩,
      Prod.ext (Equiv.swap_apply_left u.1 v.1) (Equiv.swap_apply_left u.2 v.2)⟩⟩,
      (MulAction.isPretransitive_iff_base γ₀).mpr fun γ ↦ ?_⟩
    have h01 := γ.adj_castSucc_succ 0; have h12 := γ.adj_castSucc_succ 1
    have hne02 := γ.ne_of_val_add_two_eq (i := 0) (j := 2) rfl
    have hb1 : (γ 1).1 = (γ 0).1 := h01.1.symm
    have hb2 : (γ 2).1 = (γ 0).1 := h12.1.symm.trans hb1
    have hne02' : (γ 0).2 ≠ (γ 2).2 := fun hEq ↦ hne02 (Prod.ext hb2.symm hEq)
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_fin_add_three (n := 1) h01.2 h12.2 hne02'
    refine ⟨⟨mkAut (Equiv.swap false (γ 0).1) σ, trivial⟩, SArc.ext fun i ↦ match i with
      | 0 => Prod.ext (Equiv.swap_apply_left _ _) hσ0
      | 1 => Prod.ext ((Equiv.swap_apply_left _ _).trans hb1.symm) hσ1
      | 2 => Prod.ext ((Equiv.swap_apply_left _ _).trans hb2.symm) hσ2⟩
  let onTrue (σ : Equiv.Perm (Fin 4)) : Γ ≃g Γ :=
    { toEquiv :=
        { toFun := fun u ↦ if u.1 then (true, σ u.2) else u
          invFun := fun u ↦ if u.1 then (true, σ.symm u.2) else u
          left_inv := fun ⟨b, i⟩ ↦ by cases b <;> simp
          right_inv := fun ⟨b, i⟩ ↦ by cases b <;> simp }
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨b₁, i₁⟩; rcases v with ⟨b₂, i₂⟩
        cases b₁ <;> cases b₂ <;> simp [Γ, σ.apply_eq_iff_eq] }
  have honTrue_mem : ∀ σ : Equiv.Perm (Fin 4),
      (⟨onTrue σ, trivial⟩ : G) ∈ edgePointwiseKernel Γ G (false, 0) (false, 1) := fun σ ↦
    mem_edgePointwiseKernel_iff.mpr
      ⟨⟨rfl, fun ⟨b, i⟩ ⟨hb, _⟩ ↦ by cases hb; rfl⟩, ⟨rfl, fun ⟨b, i⟩ ⟨hb, _⟩ ↦ by cases hb; rfl⟩⟩
  let τ : edgePointwiseKernel Γ G (false, 0) (false, 1) :=
    ⟨⟨onTrue (Equiv.swap 0 1), trivial⟩, honTrue_mem _⟩
  let ρ : edgePointwiseKernel Γ G (false, 0) (false, 1) :=
    ⟨⟨onTrue (Equiv.swap 0 1 * Equiv.swap 1 2), trivial⟩, honTrue_mem _⟩
  have hτ_ne : τ ≠ 1 := fun h ↦ by
    have h0 : (true, Equiv.swap (0 : Fin 4) 1 0) = (true, 0) :=
      congrFun (congrArg (fun x : edgePointwiseKernel Γ G _ _ ↦ (x.1.1 : _ → _)) h) (true, 0)
    exact absurd h0 (by decide)
  have hτ2 : τ ^ 2 = 1 := Subtype.ext (Subtype.ext (RelIso.ext fun ⟨b, i⟩ ↦ by
    cases b
    · rfl
    · change (true, Equiv.swap (0 : Fin 4) 1 (Equiv.swap 0 1 i)) = (true, i)
      rw [Equiv.swap_apply_self]))
  have hρ_ne : ρ ≠ 1 := fun h ↦ by
    have h0 : (true, (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0) =
        (true, 0) :=
      congrFun (congrArg (fun x : edgePointwiseKernel Γ G _ _ ↦ (x.1.1 : _ → _)) h) (true, 0)
    exact absurd h0 (by decide)
  have hρ3 : ρ ^ 3 = 1 := Subtype.ext (Subtype.ext (RelIso.ext fun ⟨b, i⟩ ↦ by
    cases b
    · rfl
    · change (true, ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ^ 3 : Equiv.Perm (Fin 4)) i) =
        (true, i)
      revert i; decide))
  refine ⟨hNotConn, hreg, h2, ⟨rfl, by decide⟩, fun ⟨p, hp, hP⟩ ↦ ?_⟩
  have hordτ : orderOf τ = 2 := orderOf_eq_prime hτ2 hτ_ne
  have hordρ : orderOf ρ = 3 := orderOf_eq_prime hρ3 hρ_ne
  obtain ⟨k, hk⟩ := hP τ; obtain ⟨m, hm⟩ := hP ρ
  have hp2 : p = 2 := ((hp.eq_one_or_self_of_dvd 2
    (Nat.prime_two.dvd_of_dvd_pow (hordτ ▸ orderOf_dvd_of_pow_eq_one hk))).resolve_left
      (by decide)).symm
  have hp3 : p = 3 := ((hp.eq_one_or_self_of_dvd 3
    (Nat.prime_three.dvd_of_dvd_pow (hordρ ▸ orderOf_dvd_of_pow_eq_one hm))).resolve_left
      (by decide)).symm
  omega

end StandardAxiomsWitnesses

end PaperLib.SimpleGraph
