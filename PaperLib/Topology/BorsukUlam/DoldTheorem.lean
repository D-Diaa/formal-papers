module

public import PaperLib.Topology.BorsukUlam.JoinIndex
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.Topology.BorsukUlam.SmithChain
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Dold's Theorem and Equivariant Topological Index of Iterated Joins

For every discrete group `G` containing a nontrivial element of finite order,
there is no continuous `G`-equivariant map `TopJoin.iteratedJoin n G →_G TopJoin.iteratedJoin m G`
whenever `m < n`. Equivalently, the equivariant topological index of the `(n + 1)`-fold iterated
join satisfies `EquivariantMap.topIndex G (TopJoin.iteratedJoin n G) = (n : ℕ∞)`.

The proof reduces to prime-order cyclic groups `Multiplicative (ZMod p)` via subgroup coset
retraction, approximates a hypothetical equivariant map on a sufficiently fine barycentric
subdivision of the level poset realization `|Δ(C_p × Fin (n + 1))|` using the Lebesgue number
lemma and open-star disjointness, and invokes the combinatorial `ZMod p` Smith chain obstruction
in `PaperLib.Topology.BorsukUlam.SmithChain`. All results are proved under standard Lean
axioms.

## Main declarations

* `TopJoin.isEmpty_equivariantMap_iteratedJoin_zmod_prime`: Dold's theorem for prime-order cyclic
  groups `Multiplicative (ZMod p)`.
* `TopJoin.isEmpty_equivariantMap_iteratedJoin_of_torsion`: Dold's theorem for discrete groups
  containing a nontrivial element of finite order.
* `TopJoin.isEmpty_equivariantMap_iteratedJoin_of_finite`: Dold's theorem for nontrivial finite
  discrete groups.
* `EquivariantMap.topIndex_iteratedJoin_zmod_prime`: exact equivariant topological index
  `ind_{C_p}(E_n C_p) = n` for prime `p`.
* `EquivariantMap.topIndex_iteratedJoin_of_torsion`: exact equivariant topological index
  `ind_G(E_n G) = n` for discrete groups containing a nontrivial element of finite order.
* `EquivariantMap.topIndex_iteratedJoin_of_finite`: exact equivariant topological index
  `ind_G(E_n G) = n` for nontrivial finite discrete groups.
-/

public section

universe u v

open SmithChain

section RealizationApproximation

private abbrev Cp (p : ℕ) : Type := Multiplicative (ZMod p)

private lemma cp_neZero {p : ℕ} [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

private abbrev rSmul {p n : ℕ} (g : Cp p) (x : LevelPoset p n → ℝ) : LevelPoset p n → ℝ :=
  fun v ↦ x (g⁻¹ • v)

private lemma dist_rSmul {p n : ℕ} [Fact p.Prime] (g : Cp p) (x y : LevelPoset p n → ℝ) :
    dist (rSmul g x) (rSmul g y) = dist x y :=
  le_antisymm (dist_pi_le_iff dist_nonneg |>.mpr fun v ↦ dist_le_pi_dist x y (g⁻¹ • v))
    (dist_pi_le_iff dist_nonneg |>.mpr fun v ↦ by
      simpa [rSmul] using dist_le_pi_dist (rSmul g x) (rSmul g y) (g • v))

private abbrev OrderPoint (p n : ℕ) [Fact p.Prime] : Type :=
  { x : LevelPoset p n → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ IsChain (· ≤ ·) { v | 0 < x v } }

private instance instCompactSpaceOrderPoint (p n : ℕ) [Fact p.Prime] :
    CompactSpace (OrderPoint p n) := by
  refine isCompact_iff_compactSpace.mp <| (isCompact_univ_pi fun _ ↦ isCompact_Icc
    (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (t := { x : LevelPoset p n → ℝ |
      (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ IsChain (· ≤ ·) { v | 0 < x v } }) ?_ (fun x hx v _ ↦
        ⟨hx.1 v, hx.2.1 ▸ Finset.single_le_sum (fun u _ ↦ hx.1 u) (Finset.mem_univ v)⟩)
  rw [show { x : LevelPoset p n → ℝ | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
      IsChain (· ≤ ·) { v | 0 < x v } } = (⋂ v, { x | 0 ≤ x v }) ∩ { x | ∑ v, x v = 1 } ∩
        ⋂ (u : LevelPoset p n) (v : LevelPoset p n) (_ : ¬(u ≤ v ∨ v ≤ u)),
          ({ x | x u ≤ 0 } ∪ { x | x v ≤ 0 }) by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun hc u v hn ↦ by
          by_contra! hp
          exact hn (if huv : u = v then huv ▸ Or.inl le_rfl else hc hp.1 hp.2 huv),
        fun h u hu v hv _ ↦ by
          by_contra hn
          change 0 < x u at hu
          change 0 < x v at hv
          rcases h u v hn with h1 | h1 <;> linarith⟩]
  exact ((isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)).inter
    (isClosed_eq (continuous_finsetSum _ fun v _ ↦ continuous_apply v) continuous_const)).inter
    (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      (isClosed_le (continuous_apply u) continuous_const).union
        (isClosed_le (continuous_apply v) continuous_const))

private instance instMulActionOrderPoint (p n : ℕ) [Fact p.Prime] :
    MulAction (Cp p) (OrderPoint p n) where
  smul g x := ⟨rSmul g x.1, fun v ↦ x.2.1 (g⁻¹ • v),
    (Equiv.sum_comp (MulAction.toPerm g⁻¹) x.1).trans x.2.2.1, fun u hu v hv huv ↦ by
      rcases x.2.2.2 hu hv (fun heq ↦ huv (by simpa using congrArg (g • ·) heq)) with hle | hle
      · have hsm := @CovariantClass.elim (Cp p) (LevelPoset p n) (· • ·) (· ≤ ·) _ g _ _ hle
        simpa using Or.inl hsm
      · have hsm := @CovariantClass.elim (Cp p) (LevelPoset p n) (· • ·) (· ≤ ·) _ g _ _ hle
        simpa using Or.inr hsm⟩
  one_smul x := Subtype.ext <| funext fun v ↦ by change x.1 ((1 : Cp p)⁻¹ • v) = x.1 v; simp
  mul_smul g₁ g₂ x := Subtype.ext <| funext fun v ↦ by
    change x.1 ((g₁ * g₂)⁻¹ • v) = x.1 (g₂⁻¹ • g₁⁻¹ • v)
    simp [mul_inv_rev, mul_smul]

private noncomputable def orderPointWeights {p n : ℕ} [Fact p.Prime] (x : OrderPoint p n) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) where
  weights := let _ : NeZero p := cp_neZero
    Finsupp.equivFunOnFinite.symm fun j ↦ ∑ g : Cp p, x.1 ⟨g, j⟩
  nonneg j := let _ : NeZero p := cp_neZero
    by simpa using Finset.sum_nonneg fun g _ ↦ x.2.1 ⟨g, j⟩
  total := let _ : NeZero p := cp_neZero; by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    let e : Fin (n + 1) × Cp p ≃ LevelPoset p n :=
      ⟨fun q ↦ ⟨q.2, q.1⟩, fun v ↦ (v.snd, v.fst), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    exact (Fintype.sum_prod_type (fun q : Fin (n + 1) × Cp p ↦ x.1 (e q))).symm.trans
      ((Equiv.sum_comp e x.1).trans x.2.2.1)

private lemma orderPointWeights_apply {p n : ℕ} [Fact p.Prime] (x : OrderPoint p n)
    (j : Fin (n + 1)) : (orderPointWeights x).weights j =
      let _ : NeZero p := cp_neZero; ∑ g : Cp p, x.1 ⟨g, j⟩ := by
  simp [orderPointWeights]

private lemma continuous_orderPointWeights {p n : ℕ} [Fact p.Prime] :
    Continuous (orderPointWeights (p := p) (n := n)) := by
  let _ : NeZero p := cp_neZero
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff,
    continuous_pi_iff]
  exact fun j ↦ (show (fun x : OrderPoint p n ↦ (orderPointWeights x).weights j) =
      fun x ↦ ∑ g : Cp p, x.1 ⟨g, j⟩ by ext; simp [orderPointWeights]) ▸
    continuous_finsetSum _ fun g _ ↦
      (continuous_apply (⟨g, j⟩ : LevelPoset p n)).comp continuous_subtype_val

private noncomputable def orderPointTuple {p n : ℕ} [Fact p.Prime] (x : OrderPoint p n) :
    Fin (n + 1) → Cp p :=
  fun j ↦ by classical exact if h : ∃ g : Cp p, 0 < x.1 ⟨g, j⟩ then h.choose else 1

private lemma orderPointTuple_pos {p n : ℕ} [Fact p.Prime] (x : OrderPoint p n)
    {j : Fin (n + 1)} (hex : ∃ g : Cp p, 0 < x.1 ⟨g, j⟩) : 0 < x.1 ⟨orderPointTuple x j, j⟩ := by
  classical simp [orderPointTuple, hex, hex.choose_spec]

private lemma orderPointTuple_unique {p n : ℕ} [Fact p.Prime] (x : OrderPoint p n)
    {g₁ g₂ : Cp p} {j : Fin (n + 1)} (h₁ : 0 < x.1 ⟨g₁, j⟩) (h₂ : 0 < x.1 ⟨g₂, j⟩) : g₁ = g₂ := by
  by_contra hne
  have hne' : (⟨g₁, j⟩ : LevelPoset p n) ≠ ⟨g₂, j⟩ := fun heq ↦ hne (congrArg LevelPoset.fst heq)
  rcases x.2.2.2 h₁ h₂ hne' with (heq | hlt) | (heq | hlt)
  exacts [hne' heq, lt_irrefl j hlt, hne' heq.symm, lt_irrefl j hlt]

private lemma exists_pos_of_sum_pos' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! hle
  linarith [Finset.sum_nonpos hle]

private noncomputable def realizationToJoin {p n : ℕ} [Fact p.Prime] (x : OrderPoint p n) :
    TopJoin.iteratedJoin n (Cp p) :=
  TopJoin.simplexQuot n (Cp p) (orderPointWeights x, orderPointTuple x)

private lemma continuous_realizationToJoin {p n : ℕ} [Fact p.Prime] :
    Continuous (realizationToJoin (p := p) (n := n)) := by
  let _ : NeZero p := cp_neZero
  rw [continuous_iff_isClosed]
  intro S hS
  let F : (Fin (n + 1) → Cp p) → Set (OrderPoint p n) := fun c ↦
    { x | ∀ (j : Fin (n + 1)) (g : Cp p), g ≠ c j → x.1 ⟨g, j⟩ = 0 }
  rw [show realizationToJoin (p := p) (n := n) ⁻¹' S = ⋃ c : Fin (n + 1) → Cp p, F c ∩
      ((fun x : OrderPoint p n ↦ TopJoin.simplexQuot n (Cp p) (orderPointWeights x, c)) ⁻¹' S) by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · refine fun hx ↦ ⟨orderPointTuple x, fun j g hne ↦ by_contra fun hnz ↦ hne ?_, hx⟩
      have hp := lt_of_le_of_ne (x.2.1 ⟨g, j⟩) (Ne.symm hnz)
      exact orderPointTuple_unique x hp (orderPointTuple_pos x ⟨g, hp⟩)
    · rintro ⟨c, hxc, hxS⟩
      rw [show realizationToJoin x = TopJoin.simplexQuot n (Cp p) (orderPointWeights x, c) from
        (TopJoin.simplexQuot_eq_iff n _ _ _ _).mpr ⟨rfl, fun j hj ↦ by
          rw [orderPointWeights_apply] at hj
          obtain ⟨g, _, hg_pos⟩ := exists_pos_of_sum_pos' Finset.univ hj
          exact (orderPointTuple_unique x hg_pos (orderPointTuple_pos x ⟨g, hg_pos⟩)).symm.trans
            (by_contra fun hne ↦ (ne_of_gt hg_pos) (hxc j g hne))⟩]
      exact hxS]
  refine isClosed_iUnion_of_finite fun c ↦ (?_ : IsClosed (F c)).inter (hS.preimage <|
    (TopJoin.continuous_simplexQuot n (Cp p)).comp
      (continuous_orderPointWeights.prodMk continuous_const))
  rw [show F c = ⋂ (j : Fin (n + 1)) (g : Cp p) (_ : g ≠ c j),
    { x : OrderPoint p n | x.1 ⟨g, j⟩ = 0 } by ext; simp [F]]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply (⟨g, j⟩ : LevelPoset p n)).comp continuous_subtype_val)
      continuous_const

private lemma realizationToJoin_smul {p n : ℕ} [Fact p.Prime] (g : Cp p) (x : OrderPoint p n) :
    realizationToJoin (g • x) = g • realizationToJoin x := by
  let _ : NeZero p := cp_neZero
  have hw : orderPointWeights (g • x) = orderPointWeights x := Convexity.StdSimplex.ext <|
    Finsupp.ext fun j ↦ by
      rw [orderPointWeights_apply, orderPointWeights_apply]
      exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun h : Cp p ↦ x.1 ⟨h, j⟩)
  change TopJoin.simplexQuot n (Cp p) (orderPointWeights (g • x), orderPointTuple (g • x)) =
    g • TopJoin.simplexQuot n (Cp p) (orderPointWeights x, orderPointTuple x)
  rw [← TopJoin.simplexQuot_smul, hw]
  refine (TopJoin.simplexQuot_eq_iff n _ _ _ _).mpr ⟨rfl, fun j hj ↦ ?_⟩
  rw [orderPointWeights_apply] at hj
  obtain ⟨h, _, hh_pos⟩ := exists_pos_of_sum_pos' Finset.univ hj
  have h2_val : 0 < (g • x).1 ⟨g * orderPointTuple x j, j⟩ := by
    simpa [rSmul, HSMul.hSMul, SMul.smul] using orderPointTuple_pos x ⟨h, hh_pos⟩
  exact orderPointTuple_unique (g • x) (orderPointTuple_pos (g • x) ⟨_, h2_val⟩) h2_val

private noncomputable def iterPhiPoint (p n r : ℕ) [Fact p.Prime]
    (u : IteratedLevelPoset p n r) : OrderPoint p n :=
  ⟨barycentricWeight p n r u, barycentricWeight_nonneg u, sum_barycentricWeight u,
    isChain_support_barycentricWeight u⟩

private lemma exists_subdiv_approx {p m n : ℕ} [Fact p.Prime]
    (f : EquivariantMap (Cp p) (TopJoin.iteratedJoin n (Cp p)) (TopJoin.iteratedJoin m (Cp p))) :
    ∃ (r : ℕ) (Φ : IteratedLevelPoset p n r → LevelPoset p m),
      (∀ (g : Cp p) (u : IteratedLevelPoset p n r), Φ (g • u) = g • Φ u) ∧
      (∀ ⦃u v : IteratedLevelPoset p n r⦄, u ≤ v ∨ v ≤ u → Φ u ≤ Φ v ∨ Φ v ≤ Φ u) := by
  classical
  let _ : NeZero p := cp_neZero
  let F : OrderPoint p n → TopJoin.iteratedJoin m (Cp p) := f ∘ realizationToJoin
  let U : LevelPoset p m → Set (OrderPoint p n) := fun v ↦ F ⁻¹' TopJoin.openStar m v.fst v.snd
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun (v : LevelPoset p m) ↦ (TopJoin.isOpen_openStar m v.fst v.snd).preimage
      (f.continuous.comp continuous_realizationToJoin)) (fun x _ ↦ by
      have hmem : F x ∈ ⋃ (j : Fin (m + 1)) (g : Cp p), TopJoin.openStar m g j := by
        rw [TopJoin.iUnion_openStar m (Cp p)]
        trivial
      obtain ⟨j, g, hxj⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion.mpr ⟨⟨g, j⟩, hxj⟩)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ_pos
    (show (n : ℝ) / ((n : ℝ) + 1) < 1 by rw [div_lt_one (by positivity)]; linarith)
  let rel : Setoid (IteratedLevelPoset p n r) :=
    MulAction.orbitRel (Cp p) (IteratedLevelPoset p n r)
  let repPhi : Quotient rel → LevelPoset p m := fun q ↦
    Classical.choose (hδ (iterPhiPoint p n r q.out) (Set.mem_univ _))
  have hex_smul : ∀ u : IteratedLevelPoset p n r, ∃ g : Cp p, g • (Quotient.mk rel u).out = u :=
    fun u ↦ Quotient.exact (Quotient.out_eq' (Quotient.mk rel u)).symm
  let Φ : IteratedLevelPoset p n r → LevelPoset p m := fun u ↦
    Classical.choose (hex_smul u) • repPhi (Quotient.mk rel u)
  have hΦ_ball : ∀ (w : IteratedLevelPoset p n r) (y : OrderPoint p n),
      y ∈ Metric.ball (iterPhiPoint p n r w) δ → y ∈ U (Φ w) := fun w y hy ↦ by
    let q := Quotient.mk rel w
    let g₀ := Classical.choose (hex_smul w)
    have hy' : g₀⁻¹ • y ∈ Metric.ball (iterPhiPoint p n r q.out) δ := by
      rw [Metric.mem_ball] at hy ⊢
      change dist (rSmul g₀⁻¹ y.1) (barycentricWeight p n r q.out) < δ
      rw [← dist_rSmul g₀, show rSmul g₀ (rSmul g₀⁻¹ y.1) = y.1 from funext fun v ↦ by
          change y.1 ((g₀⁻¹)⁻¹ • g₀⁻¹ • v) = y.1 v; rw [inv_inv, smul_inv_smul],
        show rSmul g₀ (barycentricWeight p n r q.out) = barycentricWeight p n r w from by
          ext v; rw [← Classical.choose_spec (hex_smul w), barycentricWeight_smul]]
      exact hy
    have hsmul := TopJoin.smul_mem_openStar g₀
      (Classical.choose_spec (hδ (iterPhiPoint p n r q.out) (Set.mem_univ _)) hy')
    have hF_smul : F (g₀⁻¹ • y) = g₀⁻¹ • F y := by
      change f (realizationToJoin (g₀⁻¹ • y)) = g₀⁻¹ • f (realizationToJoin y)
      rw [realizationToJoin_smul, f.map_smul]
    have hinv : g₀ • (g₀⁻¹ • F y) = F y := by
      obtain ⟨⟨w', a'⟩, ha'⟩ := TopJoin.surjective_simplexQuot m (Cp p) (F y)
      rw [← ha', ← TopJoin.simplexQuot_smul, ← TopJoin.simplexQuot_smul]
      congr 2
      ext i
      exact mul_inv_cancel_left g₀ (a' i)
    change F y ∈ TopJoin.openStar m (Φ w).fst (Φ w).snd
    have hsmul' : g₀ • F (g₀⁻¹ • y) ∈ TopJoin.openStar m (Φ w).fst (Φ w).snd := hsmul
    rw [hF_smul, hinv] at hsmul'
    exact hsmul'
  refine ⟨r, Φ, fun g u ↦ ?_, fun u v huv ↦ ?_⟩
  · have hq : Quotient.mk rel (g • u) = Quotient.mk rel u :=
      Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    let c₁ := Classical.choose (hex_smul u)
    let c₂ := Classical.choose (hex_smul (g • u))
    have hc₁ : c₁ • (Quotient.mk rel u).out = u := Classical.choose_spec (hex_smul u)
    have hc₂ : c₂ • (Quotient.mk rel u).out = g • u :=
      congrArg Quotient.out hq ▸ Classical.choose_spec (hex_smul (g • u))
    have hsame : c₂ = g * c₁ := eq_of_inv_mul_eq_one <| isFreeAction_iteratedLevelPoset p n r <| by
      have hact : c₂⁻¹ • (g * c₁) • (Quotient.mk rel u).out = (Quotient.mk rel u).out := by
        rw [mul_smul, hc₁, ← hc₂, inv_smul_smul]
      rwa [← mul_smul] at hact
    change c₂ • repPhi (Quotient.mk rel (g • u)) = g • (c₁ • repPhi (Quotient.mk rel u))
    rw [hq, hsame, mul_smul]
  · have hdist : dist (iterPhiPoint p n r v) (iterPhiPoint p n r u) < δ :=
      lt_of_le_of_lt (dist_barycentricWeight_le_of_comparable huv.symm) hr
    have hv_u := hΦ_ball u (iterPhiPoint p n r v) (Metric.mem_ball.mpr hdist)
    have hv_v := hΦ_ball v _ (Metric.mem_ball_self hδ_pos)
    rcases lt_trichotomy (Φ u).snd (Φ v).snd with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · have hfst : (Φ u).fst = (Φ v).fst := by_contra fun hne ↦
        Set.disjoint_left.mp (TopJoin.disjoint_openStar m hne (Φ v).snd) (heq ▸ hv_u) hv_v
      rcases hΦu : Φ u with ⟨f₁, s₁⟩
      rcases hΦv : Φ v with ⟨f₂, s₂⟩
      rw [hΦu, hΦv] at hfst heq
      cases hfst
      cases heq
      exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr hgt)

end RealizationApproximation

section PublicTheorems

private noncomputable def mapIteratedJoinCont {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
    (φ : A → B) : (n : ℕ) → C(TopJoin.iteratedJoin n A, TopJoin.iteratedJoin n B)
  | 0 => ContinuousMap.mk φ (continuous_of_discreteTopology (α := A) (β := B) (f := φ))
  | n + 1 => TopJoin.desc
      ((ContinuousMap.mk TopJoin.inl TopJoin.continuous_inl).comp (mapIteratedJoinCont φ n))
      ⟨TopJoin.inr ∘ φ, continuous_of_discreteTopology⟩
      ⟨fun p ↦ TopJoin.seg p.1 (mapIteratedJoinCont φ n p.2.1) (φ p.2.2),
        TopJoin.continuous_seg.comp (continuous_fst.prodMk
          (((mapIteratedJoinCont φ n).continuous.comp
            (continuous_fst.comp continuous_snd)).prodMk
            ((continuous_of_discreteTopology (f := φ)).comp
              (continuous_snd.comp continuous_snd))))⟩
      (fun _ _ ↦ TopJoin.seg_zero _ _) (fun _ _ ↦ TopJoin.seg_one _ _)

private lemma mapIteratedJoinCont_smul {A : Type u} {B : Type v}
    [Group A] [Group B] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] (φ : A →* B) (n : ℕ) (g : A)
    (z : TopJoin.iteratedJoin n A) :
    mapIteratedJoinCont φ n (g • z) = φ g • mapIteratedJoinCont φ n z := by
  induction n with
  | zero => exact map_mul φ g z
  | succ n ih =>
      induction z using TopJoin.ind with
      | hinl x => change TopJoin.inl (mapIteratedJoinCont φ n (g • x)) = _; rw [ih]; rfl
      | hinr y => change TopJoin.inr (φ (g * y)) = _; rw [map_mul]; rfl
      | hseg t x y =>
          change TopJoin.seg t (mapIteratedJoinCont φ n (g • x)) (φ (g * y)) = _
          rw [ih, map_mul]
          rfl

private lemma exists_prime_subgroup_equiv {G : Type u} [Group G]
    (htor : ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) :
    ∃ (p : ℕ) (_ : p.Prime) (H : Subgroup G), Nonempty (Multiplicative (ZMod p) ≃* H) := by
  obtain ⟨g, hg1, hfin⟩ := htor
  let d := orderOf g
  have hd_pos : 0 < d := orderOf_pos_iff.mpr hfin
  have hd_ne1 : d ≠ 1 := fun h ↦ hg1 (orderOf_eq_one_iff.mp h)
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd_ne1
  have hpd : p ∣ d := d.minFac_dvd
  have hdiv_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd_pos hpd) hp.pos
  have hdiv_lt : d / p < d := Nat.div_lt_self hd_pos hp.one_lt
  let a := g ^ (d / p)
  let H := Subgroup.zpowers a
  have hap : a ^ p = 1 := by
    change (g ^ (d / p)) ^ p = 1
    rw [← pow_mul, Nat.div_mul_cancel hpd]
    exact pow_orderOf_eq_one g
  have ha1 : a ≠ 1 := fun h ↦ absurd (orderOf_dvd_iff_pow_eq_one.mpr h)
    (Nat.not_dvd_of_pos_of_lt hdiv_pos hdiv_lt)
  have hoa : orderOf a = p := ((hp.dvd_iff_eq (orderOf_eq_one_iff.not.mpr ha1)).mp
    (orderOf_dvd_of_pow_eq_one hap)).symm
  let _ : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, hp, H, ⟨{
    toFun := fun k ↦ ⟨a ^ (Multiplicative.toAdd k).val,
      Subgroup.pow_mem (K := H) (Subgroup.mem_zpowers a) _⟩
    invFun := fun h ↦
      Multiplicative.ofAdd (Classical.choose (Subgroup.mem_zpowers_iff.mp h.2) : ℤ)
    left_inv := fun k ↦ by
      let n : ℕ := (Multiplicative.toAdd k).val
      have hk : a ^ n ∈ H := Subgroup.pow_mem (K := H) (Subgroup.mem_zpowers a) n
      let m : ℤ := Classical.choose (Subgroup.mem_zpowers_iff.mp hk)
      have hm : a ^ m = a ^ (n : ℤ) :=
        (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp hk)).trans (zpow_natCast a n).symm
      have hdvd : (p : ℤ) ∣ m - (n : ℤ) := hoa ▸ orderOf_dvd_iff_zpow_eq_one.mpr (by
        rw [zpow_sub, hm, mul_inv_cancel])
      have heq : (m : ZMod p) = (n : ZMod p) :=
        (((ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) m p).mpr (by
          simpa using neg_dvd.mpr hdvd)).symm).trans (by simp)
      apply Multiplicative.toAdd.injective
      change (m : ZMod p) = Multiplicative.toAdd k
      rw [heq]
      exact ZMod.natCast_zmod_val (Multiplicative.toAdd k)
    right_inv := fun h ↦ Subtype.ext <| by
      let m : ℤ := Classical.choose (Subgroup.mem_zpowers_iff.mp h.2)
      have hm : a ^ m = h.1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp h.2)
      have hm_eq : a ^ (m : ZMod p).val = a ^ m := by
        rw [← zpow_natCast, ZMod.val_intCast, ← hoa, zpow_mod_orderOf]
      change a ^ (m : ZMod p).val = h.1
      rw [hm_eq, hm]
    map_mul' := fun x y ↦ Subtype.ext <| by
      let nx := (Multiplicative.toAdd x).val
      let ny := (Multiplicative.toAdd y).val
      change a ^ (Multiplicative.toAdd (x * y)).val = a ^ nx * a ^ ny
      rw [toAdd_mul, ZMod.val_add, ← pow_add]
      exact (congrArg (a ^ ·) (congrArg ((nx + ny) % ·) hoa.symm)).trans
        (pow_mod_orderOf a (nx + ny)) }⟩⟩

private lemma topIndex_eq_of_isEmpty {G : Type u} [Group G] [TopologicalSpace G]
    (hstep : ∀ m : ℕ, IsEmpty (EquivariantMap G (TopJoin.iteratedJoin (m + 1) G)
      (TopJoin.iteratedJoin m G))) (n : ℕ) :
    EquivariantMap.topIndex G (TopJoin.iteratedJoin n G) = (n : ℕ∞) := by
  refine le_antisymm (EquivariantMap.topIndex_iteratedJoin_le G n) (le_of_not_gt fun hlt ↦ ?_)
  rcases n with _ | m
  · exact not_lt_of_ge (OrderBot.bot_le _) hlt
  · have hle : EquivariantMap.topIndex G (TopJoin.iteratedJoin (m + 1) G) ≤ (m : ℕ∞) :=
      ENat.lt_add_one_iff (ENat.natCast_ne_top m) |>.mp hlt
    obtain ⟨f⟩ := (EquivariantMap.topIndex_le_natCast_iff m).mp hle
    exact (hstep m).false f

namespace TopJoin

/-- **Dold's theorem for prime cyclic groups**: for any prime `p` and `m < n`, there is no
continuous `C_p`-equivariant map `TopJoin.iteratedJoin n C_p → TopJoin.iteratedJoin m C_p`. -/
theorem isEmpty_equivariantMap_iteratedJoin_zmod_prime {p m n : ℕ} [Fact p.Prime] (hmn : m < n) :
    IsEmpty (EquivariantMap (Multiplicative (ZMod p))
      (iteratedJoin n (Multiplicative (ZMod p))) (iteratedJoin m (Multiplicative (ZMod p)))) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨r, Φ, hΦ_smul, hΦ_comp⟩ := exists_subdiv_approx f
  exact false_of_equivariant_comparable_map hmn Φ hΦ_smul hΦ_comp

/-- **Dold's theorem for discrete groups containing a nontrivial element of finite order**: if a
discrete group `G` contains a nontrivial element of finite order and `m < n`, there is no
continuous `G`-equivariant map `TopJoin.iteratedJoin n G → TopJoin.iteratedJoin m G`. -/
theorem isEmpty_equivariantMap_iteratedJoin_of_torsion {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G]
    (htor : ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) {m n : ℕ} (hmn : m < n) :
    IsEmpty (EquivariantMap G (iteratedJoin n G) (iteratedJoin m G)) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨p, hp, H, ⟨e⟩⟩ := exists_prime_subgroup_equiv htor
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨fH⟩ := EquivariantMap.nonempty_equivariantMap_iteratedJoin_subgroup H ⟨f⟩
  exact (isEmpty_equivariantMap_iteratedJoin_zmod_prime hmn).false
    { toContinuousMap := (mapIteratedJoinCont e.symm m).comp
        (fH.toContinuousMap.comp (mapIteratedJoinCont e n))
      map_smul' := fun g z ↦ by
        change mapIteratedJoinCont e.symm.toMonoidHom m
            (fH (mapIteratedJoinCont e.toMonoidHom n (g • z))) =
          g • mapIteratedJoinCont e.symm.toMonoidHom m (fH (mapIteratedJoinCont e.toMonoidHom n z))
        rw [mapIteratedJoinCont_smul e.toMonoidHom, fH.map_smul,
          mapIteratedJoinCont_smul e.symm.toMonoidHom]
        simp }

/-- **Dold's theorem for nontrivial finite discrete groups**: for any nontrivial finite discrete
group `G` and `m < n`, there is no continuous `G`-equivariant map
`TopJoin.iteratedJoin n G → TopJoin.iteratedJoin m G`. -/
theorem isEmpty_equivariantMap_iteratedJoin_of_finite {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [Finite G] [Nontrivial G] {m n : ℕ} (hmn : m < n) :
    IsEmpty (EquivariantMap G (iteratedJoin n G) (iteratedJoin m G)) :=
  let ⟨g, hg⟩ := exists_ne (1 : G)
  isEmpty_equivariantMap_iteratedJoin_of_torsion ⟨g, hg, isOfFinOrder_of_finite g⟩ hmn

end TopJoin

namespace EquivariantMap

/-- Exact equivariant topological index `ind_{C_p}(E_n C_p) = n` for a prime `p`. -/
theorem topIndex_iteratedJoin_zmod_prime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    topIndex (Multiplicative (ZMod p)) (TopJoin.iteratedJoin n (Multiplicative (ZMod p))) =
      (n : ℕ∞) :=
  topIndex_eq_of_isEmpty (fun m ↦
    TopJoin.isEmpty_equivariantMap_iteratedJoin_zmod_prime (Nat.lt_succ_self m)) n

/-- Exact equivariant topological index `ind_G(E_n G) = n` for any discrete group `G` containing a
nontrivial element of finite order. -/
theorem topIndex_iteratedJoin_of_torsion {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (htor : ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) (n : ℕ) :
    topIndex G (TopJoin.iteratedJoin n G) = (n : ℕ∞) :=
  topIndex_eq_of_isEmpty (fun m ↦
    TopJoin.isEmpty_equivariantMap_iteratedJoin_of_torsion htor (Nat.lt_succ_self m)) n

/-- Exact equivariant topological index `ind_G(E_n G) = n` for any nontrivial finite discrete
group `G`. -/
theorem topIndex_iteratedJoin_of_finite (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [Nontrivial G] (n : ℕ) :
    topIndex G (TopJoin.iteratedJoin n G) = (n : ℕ∞) :=
  let ⟨g, hg⟩ := exists_ne (1 : G)
  topIndex_iteratedJoin_of_torsion ⟨g, hg, isOfFinOrder_of_finite g⟩ n

end EquivariantMap

end PublicTheorems
