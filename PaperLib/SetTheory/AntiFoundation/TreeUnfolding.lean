module

public import PaperLib.SetTheory.AntiFoundation.ClassicalAxioms

/-!
# Tree Unfoldings, Tree Equivalence, and Scott's Anti-Foundation Axiom

Develops tree unfoldings $G^t$, tree equivalence $\cong^t$, and Scott's anti-foundation axiom
$\mathrm{SAFA}$ inside any model `(V : Type u) [Language.set.Structure V]` of `zfcMinusTheory`:

1. **Rooted paths & tree unfoldings**: `IsRootedGraphPath`, `treeUnfold` ($G^t$),
   `treeUnfold_def`, `isAPG_treeUnfold`, `hasParentlessPoint_treeUnfold`, and
   `isGraphIso_descSubgraph_treeUnfold`.
2. **Tree equivalence (`treeIso`, $\cong^t$)**: `isRegularGraphRel_treeIso`,
   `isBisimGraphRel_treeIso`, and `maxBisim_of_treeIso`.
3. **Syntactic formulas & $\mathrm{SAFA}$**: `BoundedFormula.isRootedGraphPathB`,
   `BoundedFormula.eqTreeUnfoldB`, `BoundedFormula.treeIsoB`, `UniformFODef.isRootedGraphPath`,
   `UniformFODef.eq_treeUnfold`, `UniformFODef.treeIso`, `SAFA`, `safaSentence`,
   `isNormalAFA_of_safa`, and `zfset_treeUnfold_witnesses`.
-/

public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Rooted finite paths and tree unfoldings -/

section RootedPathsAndTreeUnfold

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma eq_emptySet_of_mem_succ_empty {k : V} (hk : k ∈ₛ succSet hV (emptySet hV)) :
    k = emptySet hV :=
  ((setMem_succSet_iff hV).mp hk).elim (fun h ↦ (not_setMem_emptySet hV k h).elim) id

private lemma omegaSet_succ_mem_succ_iff {k n : V} (hn : n ∈ₛ omegaSet hV) :
    succSet hV k ∈ₛ succSet hV n ↔ k ∈ₛ n :=
  ⟨fun h ↦ ((setMem_succSet_iff hV).mp h).elim (fun hlt ↦ mem_omegaSet_isTransitiveSet hV hn
      _ hlt _ ((setMem_succSet_iff hV).mpr (Or.inr rfl)))
    (fun heq ↦ heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)),
   fun hk ↦ (setMem_succSet_iff hV).mpr (omegaSet_succ_mem_or_eq hV hn hk)⟩

private lemma omegaSet_succ_subset_succ {k n : V} (hn : n ∈ₛ omegaSet hV)
    (hk : k ∈ₛ succSet hV n) : ∀ j : V, j ∈ₛ succSet hV k → j ∈ₛ succSet hV n := fun j hj ↦
  ((setMem_succSet_iff hV).mp hj).elim (fun hjk ↦ (setMem_succSet_iff hV).mpr (Or.inl
    (((setMem_succSet_iff hV).mp hk).elim (mem_omegaSet_isTransitiveSet hV hn k · j hjk)
      (· ▸ hjk)))) (· ▸ hk)

private lemma omegaSet_zero_mem_of_ne {n : V} (hn : n ∈ₛ omegaSet hV) (hne : n ≠ emptySet hV) :
    emptySet hV ∈ₛ n :=
  (mem_omegaSet_trichotomy hV (emptySet_mem_omegaSet hV) hn).elim id fun h ↦
    h.elim (fun heq ↦ (hne heq.symm).elim) (fun hlt ↦ (not_setMem_emptySet hV n hlt).elim)

private lemma restrictFn_isMapInto {v a b a' : V} (hv : IsMapInto hV v a b)
    (hsub : ∀ x : V, x ∈ₛ a' → x ∈ₛ a) : IsMapInto hV (restrictFn hV v a') a' b := by
  refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hpv, x, y₀, hxa', rfl⟩ := (setMem_restrictFn_iff hV).mp hp
    obtain ⟨_, _, _, hyb, heq⟩ := ((isMapInto_iff hV).mp hv).1 _ hpv
    exact ⟨x, y₀, hxa', ((kuratowskiPair_inj hV).mp heq).2 ▸ hyb, rfl⟩
  · have hm := (fnApp_mem_of_isMapInto hV hv (hsub x hx)).1
    exact ⟨fnApp hV v x, (setMem_restrictFn_iff hV).mpr ⟨hm, x, _, hx, rfl⟩, fun y hy ↦
      (isMapInto_isFn hV hv).2 x y _ ((setMem_restrictFn_iff hV).mp hy).1 hm⟩

private lemma fnApp_restrictFn_of_mem {v a b a' x : V} (hv : IsMapInto hV v a b)
    (hsub : ∀ z : V, z ∈ₛ a' → z ∈ₛ a) (hx : x ∈ₛ a') :
    fnApp hV (restrictFn hV v a') x = fnApp hV v x :=
  fnApp_eq_of_mem hV (isMapInto_isFn hV (restrictFn_isMapInto hV hv hsub))
    ((setMem_restrictFn_iff hV).mpr ⟨(fnApp_mem_of_isMapInto hV hv (hsub x hx)).1, x, _, hx, rfl⟩)

private lemma isMapInto_subset_iff_fnApp {v₁ v₂ a₁ a₂ b₁ b₂ : V}
    (hv₁ : IsMapInto hV v₁ a₁ b₁) (hv₂ : IsMapInto hV v₂ a₂ b₂)
    (hsub : ∀ x : V, x ∈ₛ a₁ → x ∈ₛ a₂) :
    (∀ p : V, p ∈ₛ v₁ → p ∈ₛ v₂) ↔ ∀ x : V, x ∈ₛ a₁ → fnApp hV v₁ x = fnApp hV v₂ x := by
  refine ⟨fun hv x hx ↦ (fnApp_eq_of_mem hV (isMapInto_isFn hV hv₂)
      (hv _ (fnApp_mem_of_isMapInto hV hv₁ hx).1)).symm, fun hfn p hp ↦ ?_⟩
  obtain ⟨x, y, hx, -, rfl⟩ := ((isMapInto_iff hV).mp hv₁).1 p hp
  rw [(fnApp_eq_of_mem hV (isMapInto_isFn hV hv₁) hp).symm, hfn x hx]
  exact (fnApp_mem_of_isMapInto hV hv₂ (hsub x hx)).1

/-- A rooted finite path in `g`: a Kuratowski pair `kuratowskiPair hV n v` where `n ∈ₛ ω^V`
and `v : S(n) → V_g` is a directed path in `g` starting at `graphPoint hV g`. -/
def IsRootedGraphPath (g q : V) : Prop :=
  ∃ n v : V, q = kuratowskiPair hV n v ∧
    IsGraphPath hV g n (graphPoint hV g) (fnApp hV v n) v

/-- Characterization of `IsRootedGraphPath`. -/
theorem isRootedGraphPath_iff {g q : V} :
    IsRootedGraphPath hV g q ↔
      ∃ n v : V, q = kuratowskiPair hV n v ∧
        IsGraphPath hV g n (graphPoint hV g) (fnApp hV v n) v := Iff.rfl

/-- Characterization of `IsRootedGraphPath` using an explicit endpoint `b : V`. -/
theorem isRootedGraphPath_iff_exists_endpoint {g q : V} :
    IsRootedGraphPath hV g q ↔
      ∃ n v b : V, q = kuratowskiPair hV n v ∧ IsGraphPath hV g n (graphPoint hV g) b v :=
  ⟨fun ⟨n, v, h, hp⟩ ↦ ⟨n, v, fnApp hV v n, h, hp⟩,
   fun ⟨n, v, _, h, hp⟩ ↦ ⟨n, v, h, hp.2.2.2.1.symm ▸ hp⟩⟩

@[simp]
theorem isRootedGraphPath_kuratowskiPair_iff {g n v : V} :
    IsRootedGraphPath hV g (kuratowskiPair hV n v) ↔
      IsGraphPath hV g n (graphPoint hV g) (fnApp hV v n) v :=
  ⟨fun ⟨_, _, heq, hp⟩ ↦ by obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq; exact hp,
   fun hp ↦ ⟨n, v, rfl, hp⟩⟩

end RootedPathsAndTreeUnfold

namespace BoundedFormula

private def isRootedGraphPathB2 : Language.set.BoundedFormula Empty 2 :=
  letExistsB (eqGraphPointB (Fin.last 2) (0 : Fin 2).castSucc)
    ((((isPairB (1 : Fin 2).castSucc.castSucc.castSucc.castSucc (Fin.last 3).castSucc.castSucc
          (Fin.last 4).castSucc ⊓
        isGraphPathB (0 : Fin 2).castSucc.castSucc.castSucc.castSucc
          (Fin.last 3).castSucc.castSucc (Fin.last 2).castSucc.castSucc.castSucc
          (Fin.last 5) (Fin.last 4).castSucc).ex).ex).ex)

/-- Universe-free formula asserting `IsRootedGraphPath hV (xs g) (xs q)`. -/
def isRootedGraphPathB {n : ℕ} (g q : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 isRootedGraphPathB2 g q

@[simp]
theorem realize_isRootedGraphPathB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g q : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isRootedGraphPathB g q).Realize v xs ↔ IsRootedGraphPath hV (xs g) (xs q) := by
  simp only [isRootedGraphPathB, realize_plug2, isRootedGraphPathB2, realize_letExistsB,
    realize_eqGraphPointB hV, realize_ex, realize_inf, realize_isPairB_iff_isKuratowskiPair,
    realize_isGraphPathB hV, isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, isRootedGraphPath_iff_exists_endpoint]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨graphPoint hV (xs g), rfl, h⟩⟩

private def isTreeUnfoldEdgePairB1 : Language.set.BoundedFormula Empty 1 :=
  let p7 : Fin 7 := (0 : Fin 1).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let q1_7 : Fin 7 := (Fin.last 1).castSucc.castSucc.castSucc.castSucc.castSucc
  let q2_7 : Fin 7 := (Fin.last 2).castSucc.castSucc.castSucc.castSucc
  let n1_7 : Fin 7 := (Fin.last 3).castSucc.castSucc.castSucc
  let v1_7 : Fin 7 := (Fin.last 4).castSucc.castSucc
  let n2_7 : Fin 7 := (Fin.last 5).castSucc
  ((((((isPairB p7 q1_7 q2_7 ⊓ isPairB q1_7 n1_7 v1_7 ⊓ isPairB q2_7 n2_7 (Fin.last 6) ⊓
    isSuccB n2_7 n1_7 ⊓ isSubsetB v1_7 (Fin.last 6)).ex).ex).ex).ex).ex).ex

/-- Universe-free formula asserting `xs p` is an edge pair `((n₁, v₁), (S(n₁), v₂))` with
`v₁ ⊆ v₂`. -/
def isTreeUnfoldEdgePairB {n : ℕ} (p : Fin n) : Language.set.BoundedFormula Empty n :=
  plug1 isTreeUnfoldEdgePairB1 p

@[simp]
theorem realize_isTreeUnfoldEdgePairB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (p : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isTreeUnfoldEdgePairB p).Realize v xs ↔
      ∃ q₁ q₂ n₁ v₁ v₂ : V,
        xs p = kuratowskiPair hV q₁ q₂ ∧ q₁ = kuratowskiPair hV n₁ v₁ ∧
        q₂ = kuratowskiPair hV (succSet hV n₁) v₂ ∧ ∀ z : V, z ∈ₛ v₁ → z ∈ₛ v₂ := by
  simp only [isTreeUnfoldEdgePairB, realize_plug1, isTreeUnfoldEdgePairB1, realize_ex,
    realize_inf, realize_isPairB_iff_isKuratowskiPair, realize_isSuccB, realize_isSubsetB,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
  exact ⟨fun ⟨q₁, q₂, n₁, v₁, _, v₂, ⟨⟨⟨⟨hp, hq₁⟩, hq₂⟩, hn₂⟩, hsub⟩⟩ ↦ ⟨q₁, q₂, n₁, v₁, v₂,
      hp, hq₁, (ext_of_model hV fun z ↦ (hn₂ z).trans (setMem_succSet_iff hV).symm) ▸ hq₂, hsub⟩,
    fun ⟨q₁, q₂, n₁, v₁, v₂, hp, hq₁, hq₂, hsub⟩ ↦ ⟨q₁, q₂, n₁, v₁, succSet hV n₁, v₂,
      ⟨⟨⟨⟨hp, hq₁⟩, hq₂⟩, fun _ ↦ setMem_succSet_iff hV⟩, hsub⟩⟩⟩

end BoundedFormula

section TreeUnfoldDef

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- The tree unfolding $G^t$ (`treeUnfold hV g`) of a pointed directed graph `g`: vertices are
rooted finite paths `(n, v)` in `g`, edges connect `(n, v)` to one-step extensions `(S(n), w)`,
and the point is the 0-step trivial path `(0, {(0, p_g)})`. -/
noncomputable def treeUnfold (g : V) : V :=
  let box := cartProd hV (omegaSet hV)
    (powersetSet hV (cartProd hV (omegaSet hV) (graphVert hV g)))
  let vert := sepFormulaSet hV (BoundedFormula.isRootedGraphPathB 0 2) ![g] box
  let edge := sepFormulaSet hV (BoundedFormula.isTreeUnfoldEdgePairB (Fin.last 1)) ![]
    (cartProd hV vert vert)
  mkGraph hV vert edge (kuratowskiPair hV (emptySet hV)
    (singletonSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g))))

/-- Definitional equation for `treeUnfold`. -/
theorem treeUnfold_def (g : V) :
    treeUnfold hV g =
      let box := cartProd hV (omegaSet hV)
        (powersetSet hV (cartProd hV (omegaSet hV) (graphVert hV g)))
      let vert := sepFormulaSet hV (BoundedFormula.isRootedGraphPathB 0 2) ![g] box
      let edge := sepFormulaSet hV (BoundedFormula.isTreeUnfoldEdgePairB (Fin.last 1)) ![]
        (cartProd hV vert vert)
      mkGraph hV vert edge (kuratowskiPair hV (emptySet hV)
        (singletonSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g)))) := by
  rw [treeUnfold]

@[simp]
theorem graphPoint_treeUnfold (g : V) :
    graphPoint hV (treeUnfold hV g) = kuratowskiPair hV (emptySet hV)
      (singletonSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g))) := by
  rw [treeUnfold_def, graphPoint_mkGraph]

@[simp]
theorem setMem_graphVert_treeUnfold_iff {g q : V} :
    q ∈ₛ graphVert hV (treeUnfold hV g) ↔ IsRootedGraphPath hV g q := by
  rw [treeUnfold_def, graphVert_mkGraph, setMem_sepFormulaSet_iff]
  simp only [BoundedFormula.realize_isRootedGraphPathB hV]
  refine ⟨fun h ↦ h.2, fun hq ↦ ⟨?_, hq⟩⟩
  obtain ⟨n, v, rfl, hn, hvMap, -⟩ := hq
  refine (setMem_cartProd_iff hV).mpr ⟨n, v, hn, (setMem_powersetSet_iff hV).mpr fun p hp ↦ ?_,
    rfl⟩
  obtain ⟨k, y, hk, hy, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hp
  exact (setMem_cartProd_iff hV).mpr
    ⟨k, y, isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn) k hk, hy, rfl⟩

@[simp]
theorem kuratowskiPair_mem_graphEdge_treeUnfold_iff {g q₁ q₂ : V} :
    kuratowskiPair hV q₁ q₂ ∈ₛ graphEdge hV (treeUnfold hV g) ↔
      IsRootedGraphPath hV g q₁ ∧ IsRootedGraphPath hV g q₂ ∧
        ∃ n₁ v₁ v₂ : V, q₁ = kuratowskiPair hV n₁ v₁ ∧
          q₂ = kuratowskiPair hV (succSet hV n₁) v₂ ∧ ∀ p : V, p ∈ₛ v₁ → p ∈ₛ v₂ := by
  rw [treeUnfold_def, graphEdge_mkGraph, setMem_sepFormulaSet_iff, setMem_cartProd_iff]
  simp only [BoundedFormula.realize_isTreeUnfoldEdgePairB hV]
  refine ⟨fun ⟨⟨_, _, ha₁, ha₂, heq₁⟩, _, _, n₁, v₁, v₂, heq₂, hq₁, hq₂, hsub⟩ ↦ by
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq₁
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq₂
    simp only [setMem_sepFormulaSet_iff, BoundedFormula.realize_isRootedGraphPathB hV] at ha₁ ha₂
    exact ⟨ha₁.2, ha₂.2, n₁, v₁, v₂, hq₁, hq₂, hsub⟩,
    fun ⟨hq₁, hq₂, n₁, v₁, v₂, hq₁_eq, hq₂_eq, hsub⟩ ↦ by
      have hv₁ := (setMem_graphVert_treeUnfold_iff hV).mpr hq₁
      have hv₂ := (setMem_graphVert_treeUnfold_iff hV).mpr hq₂
      rw [treeUnfold_def, graphVert_mkGraph] at hv₁ hv₂
      exact ⟨⟨q₁, q₂, hv₁, hv₂, rfl⟩, q₁, q₂, n₁, v₁, v₂, rfl, hq₁_eq, hq₂_eq, hsub⟩⟩

private lemma mkGraph_treeUnfold (g : V) :
    treeUnfold hV g = mkGraph hV (graphVert hV (treeUnfold hV g))
      (graphEdge hV (treeUnfold hV g)) (graphPoint hV (treeUnfold hV g)) := by
  rw [treeUnfold_def, graphVert_mkGraph, graphEdge_mkGraph, graphPoint_mkGraph]

private lemma point_mem_graphVert_treeUnfold {g : V} (hg : IsDirectedGraph hV g) :
    graphPoint hV (treeUnfold hV g) ∈ₛ graphVert hV (treeUnfold hV g) := by
  rw [graphPoint_treeUnfold, setMem_graphVert_treeUnfold_iff,
    isRootedGraphPath_kuratowskiPair_iff]
  have hv0 : IsMapInto hV (singletonSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g)))
      (succSet hV (emptySet hV)) (graphVert hV g) :=
    (isMapInto_iff hV).mpr ⟨fun p hp ↦ ⟨emptySet hV, graphPoint hV g, (setMem_succSet_iff hV).mpr
        (Or.inr rfl), hg.point_mem, (setMem_singletonSet_iff hV).mp hp⟩, fun k hk ↦ by
      rw [eq_emptySet_of_mem_succ_empty hV hk]
      exact ⟨graphPoint hV g, (setMem_singletonSet_iff hV).mpr rfl, fun y hy ↦
        ((kuratowskiPair_inj hV).mp ((setMem_singletonSet_iff hV).mp hy)).2⟩⟩
  exact ⟨emptySet_mem_omegaSet hV, hv0,
    fnApp_eq_of_mem hV (isMapInto_isFn hV hv0) ((setMem_singletonSet_iff hV).mpr rfl),
    rfl, fun k hk ↦ (not_setMem_emptySet hV k hk).elim⟩

/-- `treeUnfold hV g` is a pointed directed graph whenever `g` is a pointed directed graph. -/
theorem isDirectedGraph_treeUnfold {g : V} (hg : IsDirectedGraph hV g) :
    IsDirectedGraph hV (treeUnfold hV g) := by
  rw [mkGraph_treeUnfold]
  refine isDirectedGraph_mkGraph hV ((isRelOn_iff hV).mpr fun p hp ↦ ?_)
    (point_mem_graphVert_treeUnfold hV hg)
  rw [treeUnfold_def, graphEdge_mkGraph, setMem_sepFormulaSet_iff, setMem_cartProd_iff] at hp
  obtain ⟨⟨q₁, q₂, h1, h2, rfl⟩, -⟩ := hp
  rw [treeUnfold_def, graphVert_mkGraph]; exact ⟨q₁, q₂, h1, h2, rfl⟩

/-- The tree unfolding `treeUnfold hV g` of any APG `g` is an APG. -/
theorem isAPG_treeUnfold {g : V} (hg : IsAPG hV g) : IsAPG hV (treeUnfold hV g) := by
  refine ⟨isDirectedGraph_treeUnfold hV hg.isDirectedGraph, fun q hq ↦ ?_⟩
  obtain ⟨n, v, rfl, hn, hvMap, hv0, -, hvEdge⟩ := (setMem_graphVert_treeUnfold_iff hV).mp hq
  have hP : FODefOn V (fun xs : Fin 3 → V ↦ xs 2 = kuratowskiPair hV (xs 1)
      (kuratowskiPair hV (xs 1) (restrictFn hV (xs 0) (succSet hV (xs 1))))) :=
    (UniformFODef.letUnique₁ (fun _ _ hV ys ↦ succSet hV (ys 1)) (UniformFODef.eq_succSet 3 1)
      (UniformFODef.letUnique₁ (fun _ _ hV zs ↦ restrictFn hV (zs 0) (zs 3))
        (UniformFODef.eq_restrictFn 4 0 3)
        (UniformFODef.letUnique₁ (fun _ _ hV ws ↦ kuratowskiPair hV (ws 1) (ws 4))
          (UniformFODef.eq_kuratowskiPair 5 1 4)
          (UniformFODef.eq_kuratowskiPair 2 1 5)))).foDefOn V hV
  let rhs (x : V) := kuratowskiPair hV x (kuratowskiPair hV x (restrictFn hV v (succSet hV x)))
  let w := FODefOn.imageSet hV hP ![v] (succSet hV n) fun x _ y₁ y₂ h1 h2 ↦ by
    change y₁ = rhs x at h1; change y₂ = rhs x at h2; exact h1.trans h2.symm
  have hw_mem : ∀ k y : V, kuratowskiPair hV k y ∈ₛ w ↔
      k ∈ₛ succSet hV n ∧ y = kuratowskiPair hV k (restrictFn hV v (succSet hV k)) := by
    intro k y; dsimp only [w]; rw [FODefOn.setMem_imageSet_iff]
    refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun ⟨hk, heq⟩ ↦ ⟨k, hk, heq ▸ rfl⟩⟩
    change kuratowskiPair hV k y = rhs x at heq
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq; exact ⟨hx, rfl⟩
  have hprefix : ∀ k : V, k ∈ₛ succSet hV n →
      IsRootedGraphPath hV g (kuratowskiPair hV k (restrictFn hV v (succSet hV k))) :=
    fun k hk ↦ (isRootedGraphPath_kuratowskiPair_iff hV).mpr (by
      have hk_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn) k hk
      have hsub := omegaSet_succ_subset_succ hV hn hk
      refine ⟨hk_om, restrictFn_isMapInto hV hvMap hsub,
        by rw [fnApp_restrictFn_of_mem hV hvMap hsub (omegaSet_zero_mem_succ hV hk_om), hv0],
        rfl, fun j hj ↦ ?_⟩
      have hj_sn : j ∈ₛ n := ((setMem_succSet_iff hV).mp hk).elim
        (fun hkn ↦ mem_omegaSet_isTransitiveSet hV hn k hkn j hj) (fun heq ↦ heq ▸ hj)
      rw [fnApp_restrictFn_of_mem hV hvMap hsub ((setMem_succSet_iff hV).mpr (Or.inl hj)),
        fnApp_restrictFn_of_mem hV hvMap hsub ((omegaSet_succ_mem_succ_iff hV hk_om).mpr hj)]
      exact hvEdge j hj_sn)
  have hwMap : IsMapInto hV w (succSet hV n) (graphVert hV (treeUnfold hV g)) :=
    (isMapInto_iff hV).mpr ⟨fun _ hp ↦ by
      obtain ⟨k, hk, heq⟩ := FODefOn.setMem_imageSet_iff.mp hp
      exact ⟨k, _, hk, (setMem_graphVert_treeUnfold_iff hV).mpr (hprefix k hk), heq⟩,
    fun k hk ↦ ⟨_, (hw_mem k _).mpr ⟨hk, rfl⟩, fun y hy ↦ ((hw_mem k y).mp hy).2⟩⟩
  have hw_app : ∀ k : V, k ∈ₛ succSet hV n →
      fnApp hV w k = kuratowskiPair hV k (restrictFn hV v (succSet hV k)) := fun k hk ↦
    fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap) ((hw_mem k _).mpr ⟨hk, rfl⟩)
  refine ⟨n, w, hn, hwMap, ?_, by
      rw [hw_app n ((setMem_succSet_iff hV).mpr (Or.inr rfl)), isMapInto_ext hV
        (restrictFn_isMapInto hV hvMap fun _ h ↦ h) hvMap
        fun _ hx ↦ fnApp_restrictFn_of_mem hV hvMap (fun _ h ↦ h) hx],
    fun k hk ↦ ?_⟩
  · rw [hw_app (emptySet hV) (omegaSet_zero_mem_succ hV hn), graphPoint_treeUnfold]; congr 1
    refine ext_of_model hV fun p ↦ ?_; rw [setMem_restrictFn_iff, setMem_singletonSet_iff]
    refine ⟨fun ⟨hpv, _, _, hx, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨hv0 ▸ (fnApp_mem_of_isMapInto hV hvMap
      (omegaSet_zero_mem_succ hV hn)).1, emptySet hV, _,
      (setMem_succSet_iff hV).mpr (Or.inr rfl), rfl⟩⟩
    rw [h, eq_emptySet_of_mem_succ_empty hV hx] at hpv ⊢
    rw [← hv0, fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hpv]
  · have hk_sn : k ∈ₛ succSet hV n := (setMem_succSet_iff hV).mpr (Or.inl hk)
    have hsk_sn := (omegaSet_succ_mem_succ_iff hV hn).mpr hk
    rw [hw_app k hk_sn, hw_app (succSet hV k) hsk_sn, kuratowskiPair_mem_graphEdge_treeUnfold_iff]
    refine ⟨hprefix k hk_sn, hprefix _ hsk_sn, k, _, _, rfl, rfl, fun p hp ↦ ?_⟩
    obtain ⟨hpv, x, y, hx, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
    exact (setMem_restrictFn_iff hV).mpr ⟨hpv, x, y, (setMem_succSet_iff hV).mpr (Or.inl hx), rfl⟩

/-- `treeUnfold hV g` always has a parentless distinguished point. -/
theorem hasParentlessPoint_treeUnfold (g : V) : HasParentlessPoint hV (treeUnfold hV g) := by
  rw [hasParentlessPoint_iff]; rintro ⟨u, -, hed⟩
  rw [graphPoint_treeUnfold, kuratowskiPair_mem_graphEdge_treeUnfold_iff] at hed
  obtain ⟨_, _, n₁, _, _, _, heq, _⟩ := hed
  exact not_setMem_emptySet hV n₁
    (((kuratowskiPair_inj hV).mp heq).1.symm ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl))

end TreeUnfoldDef

/-! ### 2. Internal $\omega$-addition and descendant subgraphs of $G^t$ -/

section OmegaAdd

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private def IsAddFn (n f : V) : Prop :=
  IsFn hV f ∧
    (∀ p : V, p ∈ₛ f → ∃ k y : V, k ∈ₛ omegaSet hV ∧ p = kuratowskiPair hV k y) ∧
    (∀ k : V, k ∈ₛ omegaSet hV → ∃ y : V, kuratowskiPair hV k y ∈ₛ f) ∧
    fnApp hV f (emptySet hV) = n ∧
    ∀ k : V, k ∈ₛ omegaSet hV → fnApp hV f (succSet hV k) = succSet hV (fnApp hV f k)

private lemma exists_addFn (n : V) : ∃! f : V, IsAddFn hV n f :=
  exists_omegaSeq_of_formula hV (FODefOn.eq_succSet hV 2 1) Fin.elim0 n fun _ _ y ↦
    ⟨succSet hV y, rfl, fun _ hz ↦ hz⟩

private noncomputable def addFn (n : V) : V := Classical.choose (exists_addFn hV n).exists

private noncomputable def addOmega (n k : V) : V := fnApp hV (addFn hV n) k

private lemma addFn_spec (n : V) : IsAddFn hV n (addFn hV n) :=
  Classical.choose_spec (exists_addFn hV n).exists

private lemma addOmega_zero (n : V) : addOmega hV n (emptySet hV) = n := (addFn_spec hV n).2.2.2.1

private lemma addOmega_succ (n : V) {k : V} (hk : k ∈ₛ omegaSet hV) :
    addOmega hV n (succSet hV k) = succSet hV (addOmega hV n k) := (addFn_spec hV n).2.2.2.2 k hk

private lemma kuratowskiPair_mem_addFn_iff {n k y : V} (hk : k ∈ₛ omegaSet hV) :
    kuratowskiPair hV k y ∈ₛ addFn hV n ↔ addOmega hV n k = y :=
  (fnApp_eq_iff hV (addFn_spec hV n).1 ((addFn_spec hV n).2.2.1 k hk)).symm

private lemma addOmega_mem_addFn {n k : V} (hk : k ∈ₛ omegaSet hV) :
    kuratowskiPair hV k (addOmega hV n k) ∈ₛ addFn hV n :=
  (kuratowskiPair_mem_addFn_iff hV hk).mpr rfl

private lemma addOmega_mem_omegaSet {n k : V} (hn : n ∈ₛ omegaSet hV) (hk : k ∈ₛ omegaSet hV) :
    addOmega hV n k ∈ₛ omegaSet hV := by
  have hP : FODefOn V (fun xs : Fin 2 → V ↦
      ∃ y : V, kuratowskiPair hV (xs 1) y ∈ₛ xs 0 ∧ y ∈ₛ omegaSet hV) :=
    FODefOn.ex ((FODefOn.mem_kuratowskiPair hV 0 1 2).and
      ((UniformFODef.mem_omegaSet 2).foDefOn V hV))
  obtain ⟨y, hy, _⟩ := omegaSet_induction₁ hV
    (fun f j ↦ ∃ y : V, kuratowskiPair hV j y ∈ₛ f ∧ y ∈ₛ omegaSet hV) hP (addFn hV n)
    ⟨n, (kuratowskiPair_mem_addFn_iff hV (emptySet_mem_omegaSet hV)).mpr (addOmega_zero hV n), hn⟩
    (fun j hj ⟨y, hy, hy_om⟩ ↦ ⟨addOmega hV n (succSet hV j),
      addOmega_mem_addFn hV (succSet_mem_omegaSet hV hj), by
        rw [addOmega_succ hV n hj, (kuratowskiPair_mem_addFn_iff hV hj).mp hy]
        exact succSet_mem_omegaSet hV hy_om⟩) k hk
  rwa [(kuratowskiPair_mem_addFn_iff hV hk).mp hy]

private lemma addOmega_mem_of_mem (n : V) {k₁ k₂ : V} (hk₁ : k₁ ∈ₛ omegaSet hV)
    (hk₂ : k₂ ∈ₛ omegaSet hV) (hlt : k₁ ∈ₛ k₂) : addOmega hV n k₁ ∈ₛ addOmega hV n k₂ := by
  have hP : FODefOn V (fun xs : Fin 3 → V ↦ xs 1 ∈ₛ xs 2 → ∃ z₁ z₂ : V,
      kuratowskiPair hV (xs 1) z₁ ∈ₛ xs 0 ∧ kuratowskiPair hV (xs 2) z₂ ∈ₛ xs 0 ∧ z₁ ∈ₛ z₂) :=
    (FODefOn.of_mem 1 2).imp (FODefOn.ex (FODefOn.ex ((FODefOn.mem_kuratowskiPair hV 0 1 3).and
      ((FODefOn.mem_kuratowskiPair hV 0 2 4).and (FODefOn.of_mem 3 4)))))
  obtain ⟨z₁, z₂, hz₁, hz₂, _⟩ := omegaSet_induction₂ hV
    (fun f a b ↦ a ∈ₛ b → ∃ z₁ z₂ : V,
      kuratowskiPair hV a z₁ ∈ₛ f ∧ kuratowskiPair hV b z₂ ∈ₛ f ∧ z₁ ∈ₛ z₂)
    hP (addFn hV n) k₁ (fun h0 ↦ (not_setMem_emptySet hV k₁ h0).elim) (fun j hj ih hlt' ↦ by
      rcases (setMem_succSet_iff hV).mp hlt' with hkj | rfl
      · obtain ⟨z₁, z₂, hz₁, hz₂, hz⟩ := ih hkj
        refine ⟨z₁, addOmega hV n (succSet hV j), hz₁,
          addOmega_mem_addFn hV (succSet_mem_omegaSet hV hj), ?_⟩
        rw [addOmega_succ hV n hj, (kuratowskiPair_mem_addFn_iff hV hj).mp hz₂]
        exact (setMem_succSet_iff hV).mpr (Or.inl hz)
      · refine ⟨addOmega hV n k₁, addOmega hV n (succSet hV k₁), addOmega_mem_addFn hV hk₁,
          addOmega_mem_addFn hV (succSet_mem_omegaSet hV hk₁), ?_⟩
        rw [addOmega_succ hV n hk₁]; exact (setMem_succSet_iff hV).mpr (Or.inr rfl)) k₂ hk₂ hlt
  rwa [(kuratowskiPair_mem_addFn_iff hV hk₁).mp hz₁, (kuratowskiPair_mem_addFn_iff hV hk₂).mp hz₂]

private lemma addOmega_inj {n k₁ k₂ : V} (hn : n ∈ₛ omegaSet hV) (hk₁ : k₁ ∈ₛ omegaSet hV)
    (hk₂ : k₂ ∈ₛ omegaSet hV) (heq : addOmega hV n k₁ = addOmega hV n k₂) : k₁ = k₂ :=
  (mem_omegaSet_trichotomy hV hk₁ hk₂).elim
    (fun hlt ↦ by
      have hm := addOmega_mem_of_mem hV n hk₁ hk₂ hlt; rw [heq] at hm
      exact (mem_omegaSet_notMem_self hV (addOmega_mem_omegaSet hV hn hk₂) hm).elim)
    (fun h ↦ h.elim id fun hgt ↦ by
      have hm := addOmega_mem_of_mem hV n hk₂ hk₁ hgt; rw [← heq] at hm
      exact (mem_omegaSet_notMem_self hV (addOmega_mem_omegaSet hV hn hk₁) hm).elim)

private lemma mem_addOmega_of_mem {n k j : V} (hk : k ∈ₛ omegaSet hV) (hjn : j ∈ₛ n) :
    j ∈ₛ addOmega hV n k := by
  have hP : FODefOn V (fun xs : Fin 3 → V ↦
      ∃ y : V, kuratowskiPair hV (xs 2) y ∈ₛ xs 0 ∧ xs 1 ∈ₛ y) :=
    FODefOn.ex ((FODefOn.mem_kuratowskiPair hV 0 2 3).and (FODefOn.of_mem 1 3))
  obtain ⟨y, hy, _⟩ := omegaSet_induction₂ hV (fun f a b ↦ ∃ y : V, kuratowskiPair hV b y ∈ₛ f ∧
      a ∈ₛ y) hP (addFn hV n) j
    ⟨n, (kuratowskiPair_mem_addFn_iff hV (emptySet_mem_omegaSet hV)).mpr (addOmega_zero hV n),
      hjn⟩
    (fun b hb ⟨y, hy, hjy⟩ ↦ ⟨addOmega hV n (succSet hV b),
      addOmega_mem_addFn hV (succSet_mem_omegaSet hV hb), by
        rw [addOmega_succ hV n hb, (kuratowskiPair_mem_addFn_iff hV hb).mp hy]
        exact (setMem_succSet_iff hV).mpr (Or.inl hjy)⟩) k hk
  rwa [(kuratowskiPair_mem_addFn_iff hV hk).mp hy]

private lemma addOmega_not_mem {n k : V} (hn : n ∈ₛ omegaSet hV) (hk : k ∈ₛ omegaSet hV) :
    ¬ (addOmega hV n k ∈ₛ n) := fun hmem ↦
  mem_omegaSet_notMem_self hV (addOmega_mem_omegaSet hV hn hk) (mem_addOmega_of_mem hV hk hmem)

private lemma exists_addOmega_of_not_mem {n r : V} (hn : n ∈ₛ omegaSet hV) (hr : r ∈ₛ omegaSet hV)
    (hnot : ¬ (r ∈ₛ n)) : ∃ k : V, k ∈ₛ omegaSet hV ∧ addOmega hV n k = r := by
  have h0 : kuratowskiPair hV (emptySet hV) n ∈ₛ addFn hV n :=
    (kuratowskiPair_mem_addFn_iff hV (emptySet_mem_omegaSet hV)).mpr (addOmega_zero hV n)
  have hP : FODefOn V (fun xs : Fin 3 → V ↦
      ¬ (xs 2 ∈ₛ xs 1) → ∃ k : V, k ∈ₛ omegaSet hV ∧ kuratowskiPair hV k (xs 2) ∈ₛ xs 0) :=
    (FODefOn.of_mem 2 1).not.imp (FODefOn.ex (((UniformFODef.mem_omegaSet 3).foDefOn V hV).and
      (FODefOn.mem_kuratowskiPair hV 0 3 2)))
  obtain ⟨k, hk, hkr⟩ := omegaSet_induction₂ hV
    (fun f a x ↦ ¬ (x ∈ₛ a) → ∃ k : V, k ∈ₛ omegaSet hV ∧ kuratowskiPair hV k x ∈ₛ f)
    hP (addFn hV n) n
    (fun hn0 ↦ ⟨emptySet hV, emptySet_mem_omegaSet hV,
      (by_contra fun hne ↦ hn0 (omegaSet_zero_mem_of_ne hV hn hne)) ▸ h0⟩)
    (fun x hx ih hsx ↦ by
      by_cases hxn : x ∈ₛ n
      · rcases omegaSet_succ_mem_or_eq hV hn hxn with hlt | heq
        · exact (hsx hlt).elim
        · exact ⟨emptySet hV, emptySet_mem_omegaSet hV, heq ▸ h0⟩
      · obtain ⟨k, hk, hkx⟩ := ih hxn
        exact ⟨succSet hV k, succSet_mem_omegaSet hV hk, (kuratowskiPair_mem_addFn_iff hV
          (succSet_mem_omegaSet hV hk)).mpr (by rw [addOmega_succ hV n hk,
            (kuratowskiPair_mem_addFn_iff hV hk).mp hkx])⟩) r hr hnot
  exact ⟨k, hk, (kuratowskiPair_mem_addFn_iff hV hk).mp hkr⟩

private lemma mem_succ_addOmega_iff {n m r : V} (hn : n ∈ₛ omegaSet hV) (hm : m ∈ₛ omegaSet hV)
    (hr : r ∈ₛ omegaSet hV) : r ∈ₛ succSet hV (addOmega hV n m) ↔
      r ∈ₛ n ∨ ∃ j : V, j ∈ₛ succSet hV m ∧ r = addOmega hV n j := by
  refine ⟨fun hrs ↦ ?_, fun h ↦ h.elim (fun hrn ↦ (setMem_succSet_iff hV).mpr
    (Or.inl (mem_addOmega_of_mem hV hm hrn))) fun ⟨j, hj, heq⟩ ↦ heq ▸ ((setMem_succSet_iff hV).mp
      hj).elim (fun hjm ↦ (setMem_succSet_iff hV).mpr (Or.inl (addOmega_mem_of_mem hV n
        (isTransitiveSet_omegaSet hV m hm j hjm) hm hjm)))
      (fun heq' ↦ heq' ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl))⟩
  by_cases hrn : r ∈ₛ n; · exact Or.inl hrn
  obtain ⟨j, hj, rfl⟩ := exists_addOmega_of_not_mem hV hn hr hrn; refine Or.inr ⟨j, ?_, rfl⟩
  exact (mem_omegaSet_trichotomy hV hj hm).elim (fun h ↦ (setMem_succSet_iff hV).mpr (Or.inl h))
    (fun h ↦ h.elim (fun h ↦ h ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)) fun hmj ↦ by
      have hlt := addOmega_mem_of_mem hV n hm hj hmj; have had := addOmega_mem_omegaSet hV hn hj
      exact (mem_omegaSet_notMem_self hV had (((setMem_succSet_iff hV).mp hrs).elim
        (fun h1 ↦ mem_omegaSet_isTransitiveSet hV had _ hlt _ h1) (fun h2 ↦ h2 ▸ hlt))).elim)

private lemma addOmega_mem_addOmega_iff {n m j : V} (hn : n ∈ₛ omegaSet hV)
    (hm : m ∈ₛ omegaSet hV) (hj : j ∈ₛ omegaSet hV) :
    addOmega hV n j ∈ₛ addOmega hV n m ↔ j ∈ₛ m := by
  refine ⟨fun hlt ↦ (mem_omegaSet_trichotomy hV hj hm).elim id (fun h ↦ h.elim
    (fun heq ↦ (mem_omegaSet_notMem_self hV (addOmega_mem_omegaSet hV hn hm) (heq ▸ hlt)).elim)
    fun hmj ↦ (mem_omegaSet_notMem_self hV (addOmega_mem_omegaSet hV hn hj)
      (mem_omegaSet_isTransitiveSet hV (addOmega_mem_omegaSet hV hn hj) _
        (addOmega_mem_of_mem hV n hm hj hmj) _ hlt)).elim), addOmega_mem_of_mem hV n hj hm⟩

end OmegaAdd

section DescSubgraphTreeUnfold

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private def IsConcatPath (n v f m w u : V) : Prop :=
  ∀ p : V, p ∈ₛ u ↔ ∃ k y : V, p = kuratowskiPair hV k y ∧
    ((k ∈ₛ n ∧ kuratowskiPair hV k y ∈ₛ v) ∨
      (∃ j : V, j ∈ₛ succSet hV m ∧ kuratowskiPair hV j k ∈ₛ f ∧ kuratowskiPair hV j y ∈ₛ w))

private lemma foDefOn_concatCond : FODefOn V (fun xs : Fin 6 → V ↦
    ∃ k y : V, xs 5 = kuratowskiPair hV k y ∧ ((k ∈ₛ xs 0 ∧ kuratowskiPair hV k y ∈ₛ xs 1) ∨
      (∃ j : V, j ∈ₛ succSet hV (xs 3) ∧ kuratowskiPair hV j k ∈ₛ xs 2 ∧
        kuratowskiPair hV j y ∈ₛ xs 4))) :=
  FODefOn.ex (FODefOn.ex ((FODefOn.eq_kuratowskiPair hV 5 6 7).and
    (((FODefOn.of_mem 6 0).and (FODefOn.mem_kuratowskiPair hV 1 6 7)).or
      (FODefOn.letUnique₁ (fun ys ↦ succSet hV (ys 3)) (FODefOn.eq_succSet hV 8 3)
        (FODefOn.bdEx 8 ((FODefOn.mem_kuratowskiPair hV 2 9 6).and
          (FODefOn.mem_kuratowskiPair hV 4 9 7)))))))

private lemma foDefOn_isConcatPath : FODefOn V (fun xs : Fin 6 → V ↦
    IsConcatPath hV (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) :=
  FODefOn.all ((FODefOn.of_mem 6 5).iff ((foDefOn_concatCond hV).relabel ![0, 1, 2, 3, 4, 6]))

private lemma concatPath_subset {n v m₁ m₂ w₁ w₂ v₁ v₂ b₁ : V}
    (hn : n ∈ₛ omegaSet hV) (hm₁ : m₁ ∈ₛ omegaSet hV) (hm₂ : m₂ ∈ₛ omegaSet hV)
    (hw₁ : IsMapInto hV w₁ (succSet hV m₁) b₁) (hc₁ : IsConcatPath hV n v (addFn hV n) m₁ w₁ v₁)
    (hc₂ : IsConcatPath hV n v (addFn hV n) m₂ w₂ v₂)
    (hsub : ∀ p : V, p ∈ₛ v₁ → p ∈ₛ v₂) : ∀ p : V, p ∈ₛ w₁ → p ∈ₛ w₂ := by
  intro p hp; obtain ⟨j, y, hj, -, rfl⟩ := ((isMapInto_iff hV).mp hw₁).1 p hp
  have hj_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hm₁) j hj
  obtain ⟨k', y', heq, ⟨hkn, -⟩ | ⟨j', hj', hjk', hjy'⟩⟩ := (hc₂ _).mp (hsub _
    ((hc₁ _).mpr ⟨addOmega hV n j, y, rfl, Or.inr ⟨j, hj, addOmega_mem_addFn hV hj_om, hp⟩⟩))
    <;> obtain ⟨hk_eq, hy_eq⟩ := (kuratowskiPair_inj hV).mp heq
  · exact (addOmega_not_mem hV hn hj_om (hk_eq ▸ hkn)).elim
  · have hj'_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hm₂) j' hj'
    exact hy_eq ▸ (addOmega_inj hV hn hj_om hj'_om (hk_eq.symm ▸
      (kuratowskiPair_mem_addFn_iff hV hj'_om).mp hjk').symm) ▸ hjy'

private lemma concatPath_exists {g n v m w : V}
    (hq : IsRootedGraphPath hV g (kuratowskiPair hV n v))
    (hmw : IsRootedGraphPath hV (descSubgraph hV g (fnApp hV v n)) (kuratowskiPair hV m w)) :
    ∃ u : V, IsConcatPath hV n v (addFn hV n) m w u ∧
      IsRootedGraphPath hV g (kuratowskiPair hV (addOmega hV n m) u) := by
  let a := fnApp hV v n; let f := addFn hV n
  obtain ⟨hn, hvMap, hv0, -, hvEdge⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hq
  obtain ⟨hm, hwMap, hw0, -, hwEdge⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hmw
  let r := addOmega hV n m; have hr_om := addOmega_mem_omegaSet hV hn hm
  let u := FODefOn.sepSet hV (foDefOn_concatCond hV) ![n, v, f, m, w]
    (cartProd hV (succSet hV r) (graphVert hV g))
  have hu_spec : IsConcatPath hV n v f m w u := fun _ ↦
    ⟨fun h ↦ (FODefOn.setMem_sepSet_iff.mp h).2, fun ⟨k, y, heq_p, hk_cases⟩ ↦
      FODefOn.setMem_sepSet_iff.mpr ⟨(setMem_cartProd_iff hV).mpr (by
        subst heq_p; rcases hk_cases with ⟨hkn, hky⟩ | ⟨j, hjm, hjk, hjy⟩
        · obtain ⟨_, _, -, hy', heq⟩ := ((isMapInto_iff hV).mp hvMap).1 _ hky
          exact ⟨k, y, (setMem_succSet_iff hV).mpr (Or.inl (mem_addOmega_of_mem hV hm hkn)),
            ((kuratowskiPair_inj hV).mp heq).2 ▸ hy', rfl⟩
        · have hj_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hm) j hjm
          obtain ⟨_, _, -, hy', heq⟩ := ((isMapInto_iff hV).mp hwMap).1 _ hjy
          exact ⟨k, y, (kuratowskiPair_mem_addFn_iff hV hj_om).mp hjk ▸ (mem_succ_addOmega_iff
            hV hn hm (addOmega_mem_omegaSet hV hn hj_om)).mpr (Or.inr ⟨j, hjm, rfl⟩),
            ((setMem_graphVert_descSubgraph_iff hV).mp
              (((kuratowskiPair_inj hV).mp heq).2 ▸ hy')).1, rfl⟩),
      k, y, heq_p, hk_cases⟩⟩
  have hu_map : IsMapInto hV u (succSet hV r) (graphVert hV g) := (isMapInto_iff hV).mpr
    ⟨fun _ hp ↦ (setMem_cartProd_iff hV).mp (FODefOn.setMem_sepSet_iff.mp hp).1, fun k hk ↦ by
      have hk_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hr_om) k hk
      rcases (mem_succ_addOmega_iff hV hn hm hk_om).mp hk with hkn | ⟨j, hjm, rfl⟩
      · refine ⟨fnApp hV v k, (hu_spec _).mpr ⟨k, _, rfl, Or.inl ⟨hkn, (fnApp_mem_of_isMapInto
          hV hvMap ((setMem_succSet_iff hV).mpr (Or.inl hkn))).1⟩⟩, fun y hy ↦ ?_⟩
        obtain ⟨_, _, heq, ⟨-, hky⟩ | ⟨j, hj, hjk, -⟩⟩ := (hu_spec _).mp hy
        · obtain ⟨rfl, hy_eq⟩ := (kuratowskiPair_inj hV).mp heq
          exact hy_eq ▸ (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hky).symm
        · have hj_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hm) j hj
          exact (addOmega_not_mem hV hn hj_om (((kuratowskiPair_mem_addFn_iff hV hj_om).mp hjk
            ).symm ▸ ((kuratowskiPair_inj hV).mp heq).1 ▸ hkn)).elim
      · have hj_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hm) j hjm
        refine ⟨fnApp hV w j, (hu_spec _).mpr ⟨addOmega hV n j, _, rfl, Or.inr ⟨j, hjm,
          addOmega_mem_addFn hV hj_om, (fnApp_mem_of_isMapInto hV hwMap hjm).1⟩⟩, fun y hy ↦ ?_⟩
        obtain ⟨_, _, heq, ⟨hkn, -⟩ | ⟨j', hj', hjk', hjy'⟩⟩ := (hu_spec _).mp hy
        · exact (addOmega_not_mem hV hn hj_om (((kuratowskiPair_inj hV).mp heq).1 ▸ hkn)).elim
        · have hj'_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hm) j' hj'
          have hj_eq := addOmega_inj hV hn hj_om hj'_om (((kuratowskiPair_inj hV).mp heq).1.symm
            ▸ (kuratowskiPair_mem_addFn_iff hV hj'_om).mp hjk').symm
          rw [((kuratowskiPair_inj hV).mp heq).2,
            ← fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap) hjy', hj_eq]⟩
  have hu_lt : ∀ k : V, k ∈ₛ n → fnApp hV u k = fnApp hV v k := fun k hkn ↦
    fnApp_eq_of_mem hV (isMapInto_isFn hV hu_map) ((hu_spec _).mpr ⟨k, _, rfl, Or.inl ⟨hkn,
      (fnApp_mem_of_isMapInto hV hvMap ((setMem_succSet_iff hV).mpr (Or.inl hkn))).1⟩⟩)
  have hu_ge : ∀ j : V, j ∈ₛ succSet hV m → fnApp hV u (addOmega hV n j) = fnApp hV w j :=
    fun j hj ↦ fnApp_eq_of_mem hV (isMapInto_isFn hV hu_map) ((hu_spec _).mpr ⟨addOmega hV n j,
      _, rfl, Or.inr ⟨j, hj, addOmega_mem_addFn hV (isTransitiveSet_omegaSet hV _
        (succSet_mem_omegaSet hV hm) j hj), (fnApp_mem_of_isMapInto hV hwMap hj).1⟩⟩)
  refine ⟨u, hu_spec, (isRootedGraphPath_kuratowskiPair_iff hV).mpr ⟨hr_om, hu_map, ?_, rfl,
    fun k hk ↦ ?_⟩⟩
  · by_cases hn0 : n = emptySet hV
    · rw [show emptySet hV = addOmega hV n (emptySet hV) from by rw [addOmega_zero, hn0],
        hu_ge _ (omegaSet_zero_mem_succ hV hm), hw0, graphPoint_descSubgraph]
      exact (congrArg (fnApp hV v) hn0).trans hv0
    · rw [hu_lt (emptySet hV) (omegaSet_zero_mem_of_ne hV hn hn0), hv0]
  · have hk_om := isTransitiveSet_omegaSet hV r hr_om k hk
    by_cases hsk_n : succSet hV k ∈ₛ n
    · have hkn := mem_omegaSet_isTransitiveSet hV hn _ hsk_n _
        ((setMem_succSet_iff hV).mpr (Or.inr rfl))
      rw [hu_lt k hkn, hu_lt (succSet hV k) hsk_n]; exact hvEdge k hkn
    · by_cases hsk_eq : succSet hV k = n
      · have hkn : k ∈ₛ n := hsk_eq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)
        rw [hu_lt k hkn, hsk_eq, ← addOmega_zero hV n, hu_ge _ (omegaSet_zero_mem_succ hV hm),
          hw0, graphPoint_descSubgraph]
        exact show kuratowskiPair hV (fnApp hV v k) (fnApp hV v n) ∈ₛ graphEdge hV g from
          hsk_eq ▸ hvEdge k hkn
      · obtain ⟨j, hj, hk_eq⟩ := exists_addOmega_of_not_mem hV hn hk_om
          fun hmem ↦ (omegaSet_succ_mem_or_eq hV hn hmem).elim hsk_n hsk_eq
        have hjm := (addOmega_mem_addOmega_iff hV hn hm hj).mp (hk_eq ▸ hk)
        rw [← hk_eq, ← addOmega_succ hV n hj, hu_ge j ((setMem_succSet_iff hV).mpr (Or.inl hjm)),
          hu_ge (succSet hV j) ((omegaSet_succ_mem_succ_iff hV hm).mpr hjm)]
        exact ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp (hwEdge j hjm)).1

/-- For any vertex `(n, v)` of `treeUnfold hV g` with endpoint `a = fnApp hV v n`, the
descendant subgraph `(treeUnfold hV g)[(n, v)]` is isomorphic to `(g[a])^t`. -/
theorem isGraphIso_descSubgraph_treeUnfold {g n v : V} (hg : IsAPG hV g)
    (hq : kuratowskiPair hV n v ∈ₛ graphVert hV (treeUnfold hV g)) :
    IsGraphIso hV (descSubgraph hV (treeUnfold hV g) (kuratowskiPair hV n v))
      (treeUnfold hV (descSubgraph hV g (fnApp hV v n))) := by
  have hq_path := (setMem_graphVert_treeUnfold_iff hV).mp hq
  obtain ⟨hn, hvMap, hv0, -, hvEdge⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hq_path
  let a := fnApp hV v n; let ga := descSubgraph hV g a
  let q := kuratowskiPair hV n v; let f := addFn hV n
  have ha : a ∈ₛ graphVert hV g :=
    (fnApp_mem_of_isMapInto hV hvMap ((setMem_succSet_iff hV).mpr (Or.inr rfl))).2
  have hga_apg := isAPG_descSubgraph hV hg.isDirectedGraph ha
  have hP_iso : FODefOn V (fun xs : Fin 5 → V ↦ ∃ m w r u : V, xs 3 = kuratowskiPair hV m w ∧
      kuratowskiPair hV m r ∈ₛ xs 2 ∧ IsConcatPath hV (xs 0) (xs 1) (xs 2) m w u ∧
      xs 4 = kuratowskiPair hV (xs 3) (kuratowskiPair hV r u)) :=
    FODefOn.ex (FODefOn.ex (FODefOn.ex (FODefOn.ex ((FODefOn.eq_kuratowskiPair hV 3 5 6).and
      ((FODefOn.mem_kuratowskiPair hV 2 5 7).and ((foDefOn_isConcatPath hV).relabel
        ![0, 1, 2, 5, 6, 8] |>.and (FODefOn.letUnique₁ (fun ys ↦ kuratowskiPair hV (ys 7) (ys 8))
          (FODefOn.eq_kuratowskiPair hV 9 7 8) (FODefOn.eq_kuratowskiPair hV 4 3 9))))))))
  let phi := FODefOn.imageSet hV hP_iso ![n, v, f] (graphVert hV (treeUnfold hV ga))
    (fun q₁ _ _ _ ⟨_, _, r₁, u₁, hq1, hr1, hu1, hy1⟩ ⟨_, _, r₂, u₂, hq2, hr2, hu2, hy2⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp ((hq1 : q₁ = _).symm.trans hq2)
      have hr := (addFn_spec hV n).1.2 _ r₁ r₂ hr1 hr2
      have hu := ext_of_model hV fun p ↦ (hu1 p).trans (hu2 p).symm
      exact hy1.trans (by rw [hr, hu]; exact hy2.symm))
  have hphi_mem : ∀ q₁ q₂ : V, kuratowskiPair hV q₁ q₂ ∈ₛ phi ↔
      q₁ ∈ₛ graphVert hV (treeUnfold hV ga) ∧ ∃ m w u : V, q₁ = kuratowskiPair hV m w ∧
        IsConcatPath hV n v f m w u ∧ q₂ = kuratowskiPair hV (addOmega hV n m) u := by
    intro q₁ q₂; dsimp only [phi]; rw [FODefOn.setMem_imageSet_iff]; constructor
    · rintro ⟨_, hx, m, w, r, u, hx_eq, hmr, hu, hpair⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (hpair : kuratowskiPair hV q₁ q₂ = _)
      obtain ⟨_, _, heq, hm', -⟩ := (setMem_graphVert_treeUnfold_iff hV).mp hx
      obtain ⟨rfl, -⟩ := (kuratowskiPair_inj hV).mp ((hx_eq : q₁ = _).symm.trans heq)
      exact ⟨hx, m, w, u, hx_eq, hu, by rw [(kuratowskiPair_mem_addFn_iff hV hm').mp hmr]⟩
    · rintro ⟨hx, m, w, u, hxm, hu, rfl⟩
      obtain ⟨_, _, heq, hm', -⟩ := (setMem_graphVert_treeUnfold_iff hV).mp hx
      obtain ⟨rfl, -⟩ := (kuratowskiPair_inj hV).mp (hxm.symm.trans heq)
      exact ⟨q₁, hx, m, w, addOmega hV n m, u, hxm, addOmega_mem_addFn hV hm', hu, rfl⟩
  have hphi_pt : kuratowskiPair hV (graphPoint hV (treeUnfold hV ga)) q ∈ₛ phi :=
    (hphi_mem _ _).mpr ⟨point_mem_graphVert_treeUnfold hV hga_apg.isDirectedGraph,
      emptySet hV, _, v, graphPoint_treeUnfold hV ga, fun _ ↦ ⟨fun hpv ↦ by
        obtain ⟨k, y, hk, -, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 _ hpv
        rcases (setMem_succSet_iff hV).mp hk with hkn | hkn_eq
        · exact ⟨k, y, rfl, Or.inl ⟨hkn, hpv⟩⟩
        · exact ⟨k, y, rfl, Or.inr ⟨emptySet hV, (setMem_succSet_iff hV).mpr (Or.inr rfl),
            (kuratowskiPair_mem_addFn_iff hV (emptySet_mem_omegaSet hV)).mpr
              ((addOmega_zero hV n).trans hkn_eq.symm), (setMem_singletonSet_iff hV).mpr (by
                rw [graphPoint_descSubgraph,
                  ← fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hpv, hkn_eq])⟩⟩,
      fun ⟨_, _, heq, h⟩ ↦ h.elim (fun ⟨_, hky⟩ ↦ heq ▸ hky) fun ⟨j, hj, hjk, hjy⟩ ↦ by
        rw [eq_emptySet_of_mem_succ_empty hV hj] at hjk
        rw [heq, ((kuratowskiPair_mem_addFn_iff hV (emptySet_mem_omegaSet hV)).mp hjk).symm.trans
          (addOmega_zero hV n), ((kuratowskiPair_inj hV).mp
            ((setMem_singletonSet_iff hV).mp hjy)).2.trans (graphPoint_descSubgraph hV g a)]
        exact (fnApp_mem_of_isMapInto hV hvMap ((setMem_succSet_iff hV).mpr (Or.inr rfl))).1⟩,
      by rw [addOmega_zero]⟩
  have hmem_gt : ∀ m w u : V, IsRootedGraphPath hV ga (kuratowskiPair hV m w) →
      IsConcatPath hV n v f m w u →
      IsRootedGraphPath hV g (kuratowskiPair hV (addOmega hV n m) u) := fun m w u hm hu ↦ by
    obtain ⟨u', hu', hgp⟩ := concatPath_exists hV hq_path hm
    exact (ext_of_model hV fun p ↦ (hu p).trans (hu' p).symm) ▸ hgp
  have hphi_edge_gt : ∀ q₁ q₂ u₁ u₂ : V, kuratowskiPair hV q₁ u₁ ∈ₛ phi →
      kuratowskiPair hV q₂ u₂ ∈ₛ phi →
      kuratowskiPair hV q₁ q₂ ∈ₛ graphEdge hV (treeUnfold hV ga) →
      kuratowskiPair hV u₁ u₂ ∈ₛ graphEdge hV (treeUnfold hV g) := by
    intro q₁ q₂ u₁ u₂ h1 h2 hed
    obtain ⟨-, m₁, w₁, v₁, rfl, hv1, rfl⟩ := (hphi_mem _ _).mp h1
    obtain ⟨-, m₂, w₂, v₂, rfl, hv2, rfl⟩ := (hphi_mem _ _).mp h2
    obtain ⟨hq1_p, hq2_p, _, _, _, heq1, heq2, hsub⟩ :=
      (kuratowskiPair_mem_graphEdge_treeUnfold_iff hV).mp hed
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq1
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq2
    obtain ⟨hm₁, -⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hq1_p
    rw [kuratowskiPair_mem_graphEdge_treeUnfold_iff]
    refine ⟨hmem_gt m₁ w₁ v₁ hq1_p hv1, hmem_gt (succSet hV m₁) w₂ v₂ hq2_p hv2,
      addOmega hV n m₁, v₁, v₂, rfl, by rw [addOmega_succ hV n hm₁], fun p hp ↦ ?_⟩
    obtain ⟨k, y, rfl, ⟨hkn, hky⟩ | ⟨j, hj, hjk, hjy⟩⟩ := (hv1 p).mp hp
    · exact (hv2 _).mpr ⟨k, y, rfl, Or.inl ⟨hkn, hky⟩⟩
    · exact (hv2 _).mpr ⟨k, y, rfl,
        Or.inr ⟨j, (setMem_succSet_iff hV).mpr (Or.inl hj), hjk, hsub _ hjy⟩⟩
  have hphi_map : IsMapInto hV phi (graphVert hV (treeUnfold hV ga))
      (graphVert hV (descSubgraph hV (treeUnfold hV g) q)) := by
    have huniq : ∀ q₁ : V, q₁ ∈ₛ graphVert hV (treeUnfold hV ga) →
        ∃! u₁ : V, kuratowskiPair hV q₁ u₁ ∈ₛ phi := by
      intro q₁ hq₁; obtain ⟨m, w, hq1_eq, -⟩ := (setMem_graphVert_treeUnfold_iff hV).mp hq₁
      obtain ⟨u, hu, -⟩ := concatPath_exists hV hq_path
        (hq1_eq ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq₁)
      refine ⟨kuratowskiPair hV (addOmega hV n m) u,
        (hphi_mem _ _).mpr ⟨hq₁, m, w, u, hq1_eq, hu, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨-, _, _, u', heq, hu', rfl⟩ := (hphi_mem _ _).mp hy
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (hq1_eq.symm.trans heq)
      rw [ext_of_model hV fun p ↦ (hu' p).trans (hu p).symm]
    have hphi_gt : IsMapInto hV phi (graphVert hV (treeUnfold hV ga))
        (graphVert hV (treeUnfold hV g)) := (isMapInto_iff hV).mpr ⟨fun p hp ↦ by
      obtain ⟨q₁, _, _, _, r, u, -, -, -, hpair⟩ := FODefOn.setMem_imageSet_iff.mp hp
      have hpair' : p = kuratowskiPair hV q₁ (kuratowskiPair hV r u) := hpair
      obtain ⟨hq₁, m, w, u', hq1, hu', hq2_eq⟩ := (hphi_mem _ _).mp (hpair' ▸ hp)
      exact ⟨q₁, _, hq₁, (setMem_graphVert_treeUnfold_iff hV).mpr
        (hq2_eq ▸ hmem_gt m w u' (hq1 ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq₁) hu'),
        hpair'⟩, huniq⟩
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, huniq⟩
    obtain ⟨q₁, u₁, hq1, hu1_gt, rfl⟩ := ((isMapInto_iff hV).mp hphi_gt).1 p hp
    have hu1_eq : u₁ = fnApp hV phi q₁ := (fnApp_eq_of_mem hV (isMapInto_isFn hV hphi_gt) hp).symm
    obtain ⟨L, pat, hL, hpatMap, hpat0, hpatL, hpatEdge⟩ :=
      (isAPG_treeUnfold hV hga_apg).reachable hq1
    refine ⟨q₁, u₁, hq1, (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hu1_gt, L, _, hL,
      compFn_isMapInto hV hpatMap hphi_gt, ?_, ?_, fun k hk ↦ ?_⟩, rfl⟩
    · rw [fnApp_compFn hV hpatMap hphi_gt (omegaSet_zero_mem_succ hV hL), hpat0]
      exact fnApp_eq_of_mem hV (isMapInto_isFn hV hphi_gt) hphi_pt
    · rw [fnApp_compFn hV hpatMap hphi_gt ((setMem_succSet_iff hV).mpr (Or.inr rfl)),
        hpatL, ← hu1_eq]
    · have hk' : k ∈ₛ succSet hV L := (setMem_succSet_iff hV).mpr (Or.inl hk)
      have hsk' := (omegaSet_succ_mem_succ_iff hV hL).mpr hk
      rw [fnApp_compFn hV hpatMap hphi_gt hk', fnApp_compFn hV hpatMap hphi_gt hsk']
      exact hphi_edge_gt _ _ _ _
        (fnApp_mem_of_isMapInto hV hphi_gt (fnApp_mem_of_isMapInto hV hpatMap hk').2).1
        (fnApp_mem_of_isMapInto hV hphi_gt (fnApp_mem_of_isMapInto hV hpatMap hsk').2).1
        (hpatEdge k hk)
  have hphi_inj : IsInjOn hV phi (graphVert hV (treeUnfold hV ga)) :=
    (isInjOn_iff_fnApp hV hphi_map).mpr fun q₁ q₂ hq₁ hq₂ heq ↦ by
      obtain ⟨-, m₁, w₁, u₁, hq1, hu₁, hfa1⟩ :=
        (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map hq₁).1
      obtain ⟨-, m₂, w₂, u₂, hq2, hu₂, hfa2⟩ :=
        (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map hq₂).1
      obtain ⟨hm₁, hw1Map, -⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp
        (hq1 ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq₁)
      obtain ⟨hm₂, hw2Map, -⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp
        (hq2 ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq₂)
      obtain ⟨hr_eq, rfl⟩ := (kuratowskiPair_inj hV).mp (hfa1.symm.trans (heq.trans hfa2))
      obtain rfl : m₁ = m₂ := addOmega_inj hV hn hm₁ hm₂ hr_eq
      have hw_sub := concatPath_subset hV hn hm₁ hm₁ hw1Map hu₁ hu₂ fun _ h ↦ h
      rw [hq1, hq2, isMapInto_ext hV hw1Map hw2Map fun j hj ↦ (fnApp_eq_of_mem hV
        (isMapInto_isFn hV hw2Map) (hw_sub _ (fnApp_mem_of_isMapInto hV hw1Map hj).1)).symm]
  have hphi_surj : IsSurjOnto hV phi (graphVert hV (treeUnfold hV ga))
      (graphVert hV (descSubgraph hV (treeUnfold hV g) q)) := by
    intro q' hq'; obtain ⟨hq'_gt, L, pat, hL, hpatMap, hpat0, hpatL, hpatEdge⟩ :=
      (setMem_graphVert_descSubgraph_iff hV).mp hq'
    have hP_shift : FODefOn V (fun xs : Fin 5 → V ↦ xs 4 ∈ₛ succSet hV (xs 0) → ∃ r p v₁ : V,
        kuratowskiPair hV (xs 4) r ∈ₛ xs 2 ∧ kuratowskiPair hV (xs 4) p ∈ₛ xs 1 ∧
        p = kuratowskiPair hV r v₁ ∧ ∀ z : V, z ∈ₛ xs 3 → z ∈ₛ v₁) :=
      (FODefOn.letUnique₁ (fun ys ↦ succSet hV (ys 0)) (FODefOn.eq_succSet hV 5 0)
        (FODefOn.of_mem 4 5)).imp (FODefOn.ex (FODefOn.ex (FODefOn.ex ((FODefOn.mem_kuratowskiPair
          hV 2 4 5).and ((FODefOn.mem_kuratowskiPair hV 1 4 6).and ((FODefOn.eq_kuratowskiPair hV
            6 5 7).and ((UniformFODef.isSubset 3 7).foDefOn V hV)))))))
    have hshift : ∀ k : V, k ∈ₛ succSet hV L → ∃ v₁ : V,
        fnApp hV pat k = kuratowskiPair hV (addOmega hV n k) v₁ ∧ ∀ z : V, z ∈ₛ v → z ∈ₛ v₁ := by
      intro k hk; have hk_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hL) k hk
      obtain ⟨r, p, v₁, hkr, hkp, hp_eq, hsub⟩ := omegaSet_induction hV hP_shift ![L, pat, f, v]
        (fun _ ↦ ⟨n, q, v, (kuratowskiPair_mem_addFn_iff hV (emptySet_mem_omegaSet hV)).mpr
          (addOmega_zero hV n), hpat0 ▸ (fnApp_mem_of_isMapInto hV hpatMap
            (omegaSet_zero_mem_succ hV hL)).1, rfl, fun _ hz ↦ hz⟩)
        (fun j hj ih hjs ↦ by
          have hj_L : j ∈ₛ L := (omegaSet_succ_mem_succ_iff hV hL).mp hjs
          obtain ⟨r, p, v₁, hjr, hjp, hp_eq, hsub⟩ :=
            ih ((setMem_succSet_iff hV).mpr (Or.inl hj_L))
          have hr_eq : r = addOmega hV n j := ((kuratowskiPair_mem_addFn_iff hV hj).mp hjr).symm
          have hpatj : fnApp hV pat j = p := fnApp_eq_of_mem hV (isMapInto_isFn hV hpatMap) hjp
          have hed := hpatEdge j hj_L
          rw [hpatj, (hp_eq : p = _), kuratowskiPair_mem_graphEdge_treeUnfold_iff] at hed
          obtain ⟨-, -, _, _, v₂', heq1, heq2, hv_sub⟩ := hed
          obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq1
          exact ⟨addOmega hV n (succSet hV j), fnApp hV pat (succSet hV j), v₂',
            addOmega_mem_addFn hV (succSet_mem_omegaSet hV hj),
            (fnApp_mem_of_isMapInto hV hpatMap hjs).1, by rw [heq2, hr_eq, addOmega_succ hV n hj],
            fun z hz ↦ hv_sub z (hsub z hz)⟩) k hk_om hk
      exact ⟨v₁, (fnApp_eq_of_mem hV (isMapInto_isFn hV hpatMap) hkp).trans
        (((kuratowskiPair_mem_addFn_iff hV hk_om).mp hkr).symm ▸ hp_eq), hsub⟩
    obtain ⟨v', hq'_eq, hv_sub⟩ := hshift L ((setMem_succSet_iff hV).mpr (Or.inr rfl))
    rw [hpatL] at hq'_eq
    have hq'_p := hq'_eq ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq'_gt
    obtain ⟨hadd_om, hv'Map, -, -, hv'Edge⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hq'_p
    have hv'_n : fnApp hV v' n = a := fnApp_eq_of_mem hV (isMapInto_isFn hV hv'Map)
      (hv_sub _ (fnApp_mem_of_isMapInto hV hvMap ((setMem_succSet_iff hV).mpr (Or.inr rfl))).1)
    have hmem_succ_add : ∀ j : V, j ∈ₛ succSet hV L →
        addOmega hV n j ∈ₛ succSet hV (addOmega hV n L) := fun j hj ↦ (mem_succ_addOmega_iff hV
      hn hL (addOmega_mem_omegaSet hV hn (isTransitiveSet_omegaSet hV _
        (succSet_mem_omegaSet hV hL) j hj))).mpr (Or.inr ⟨j, hj, rfl⟩)
    let fL := restrictFn hV f (succSet hV L)
    have hfL_mem : ∀ j : V, j ∈ₛ succSet hV L → kuratowskiPair hV j (addOmega hV n j) ∈ₛ fL :=
      fun j hj ↦ (setMem_restrictFn_iff hV).mpr
        ⟨addOmega_mem_addFn hV (isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hL) j hj),
          j, _, hj, rfl⟩
    have hfL : IsMapInto hV fL (succSet hV L) (succSet hV (addOmega hV n L)) :=
      (isMapInto_iff hV).mpr ⟨fun _ hp ↦ by
        obtain ⟨hpf, j, r, hj, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
        exact ⟨j, r, hj, (kuratowskiPair_mem_addFn_iff hV (isTransitiveSet_omegaSet hV _
          (succSet_mem_omegaSet hV hL) j hj)).mp hpf ▸ hmem_succ_add j hj, rfl⟩,
      fun j hj ↦ ⟨_, hfL_mem j hj, fun _ hy ↦ ((kuratowskiPair_mem_addFn_iff hV
        (isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hL) j hj)).mp
          ((setMem_restrictFn_iff hV).mp hy).1).symm⟩⟩
    let w := compFn hV v' fL (succSet hV L); have hwMap_g := compFn_isMapInto hV hfL hv'Map
    have hw_app : ∀ j : V, j ∈ₛ succSet hV L → fnApp hV w j = fnApp hV v' (addOmega hV n j) :=
      fun j hj ↦ by rw [fnApp_compFn hV hfL hv'Map hj,
        fnApp_eq_of_mem hV (isMapInto_isFn hV hfL) (hfL_mem j hj)]
    have hLw_vert : kuratowskiPair hV L w ∈ₛ graphVert hV (treeUnfold hV ga) := by
      rw [setMem_graphVert_treeUnfold_iff, isRootedGraphPath_kuratowskiPair_iff,
        graphPoint_descSubgraph]
      refine (isGraphPath_descSubgraph_iff hV hg.isDirectedGraph
        ((setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩)).mpr
        ⟨hL, hwMap_g, ?_, rfl, fun j hj ↦ ?_⟩
      · rw [hw_app _ (omegaSet_zero_mem_succ hV hL), addOmega_zero, hv'_n]
      · have hj_om := isTransitiveSet_omegaSet hV L hL j hj
        rw [hw_app j ((setMem_succSet_iff hV).mpr (Or.inl hj)), hw_app (succSet hV j)
          ((omegaSet_succ_mem_succ_iff hV hL).mpr hj), addOmega_succ hV n hj_om]
        exact hv'Edge _ ((addOmega_mem_addOmega_iff hV hn hL hj_om).mpr hj)
    have hconcat : IsConcatPath hV n v f L w v' := fun p ↦
      ⟨fun hp ↦ by
        obtain ⟨k, y, hk, -, rfl⟩ := ((isMapInto_iff hV).mp hv'Map).1 p hp
        have hk_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hadd_om) k hk
        refine ⟨k, y, rfl, ?_⟩
        rcases (mem_succ_addOmega_iff hV hn hL hk_om).mp hk with hkn | ⟨j, hj, rfl⟩
        · have hkv :=
            (fnApp_mem_of_isMapInto hV hvMap ((setMem_succSet_iff hV).mpr (Or.inl hkn))).1
          exact Or.inl ⟨hkn, ((fnApp_eq_of_mem hV (isMapInto_isFn hV hv'Map) hp).symm.trans
            (fnApp_eq_of_mem hV (isMapInto_isFn hV hv'Map) (hv_sub _ hkv))) ▸ hkv⟩
        · have hj_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hL) j hj
          refine Or.inr ⟨j, hj, addOmega_mem_addFn hV hj_om, ?_⟩
          rw [← fnApp_eq_of_mem hV (isMapInto_isFn hV hv'Map) hp, ← hw_app j hj]
          exact (fnApp_mem_of_isMapInto hV hwMap_g hj).1,
      fun ⟨_, _, heq, h⟩ ↦ heq ▸ h.elim (fun ⟨_, hkv⟩ ↦ hv_sub _ hkv) fun ⟨j, hj, hjk, hjy⟩ ↦ by
        have hj_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hL) j hj
        rw [← (kuratowskiPair_mem_addFn_iff hV hj_om).mp hjk,
          ← fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap_g) hjy, hw_app j hj]
        exact (fnApp_mem_of_isMapInto hV hv'Map (hmem_succ_add j hj)).1⟩
    exact ⟨kuratowskiPair hV L w, hLw_vert,
      (hphi_mem _ _).mpr ⟨hLw_vert, L, w, v', rfl, hconcat, hq'_eq⟩⟩
  have hphi_iso : IsGraphIsoFun hV phi (treeUnfold hV ga)
      (descSubgraph hV (treeUnfold hV g) q) :=
    ⟨⟨hphi_map, hphi_inj, hphi_surj⟩, by
      rw [graphPoint_descSubgraph]; exact fnApp_eq_of_mem hV (isMapInto_isFn hV hphi_map) hphi_pt,
      fun q₁ q₂ hq₁ hq₂ ↦ ⟨fun hed ↦
        (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr ⟨hphi_edge_gt _ _ _ _
          (fnApp_mem_of_isMapInto hV hphi_map hq₁).1 (fnApp_mem_of_isMapInto hV hphi_map hq₂).1
          hed, (fnApp_mem_of_isMapInto hV hphi_map hq₁).2,
          (fnApp_mem_of_isMapInto hV hphi_map hq₂).2⟩, fun hed ↦ by
        have hed_gt := ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hed).1
        obtain ⟨-, m₁, w₁, v₁, rfl, hv1, hfa1⟩ :=
          (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map hq₁).1
        obtain ⟨-, m₂, w₂, v₂, rfl, hv2, hfa2⟩ :=
          (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map hq₂).1
        rw [hfa1, hfa2, kuratowskiPair_mem_graphEdge_treeUnfold_iff] at hed_gt
        obtain ⟨-, -, _, _, _, heq1, heq2, hsub⟩ := hed_gt
        obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq1
        obtain ⟨hn2_eq, rfl⟩ := (kuratowskiPair_inj hV).mp heq2
        have hq1_p := (setMem_graphVert_treeUnfold_iff hV).mp hq₁
        have hq2_p := (setMem_graphVert_treeUnfold_iff hV).mp hq₂
        obtain ⟨hm₁, hw1Map, -⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hq1_p
        obtain ⟨hm₂, -, -⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hq2_p
        have hm2_eq := addOmega_inj hV hn hm₂ (succSet_mem_omegaSet hV hm₁)
          (by rw [addOmega_succ hV n hm₁, hn2_eq])
        exact (kuratowskiPair_mem_graphEdge_treeUnfold_iff hV).mpr ⟨hq1_p, hq2_p, m₁, w₁, w₂, rfl,
          by rw [hm2_eq], concatPath_subset hV hn hm₁ hm₂ hw1Map hv1 hv2 hsub⟩⟩⟩
  exact isGraphIso_symm hV ⟨isAPG_treeUnfold hV hga_apg,
    isAPG_descSubgraph hV (isAPG_treeUnfold hV hg).isDirectedGraph hq, phi, hphi_iso⟩

end DescSubgraphTreeUnfold

/-! ### 3. Tree equivalence ($\cong^t$), regularity, and bisimulation -/

section TreeIsoSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Tree equivalence $G \cong^t G'$: both `g` and `g'` are APGs with isomorphic tree unfoldings
`IsGraphIso hV (treeUnfold hV g) (treeUnfold hV g')`. -/
def treeIso (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧ IsGraphIso hV (treeUnfold hV g) (treeUnfold hV g')

@[simp]
theorem treeIso_iff {g g' : V} :
    treeIso hV g g' ↔
      IsAPG hV g ∧ IsAPG hV g' ∧ IsGraphIso hV (treeUnfold hV g) (treeUnfold hV g') :=
  Iff.rfl

private lemma isGraphIso_treeUnfold_of_T {m : ℕ} (ps : Fin m → V) {g g' : V} (T : V → V → V)
    (R : V → V → V → Prop) {P : (Fin (m + 2) → V) → Prop} (hP : FODefOn V P)
    (hP_spec : ∀ x y : V, P (Fin.snoc (Fin.snoc ps x) y) ↔ ∃ n v w : V,
      x = kuratowskiPair hV n v ∧ y = kuratowskiPair hV x (kuratowskiPair hV n w) ∧
      ∀ p : V, p ∈ₛ w ↔ R n v p)
    (hg : IsAPG hV g) (hg' : IsAPG hV g')
    (hR : ∀ n v : V, IsRootedGraphPath hV g (kuratowskiPair hV n v) →
      ∀ p : V, p ∈ₛ T n v ↔ R n v p)
    (hT_path : ∀ n v : V, IsRootedGraphPath hV g (kuratowskiPair hV n v) →
      IsRootedGraphPath hV g' (kuratowskiPair hV n (T n v)))
    (hT_inj : ∀ n v₁ v₂ : V, IsRootedGraphPath hV g (kuratowskiPair hV n v₁) →
      IsRootedGraphPath hV g (kuratowskiPair hV n v₂) → T n v₁ = T n v₂ → v₁ = v₂)
    (hT_surj : ∀ n w : V, IsRootedGraphPath hV g' (kuratowskiPair hV n w) →
      ∃ v : V, IsRootedGraphPath hV g (kuratowskiPair hV n v) ∧ T n v = w)
    (hT_pt : T (emptySet hV) (singletonSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g)))
      = singletonSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g')))
    (hT_sub : ∀ n v₁ v₂ : V, IsRootedGraphPath hV g (kuratowskiPair hV n v₁) →
      IsRootedGraphPath hV g (kuratowskiPair hV (succSet hV n) v₂) →
      ((∀ p : V, p ∈ₛ v₁ → p ∈ₛ v₂) ↔ ∀ p : V, p ∈ₛ T n v₁ → p ∈ₛ T (succSet hV n) v₂)) :
    IsGraphIso hV (treeUnfold hV g) (treeUnfold hV g') := by
  let phi := FODefOn.imageSet hV hP ps (graphVert hV (treeUnfold hV g)) fun _ _ _ _ h1 h2 ↦ by
    obtain ⟨_, _, w₁, hq1, hy1, hw1⟩ := (hP_spec _ _).mp h1
    obtain ⟨_, _, w₂, hq2, hy2, hw2⟩ := (hP_spec _ _).mp h2
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (hq1.symm.trans hq2)
    exact hy1.trans ((ext_of_model hV fun p ↦ (hw1 p).trans (hw2 p).symm) ▸ hy2.symm)
  have hphi_mem : ∀ q₁ q₂ : V, kuratowskiPair hV q₁ q₂ ∈ₛ phi ↔
      q₁ ∈ₛ graphVert hV (treeUnfold hV g) ∧ ∃ n v : V, q₁ = kuratowskiPair hV n v ∧
        q₂ = kuratowskiPair hV n (T n v) := fun q₁ q₂ ↦ by
    dsimp only [phi]; rw [FODefOn.setMem_imageSet_iff]; constructor
    · rintro ⟨_, hx, h⟩; obtain ⟨n, v, w, hxn, hpair, hw⟩ := (hP_spec _ _).mp h
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp hpair
      have hxp := hxn ▸ (setMem_graphVert_treeUnfold_iff hV).mp hx
      exact ⟨hx, n, v, hxn, by rw [ext_of_model hV fun p ↦ (hw p).trans (hR n v hxp p).symm]⟩
    · rintro ⟨hx, n, v, hxn, rfl⟩
      exact ⟨q₁, hx, (hP_spec _ _).mpr ⟨n, v, T n v, hxn, rfl,
        hR n v (hxn ▸ (setMem_graphVert_treeUnfold_iff hV).mp hx)⟩⟩
  have hphi_map : IsMapInto hV phi (graphVert hV (treeUnfold hV g))
      (graphVert hV (treeUnfold hV g')) := (isMapInto_iff hV).mpr ⟨fun p hp ↦ by
      obtain ⟨q₁, _, h⟩ := FODefOn.setMem_imageSet_iff.mp hp
      obtain ⟨_, _, _, _, hpair, _⟩ := (hP_spec _ _).mp h
      obtain ⟨hx, n, v, hqn, hq2⟩ := (hphi_mem q₁ _).mp (hpair ▸ hp)
      exact ⟨_, _, hx, (setMem_graphVert_treeUnfold_iff hV).mpr
        (hT_path n v (hqn ▸ (setMem_graphVert_treeUnfold_iff hV).mp hx)),
        by rw [hpair, hqn, hq2]⟩,
    fun q₁ hq₁ ↦ by
      obtain ⟨n, v, hqn, -⟩ := (setMem_graphVert_treeUnfold_iff hV).mp hq₁
      refine ⟨kuratowskiPair hV n (T n v), (hphi_mem _ _).mpr ⟨hq₁, n, v, hqn, rfl⟩,
        fun y hy ↦ ?_⟩
      obtain ⟨-, _, _, hqn', rfl⟩ := (hphi_mem _ _).mp hy
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (hqn.symm.trans hqn'); rfl⟩
  have hphi_inj : IsInjOn hV phi (graphVert hV (treeUnfold hV g)) :=
    (isInjOn_iff_fnApp hV hphi_map).mpr fun q₁ q₂ hq₁ hq₂ heq ↦ by
      obtain ⟨-, n₁, v₁, hq1, hfa1⟩ :=
        (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map hq₁).1
      obtain ⟨-, n₂, v₂, hq2, hfa2⟩ :=
        (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map hq₂).1
      obtain ⟨rfl, hTeq⟩ := (kuratowskiPair_inj hV).mp (hfa1.symm.trans (heq.trans hfa2))
      rw [hq1, hq2, hT_inj n₁ v₁ v₂ (hq1 ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq₁)
        (hq2 ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq₂) hTeq]
  have hphi_surj : IsSurjOnto hV phi (graphVert hV (treeUnfold hV g))
      (graphVert hV (treeUnfold hV g')) := fun q' hq' ↦ by
    obtain ⟨n, w, hq'n, -⟩ := (setMem_graphVert_treeUnfold_iff hV).mp hq'
    obtain ⟨v, hv, hTv⟩ := hT_surj n w (hq'n ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq')
    have hqm := (setMem_graphVert_treeUnfold_iff hV).mpr hv
    exact ⟨kuratowskiPair hV n v, hqm, (hphi_mem _ _).mpr ⟨hqm, n, v, rfl, by rw [hq'n, hTv]⟩⟩
  refine ⟨isAPG_treeUnfold hV hg, isAPG_treeUnfold hV hg', phi,
    ⟨hphi_map, hphi_inj, hphi_surj⟩, ?_, fun q₁ q₂ hq₁ hq₂ ↦ ?_⟩
  · obtain ⟨-, _, _, hq0, hfa⟩ := (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map
      (point_mem_graphVert_treeUnfold hV hg.isDirectedGraph)).1
    rw [graphPoint_treeUnfold] at hq0; obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp hq0
    rw [hfa, graphPoint_treeUnfold, hT_pt]
  · obtain ⟨-, n₁, v₁, hq1, hfa1⟩ := (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map hq₁).1
    obtain ⟨-, n₂, v₂, hq2, hfa2⟩ := (hphi_mem _ _).mp (fnApp_mem_of_isMapInto hV hphi_map hq₂).1
    have hp1 := hq1 ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq₁
    have hp2 := hq2 ▸ (setMem_graphVert_treeUnfold_iff hV).mp hq₂
    have hq1' := hfa1 ▸ (fnApp_mem_of_isMapInto hV hphi_map hq₁).2
    have hq2' := hfa2 ▸ (fnApp_mem_of_isMapInto hV hphi_map hq₂).2
    rw [hfa1, hfa2, hq1, hq2, kuratowskiPair_mem_graphEdge_treeUnfold_iff,
      kuratowskiPair_mem_graphEdge_treeUnfold_iff]
    constructor <;> rintro ⟨-, -, _, _, _, he1, he2, hsub⟩ <;>
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp he1 <;>
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp he2
    · exact ⟨(setMem_graphVert_treeUnfold_iff hV).mp hq1',
        (setMem_graphVert_treeUnfold_iff hV).mp hq2', n₁, _, _, rfl, rfl,
        (hT_sub n₁ v₁ v₂ hp1 hp2).mp hsub⟩
    · exact ⟨hp1, hp2, n₁, v₁, v₂, rfl, rfl, (hT_sub n₁ v₁ v₂ hp1 hp2).mpr hsub⟩

private lemma isGraphIso_treeUnfold_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    IsGraphIso hV (treeUnfold hV g) (treeUnfold hV g') := by
  obtain ⟨hg, hg', f, hf⟩ := hiso
  have hPF : FODefOn V (fun xs : Fin 3 → V ↦ ∃ n v w : V, xs 1 = kuratowskiPair hV n v ∧
      xs 2 = kuratowskiPair hV (xs 1) (kuratowskiPair hV n w) ∧ ∀ p : V, p ∈ₛ w ↔
        ∃ k y z : V, kuratowskiPair hV k y ∈ₛ v ∧ kuratowskiPair hV y z ∈ₛ xs 0 ∧
          p = kuratowskiPair hV k z) :=
    FODefOn.ex (FODefOn.ex (FODefOn.ex ((FODefOn.eq_kuratowskiPair hV 1 3 4).and
      ((FODefOn.letUnique₁ (fun ys ↦ kuratowskiPair hV (ys 3) (ys 5))
          (FODefOn.eq_kuratowskiPair hV 6 3 5) (FODefOn.eq_kuratowskiPair hV 2 1 6)).and
        (FODefOn.all ((FODefOn.of_mem 6 5).iff (FODefOn.ex (FODefOn.ex (FODefOn.ex
          ((FODefOn.mem_kuratowskiPair hV 4 7 8).and ((FODefOn.mem_kuratowskiPair hV 0 8 9).and
            (FODefOn.eq_kuratowskiPair hV 6 7 9))))))))))))
  let T : V → V → V := fun n v ↦ compFn hV f v (succSet hV n)
  let R : V → V → V → Prop := fun _ v p ↦ ∃ k y z : V,
    kuratowskiPair hV k y ∈ₛ v ∧ kuratowskiPair hV y z ∈ₛ f ∧ p = kuratowskiPair hV k z
  refine isGraphIso_treeUnfold_of_T hV ![f] T R hPF (fun _ _ ↦ Iff.rfl) hg hg' (fun n v hv p ↦ ?_)
    (fun n v hv ↦ ?_) (fun n v₁ v₂ hv₁ hv₂ hTeq ↦ ?_) (fun n w hw ↦ ?_)
    (ext_of_model hV fun p ↦ ?_) (fun n v₁ v₂ hv₁ hv₂ ↦ ?_)
  · obtain ⟨_, hvMap, _⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hv
    rw [setMem_compFn_iff]
    refine ⟨fun ⟨k, z, _, ⟨y, hky, hyz⟩, heq⟩ ↦ ⟨k, y, z, hky, hyz, heq⟩,
      fun ⟨k, y, z, hky, hyz, heq⟩ ↦ ?_⟩
    obtain ⟨_, _, hk', _, heq'⟩ := ((isMapInto_iff hV).mp hvMap).1 _ hky
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq'; exact ⟨k, z, hk', ⟨y, hky, hyz⟩, heq⟩
  · have hgp := (isRootedGraphPath_kuratowskiPair_iff hV).mp hv
    have hp' := isGraphIsoFun_isGraphPath hV hf hgp
    rw [hf.2.1, ← fnApp_compFn hV hgp.2.1 hf.1.isMapInto
      ((setMem_succSet_iff hV).mpr (Or.inr rfl))] at hp'
    exact (isRootedGraphPath_kuratowskiPair_iff hV).mpr hp'
  · obtain ⟨_, hv1Map, _⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hv₁
    obtain ⟨_, hv2Map, _⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hv₂
    exact isMapInto_ext hV hv1Map hv2Map fun k hk ↦ (isInjOn_iff_fnApp hV hf.1.isMapInto).mp
      hf.1.isInjOn _ _ (fnApp_mem_of_isMapInto hV hv1Map hk).2
      (fnApp_mem_of_isMapInto hV hv2Map hk).2 (by
        have ha := congrArg (fun u ↦ fnApp hV u k) hTeq
        rwa [fnApp_compFn hV hv1Map hf.1.isMapInto hk,
          fnApp_compFn hV hv2Map hf.1.isMapInto hk] at ha)
  · have hp' := (isRootedGraphPath_kuratowskiPair_iff hV).mp hw
    have hinv := isGraphIsoFun_inv hV hg.point_mem hf
    have hp_v := isGraphIsoFun_isGraphPath hV hinv hp'
    refine ⟨_, (isRootedGraphPath_kuratowskiPair_iff hV).mpr ?_,
      (isMapInto_ext hV hp'.2.1 (compFn_isMapInto hV hp_v.2.1 hf.1.isMapInto) fun k hk ↦ by
        rw [fnApp_compFn hV hp_v.2.1 hf.1.isMapInto hk, fnApp_compFn hV hp'.2.1
          hinv.1.isMapInto hk, fnApp_invFn_right hV hf.1
          (fnApp_mem_of_isMapInto hV hp'.2.1 hk).2]).symm⟩
    rwa [hinv.2.1, ← fnApp_compFn hV hp'.2.1 hinv.1.isMapInto
      ((setMem_succSet_iff hV).mpr (Or.inr rfl))] at hp_v
  · rw [setMem_compFn_iff, setMem_singletonSet_iff]
    refine ⟨fun ⟨_, _, _, ⟨_, hxy, hyz⟩, heq⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨emptySet hV,
      graphPoint hV g', (setMem_succSet_iff hV).mpr (Or.inr rfl), ⟨graphPoint hV g,
        (setMem_singletonSet_iff hV).mpr rfl,
        hf.2.1 ▸ (fnApp_mem_of_isMapInto hV hf.1.isMapInto hg.point_mem).1⟩, rfl⟩⟩
    rw [setMem_singletonSet_iff] at hxy; obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp hxy
    rw [heq, ← fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1.isMapInto) hyz, hf.2.1]
  · have hgp1 := (isRootedGraphPath_kuratowskiPair_iff hV).mp hv₁
    have hgp2 := (isRootedGraphPath_kuratowskiPair_iff hV).mp hv₂
    have hsub : ∀ x : V, x ∈ₛ succSet hV n → x ∈ₛ succSet hV (succSet hV n) :=
      fun _ h ↦ (setMem_succSet_iff hV).mpr (Or.inl h)
    rw [isMapInto_subset_iff_fnApp hV hgp1.2.1 hgp2.2.1 hsub,
      isMapInto_subset_iff_fnApp hV (compFn_isMapInto hV hgp1.2.1 hf.1.isMapInto)
        (compFn_isMapInto hV hgp2.2.1 hf.1.isMapInto) hsub]
    refine ⟨fun h k hk ↦ by rw [fnApp_compFn hV hgp1.2.1 hf.1.isMapInto hk,
        fnApp_compFn hV hgp2.2.1 hf.1.isMapInto (hsub k hk), h k hk], fun h k hk ↦ ?_⟩
    have hwk := h k hk; rw [fnApp_compFn hV hgp1.2.1 hf.1.isMapInto hk,
      fnApp_compFn hV hgp2.2.1 hf.1.isMapInto (hsub k hk)] at hwk
    exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn _ _
      (fnApp_mem_of_isMapInto hV hgp1.2.1 hk).2
      (fnApp_mem_of_isMapInto hV hgp2.2.1 (hsub k hk)).2 hwk

private noncomputable def repointPath (pg₁ pg₂ v : V) : V :=
  insertSet hV (kuratowskiPair hV (emptySet hV) pg₂)
    (sdiffSet hV v (singletonSet hV (kuratowskiPair hV (emptySet hV) pg₁)))

private lemma repointPath_spec {g₁ g₂ n v : V}
    (hg₁ : IsRootedGraphPath hV g₁ (kuratowskiPair hV n v)) (p : V) :
    p ∈ₛ repointPath hV (graphPoint hV g₁) (graphPoint hV g₂) v ↔
      p = kuratowskiPair hV (emptySet hV) (graphPoint hV g₂) ∨
        (∃ k y : V, k ≠ emptySet hV ∧ p = kuratowskiPair hV k y ∧ p ∈ₛ v) := by
  obtain ⟨_, hvMap, hv0, _⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hg₁
  dsimp only [repointPath]
  rw [setMem_insertSet_iff, setMem_sdiffSet_iff, setMem_singletonSet_iff]
  refine or_congr_right ⟨fun ⟨hpv, hpne⟩ ↦ ?_, fun ⟨_, _, hne, heq, hpv⟩ ↦ ⟨hpv, fun h ↦
    hne ((kuratowskiPair_inj hV).mp (heq.symm.trans h)).1⟩⟩
  obtain ⟨k, y, _, _, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hpv
  exact ⟨k, y, fun hk0 ↦ hpne (by
    rw [hk0, ← hv0, fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) (hk0 ▸ hpv)]), rfl, hpv⟩

private lemma repointPath_inv {g₁ g₂ n v : V}
    (hg₁ : IsRootedGraphPath hV g₁ (kuratowskiPair hV n v)) :
    repointPath hV (graphPoint hV g₂) (graphPoint hV g₁)
      (repointPath hV (graphPoint hV g₁) (graphPoint hV g₂) v) = v := by
  obtain ⟨hn, hvMap, hv0, _⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hg₁
  refine ext_of_model hV fun p ↦ ?_; dsimp only [repointPath]
  simp only [setMem_insertSet_iff, setMem_sdiffSet_iff, setMem_singletonSet_iff]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hv0 ▸ (fnApp_mem_of_isMapInto hV hvMap
    (omegaSet_zero_mem_succ hV hn)).1) fun ⟨h2, hpne⟩ ↦ h2.elim (fun h1 ↦ (hpne h1).elim)
    (·.1), fun hpv ↦ ?_⟩
  by_cases h0 : p = kuratowskiPair hV (emptySet hV) (graphPoint hV g₁); · exact Or.inl h0
  refine Or.inr ⟨Or.inr ⟨hpv, h0⟩, fun heq ↦ ?_⟩
  obtain ⟨k, _, _, _, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hpv
  have hk0 := ((kuratowskiPair_inj hV).mp heq).1
  exact h0 (by rw [hk0, ← hv0, fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) (hk0 ▸ hpv)])

private lemma repointPath_mono {g₁ g₂ n₁ n₂ v₁ v₂ : V}
    (hv₁ : IsRootedGraphPath hV g₁ (kuratowskiPair hV n₁ v₁))
    (hv₂ : IsRootedGraphPath hV g₁ (kuratowskiPair hV n₂ v₂))
    (hsub : ∀ p : V, p ∈ₛ v₁ → p ∈ₛ v₂) (p : V)
    (hp : p ∈ₛ repointPath hV (graphPoint hV g₁) (graphPoint hV g₂) v₁) :
    p ∈ₛ repointPath hV (graphPoint hV g₁) (graphPoint hV g₂) v₂ := by
  rcases (repointPath_spec hV (g₂ := g₂) hv₁ p).mp hp with rfl | ⟨k, y, hne, rfl, hmem⟩
  · exact (repointPath_spec hV (g₂ := g₂) hv₂ _).mpr (Or.inl rfl)
  · exact (repointPath_spec hV (g₂ := g₂) hv₂ _).mpr (Or.inr ⟨k, y, hne, rfl, hsub _ hmem⟩)

private lemma isRootedGraphPath_repointPath {g₁ g₂ : V} (hap : approxRel hV g₁ g₂) {n v : V}
    (hnv : IsRootedGraphPath hV g₁ (kuratowskiPair hV n v)) : IsRootedGraphPath hV g₂
      (kuratowskiPair hV n (repointPath hV (graphPoint hV g₁) (graphPoint hV g₂) v)) := by
  obtain ⟨hg₁, hg₂, hmatch, -⟩ := hap
  obtain ⟨hn, hvMap, hv0, -, hvEdge⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hnv
  let w := repointPath hV (graphPoint hV g₁) (graphPoint hV g₂) v
  have hw_mem := repointPath_spec hV (g₂ := g₂) hnv
  by_cases hn0 : n = emptySet hV
  · subst hn0
    have hw0 : IsMapInto hV w (succSet hV (emptySet hV)) (graphVert hV g₂) :=
      (isMapInto_iff hV).mpr ⟨fun p hp ↦ ((hw_mem p).mp hp).elim
        (fun h ↦ ⟨_, _, (setMem_succSet_iff hV).mpr (Or.inr rfl), hg₂.point_mem, h⟩)
        (fun ⟨_, _, hne, heq, hpv⟩ ↦ by
          obtain ⟨k', _, hk', -, heq'⟩ := ((isMapInto_iff hV).mp hvMap).1 _ hpv
          exact (hne (((kuratowskiPair_inj hV).mp (heq.symm.trans heq')).1.trans
            (eq_emptySet_of_mem_succ_empty hV hk'))).elim), fun k hk ↦ by
          rw [eq_emptySet_of_mem_succ_empty hV hk]
          exact ⟨graphPoint hV g₂, (hw_mem _).mpr (Or.inl rfl), fun y hy ↦
            ((hw_mem _).mp hy).elim (fun h ↦ ((kuratowskiPair_inj hV).mp h).2)
              fun ⟨_, _, hne, h, _⟩ ↦ (hne ((kuratowskiPair_inj hV).mp h).1.symm).elim⟩⟩
    exact (isRootedGraphPath_kuratowskiPair_iff hV).mpr ⟨hn, hw0,
      fnApp_eq_of_mem hV (isMapInto_isFn hV hw0) ((hw_mem _).mpr (Or.inl rfl)),
      rfl, fun k hk ↦ (not_setMem_emptySet hV k hk).elim⟩
  · have h0n := omegaSet_zero_mem_of_ne hV hn hn0; let a := fnApp hV v (succSet hV (emptySet hV))
    have ha_ch1 : a ∈ₛ graphChildren hV g₁ (graphPoint hV g₁) := (setMem_graphChildren_iff hV).mpr
      ⟨(fnApp_mem_of_isMapInto hV hvMap ((omegaSet_succ_mem_succ_iff hV hn).mpr h0n)).2,
        hv0 ▸ hvEdge (emptySet hV) h0n⟩
    obtain ⟨a', ha'_ch2, hsub_eq⟩ := hmatch a ha_ch1
    have ha_eq : a = a' := (graphPoint_descSubgraph hV g₁ a).symm.trans
      ((congrArg (graphPoint hV) hsub_eq).trans (graphPoint_descSubgraph hV g₂ a'))
    subst ha_eq
    have hreach_a : ∀ k : V, k ∈ₛ succSet hV n → k ≠ emptySet hV →
        ReachableInGraph hV g₁ a (fnApp hV v k) := fun k hk hkne ↦ by
      have hP : FODefOn V (fun xs : Fin 5 → V ↦ (xs 4 ∈ₛ xs 0 ∧ xs 4 ≠ emptySet hV) → ∃ y : V,
          kuratowskiPair hV (xs 4) y ∈ₛ xs 1 ∧ ReachableInGraph hV (xs 2) (xs 3) y) :=
        ((FODefOn.of_mem 4 0).and ((UniformFODef.eq_emptySet 4).not.foDefOn V hV)).imp
          (FODefOn.ex ((FODefOn.mem_kuratowskiPair hV 1 4 5).and
            ((UniformFODef.of_formula (BoundedFormula.reachableInGraphB 2 3 5)).congr
              (fun _ _ hV' _ ↦ BoundedFormula.realize_reachableInGraphB hV' _ _ _ _ _)
              |>.foDefOn V hV)))
      obtain ⟨y, hy, hreach⟩ := omegaSet_induction hV hP ![succSet hV n, v, g₁, a]
        (fun ⟨_, h0⟩ ↦ (h0 rfl).elim) (fun j _ ih ⟨hjs, _⟩ ↦ by
          have hj_n := (omegaSet_succ_mem_succ_iff hV hn).mp hjs
          by_cases hj0 : j = emptySet hV
          · subst hj0; exact ⟨a, (fnApp_mem_of_isMapInto hV hvMap hjs).1,
              reachableInGraph_self hV ((setMem_graphChildren_iff hV).mp ha_ch1).1⟩
          · obtain ⟨y, hy, hreach⟩ := ih ⟨(setMem_succSet_iff hV).mpr (Or.inl hj_n), hj0⟩
            have hms := fnApp_mem_of_isMapInto hV hvMap hjs
            exact ⟨fnApp hV v (succSet hV j), hms.1, reachableInGraph_step hV hreach hms.2
              ((fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hy) ▸ hvEdge j hj_n)⟩)
        k (isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn) k hk) ⟨hk, hkne⟩
      exact (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hy) ▸ hreach
    have hv_in_sub : ∀ k : V, k ∈ₛ succSet hV n → k ≠ emptySet hV →
        fnApp hV v k ∈ₛ graphVert hV (descSubgraph hV g₁ a) := fun k hk hkne ↦
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨(fnApp_mem_of_isMapInto hV hvMap hk).2, hreach_a k hk hkne⟩
    have hwMap : IsMapInto hV w (succSet hV n) (graphVert hV g₂) := (isMapInto_iff hV).mpr
      ⟨fun p hp ↦ ((hw_mem p).mp hp).elim
        (fun h ↦ ⟨_, _, omegaSet_zero_mem_succ hV hn, hg₂.point_mem, h⟩)
        (fun ⟨k, y, hne, heq, hpv⟩ ↦ by
          obtain ⟨_, _, hk', _, heq'⟩ := ((isMapInto_iff hV).mp hvMap).1 _ hpv
          obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (heq.symm.trans heq')
          have hsub := hv_in_sub k hk' hne
          rw [hsub_eq, setMem_graphVert_descSubgraph_iff] at hsub
          exact ⟨k, y, hk', (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap)
            (heq ▸ hpv)).symm ▸ hsub.1, heq⟩),
      fun k hk ↦ by
        by_cases hk0 : k = emptySet hV
        · subst hk0; exact ⟨graphPoint hV g₂, (hw_mem _).mpr (Or.inl rfl), fun y hy ↦
            ((hw_mem _).mp hy).elim (fun h ↦ ((kuratowskiPair_inj hV).mp h).2)
              fun ⟨_, _, hne, h, _⟩ ↦ (hne ((kuratowskiPair_inj hV).mp h).1.symm).elim⟩
        · exact ⟨fnApp hV v k, (hw_mem _).mpr (Or.inr ⟨k, _, hk0, rfl,
            (fnApp_mem_of_isMapInto hV hvMap hk).1⟩), fun y hy ↦ ((hw_mem _).mp hy).elim
              (fun h ↦ (hk0 ((kuratowskiPair_inj hV).mp h).1).elim) fun ⟨_, _, _, heq, hky'⟩ ↦ by
                obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
                exact (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hky').symm⟩⟩
    have hw_app0 := fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap) ((hw_mem _).mpr (Or.inl rfl))
    have hw_app_ne : ∀ k : V, k ∈ₛ succSet hV n → k ≠ emptySet hV →
        fnApp hV w k = fnApp hV v k := fun k hk hne ↦ fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap)
      ((hw_mem _).mpr (Or.inr ⟨k, _, hne, rfl, (fnApp_mem_of_isMapInto hV hvMap hk).1⟩))
    refine (isRootedGraphPath_kuratowskiPair_iff hV).mpr ⟨hn, hwMap, hw_app0, rfl, fun k hk ↦ ?_⟩
    have hsk_sn := (omegaSet_succ_mem_succ_iff hV hn).mpr hk
    have hsk_ne : succSet hV k ≠ emptySet hV := fun h0 ↦
      not_setMem_emptySet hV k (h0 ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl))
    by_cases hk0 : k = emptySet hV
    · subst hk0; rw [hw_app0, hw_app_ne _ hsk_sn hsk_ne]
      exact ((setMem_graphChildren_iff hV).mp ha'_ch2).2
    · have hk_sn : k ∈ₛ succSet hV n := (setMem_succSet_iff hV).mpr (Or.inl hk)
      rw [hw_app_ne k hk_sn hk0, hw_app_ne _ hsk_sn hsk_ne]
      have hed := descSubgraph_edge_mem_of_src hV hg₁.isDirectedGraph
        (hv_in_sub k hk_sn hk0) (hvEdge k hk)
      rw [hsub_eq, kuratowskiPair_mem_graphEdge_descSubgraph_iff] at hed; exact hed.1

private lemma isGraphIso_treeUnfold_of_approxRel {g g' : V} (hap : approxRel hV g g') :
    IsGraphIso hV (treeUnfold hV g) (treeUnfold hV g') := by
  have ⟨hg, hg', _, _⟩ := hap
  have hPR : FODefOn V (fun xs : Fin 4 → V ↦ ∃ n v w : V, xs 2 = kuratowskiPair hV n v ∧
      xs 3 = kuratowskiPair hV (xs 2) (kuratowskiPair hV n w) ∧
      ∀ p : V, p ∈ₛ w ↔ p = kuratowskiPair hV (emptySet hV) (xs 1) ∨
        (∃ k y : V, k ≠ emptySet hV ∧ p = kuratowskiPair hV k y ∧ p ∈ₛ v)) :=
    FODefOn.ex (FODefOn.ex (FODefOn.ex ((FODefOn.eq_kuratowskiPair hV 2 4 5).and
      ((FODefOn.letUnique₁ (fun ys ↦ kuratowskiPair hV (ys 4) (ys 6))
          (FODefOn.eq_kuratowskiPair hV 7 4 6) (FODefOn.eq_kuratowskiPair hV 3 2 7)).and
        (FODefOn.all ((FODefOn.of_mem 7 6).iff ((FODefOn.letUnique₁ (fun _ ↦ emptySet hV)
            (FODefOn.eq_emptySet hV 8) (FODefOn.eq_kuratowskiPair hV 7 8 1)).or
          (FODefOn.ex (FODefOn.ex (((UniformFODef.eq_emptySet 8).not.foDefOn V hV).and
            ((FODefOn.eq_kuratowskiPair hV 7 8 9).and (FODefOn.of_mem 7 5))))))))))))
  let T : V → V → V := fun _ v ↦ repointPath hV (graphPoint hV g) (graphPoint hV g') v
  let R : V → V → V → Prop := fun _ v p ↦ p = kuratowskiPair hV (emptySet hV) (graphPoint hV g') ∨
    (∃ k y : V, k ≠ emptySet hV ∧ p = kuratowskiPair hV k y ∧ p ∈ₛ v)
  refine isGraphIso_treeUnfold_of_T hV ![graphPoint hV g, graphPoint hV g'] T R hPR
    (fun _ _ ↦ Iff.rfl) hg hg' (fun _ _ hv ↦ repointPath_spec hV (g₂ := g') hv)
    (fun _ _ hv ↦ isRootedGraphPath_repointPath hV hap hv) (fun _ v₁ v₂ hv₁ hv₂ hTeq ↦ by
      rw [← repointPath_inv hV (g₂ := g') hv₁, ← repointPath_inv hV (g₂ := g') hv₂]
      exact congrArg (repointPath hV (graphPoint hV g') (graphPoint hV g)) hTeq)
    (fun _ w hw ↦ ⟨_, isRootedGraphPath_repointPath hV (approxRel_symm hV hap) hw,
      repointPath_inv hV (g₂ := g) hw⟩)
    (ext_of_model hV fun _ ↦ by
      have hp0 := (setMem_graphVert_treeUnfold_iff hV).mp
        (point_mem_graphVert_treeUnfold hV hg.isDirectedGraph)
      rw [graphPoint_treeUnfold] at hp0
      rw [repointPath_spec hV (g₂ := g') hp0, setMem_singletonSet_iff, setMem_singletonSet_iff]
      exact ⟨fun h ↦ h.elim id fun ⟨_, _, hne, heq, hmem⟩ ↦
        (hne ((kuratowskiPair_inj hV).mp (heq.symm.trans hmem)).1).elim, Or.inl⟩)
    (fun _ v₁ v₂ hv₁ hv₂ ↦ ⟨repointPath_mono hV hv₁ hv₂, fun h p hp ↦ by
      have h' := repointPath_mono hV (g₂ := g) (isRootedGraphPath_repointPath hV hap hv₁)
        (isRootedGraphPath_repointPath hV hap hv₂) h
      rw [repointPath_inv hV (g₂ := g') hv₁, repointPath_inv hV (g₂ := g') hv₂] at h'
      exact h' p hp⟩)

/-- `treeIso hV` is a regular graph relation on APGs. -/
theorem isRegularGraphRel_treeIso : IsRegularGraphRel hV (treeIso hV) :=
  ⟨fun _ _ h ↦ ⟨h.1, h.2.1⟩, fun _ hg ↦ ⟨hg, hg, isGraphIso_refl hV (isAPG_treeUnfold hV hg)⟩,
   fun _ _ h ↦ ⟨h.2.1, h.1, isGraphIso_symm hV h.2.2⟩,
   fun _ _ _ h₁₂ h₂₃ ↦ ⟨h₁₂.1, h₂₃.2.1, isGraphIso_trans hV h₁₂.2.2 h₂₃.2.2⟩,
   fun _ _ hap ↦ ⟨hap.1, hap.2.1, isGraphIso_treeUnfold_of_approxRel hV hap⟩,
   fun _ _ hi ↦ ⟨hi.isAPG_left, hi.isAPG_right, isGraphIso_treeUnfold_of_isGraphIso hV hi⟩⟩

private lemma graphChildren_treeUnfold_iff {g q : V} (hg : IsAPG hV g) :
    q ∈ₛ graphChildren hV (treeUnfold hV g) (graphPoint hV (treeUnfold hV g)) ↔
      ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
        q = kuratowskiPair hV (succSet hV (emptySet hV))
          (pairSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g))
            (kuratowskiPair hV (succSet hV (emptySet hV)) a)) := by
  rw [setMem_graphChildren_iff, graphPoint_treeUnfold, setMem_graphVert_treeUnfold_iff,
    kuratowskiPair_mem_graphEdge_treeUnfold_iff]; constructor
  · rintro ⟨hq, -, -, _, _, v₂, heq1, rfl, -⟩
    obtain ⟨rfl, -⟩ := (kuratowskiPair_inj hV).mp heq1
    obtain ⟨-, hv2Map, hv2_0, -, hv2Edge⟩ := (isRootedGraphPath_kuratowskiPair_iff hV).mp hq
    let a := fnApp hV v₂ (succSet hV (emptySet hV))
    have ha_mem := fnApp_mem_of_isMapInto hV hv2Map ((setMem_succSet_iff hV).mpr (Or.inr rfl))
    refine ⟨a, (setMem_graphChildren_iff hV).mpr
      ⟨ha_mem.2, hv2_0 ▸ hv2Edge (emptySet hV) ((setMem_succSet_iff hV).mpr (Or.inr rfl))⟩, ?_⟩
    congr 1; refine ext_of_model hV fun p ↦ ?_; rw [setMem_pairSet_iff]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ hv2_0 ▸ (fnApp_mem_of_isMapInto hV
      hv2Map (omegaSet_zero_mem_succ hV
        (succSet_mem_omegaSet hV (emptySet_mem_omegaSet hV)))).1) fun heq ↦ heq ▸ ha_mem.1⟩
    obtain ⟨k, _, hk, -, rfl⟩ := ((isMapInto_iff hV).mp hv2Map).1 p hp
    rcases (setMem_succSet_iff hV).mp hk with h0 | rfl
    · rw [eq_emptySet_of_mem_succ_empty hV h0] at hp ⊢
      exact Or.inl (by rw [← hv2_0, fnApp_eq_of_mem hV (isMapInto_isFn hV hv2Map) hp])
    · exact Or.inr (by rw [← fnApp_eq_of_mem hV (isMapInto_isFn hV hv2Map) hp])
  · rintro ⟨a, ha, rfl⟩; obtain ⟨ha_v, ha_ed⟩ := (setMem_graphChildren_iff hV).mp ha
    let s0 := succSet hV (emptySet hV)
    let w :=
      pairSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g)) (kuratowskiPair hV s0 a)
    have h0_ne_s0 : emptySet hV ≠ s0 := fun h ↦ by
      have hm : emptySet hV ∈ₛ s0 := (setMem_succSet_iff hV).mpr (Or.inr rfl)
      rw [← h] at hm; exact not_setMem_emptySet hV _ hm
    have hwMap : IsMapInto hV w (succSet hV s0) (graphVert hV g) := (isMapInto_iff hV).mpr
      ⟨fun _ hp ↦ ((setMem_pairSet_iff hV).mp hp).elim
        (fun h ↦ ⟨emptySet hV, _, (setMem_succSet_iff hV).mpr (Or.inl
          ((setMem_succSet_iff hV).mpr (Or.inr rfl))), hg.point_mem, h⟩)
        (fun h ↦ ⟨s0, a, (setMem_succSet_iff hV).mpr (Or.inr rfl), ha_v, h⟩),
      fun _ hk ↦ ((setMem_succSet_iff hV).mp hk).elim
        (fun h0 ↦ by
          rw [eq_emptySet_of_mem_succ_empty hV h0]
          exact ⟨graphPoint hV g, (setMem_pairSet_iff hV).mpr (Or.inl rfl), fun y hy ↦
            ((setMem_pairSet_iff hV).mp hy).elim (fun h1 ↦ ((kuratowskiPair_inj hV).mp h1).2)
              fun h2 ↦ (h0_ne_s0 ((kuratowskiPair_inj hV).mp h2).1).elim⟩)
        (fun heq ↦ heq ▸ ⟨a, (setMem_pairSet_iff hV).mpr (Or.inr rfl), fun y hy ↦
          ((setMem_pairSet_iff hV).mp hy).elim (fun h1 ↦ (h0_ne_s0.symm
            ((kuratowskiPair_inj hV).mp h1).1).elim) fun h2 ↦ ((kuratowskiPair_inj hV).mp h2).2⟩)⟩
    have hw0 := fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap)
      ((setMem_pairSet_iff hV).mpr (Or.inl rfl))
    have hws0 := fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap)
      ((setMem_pairSet_iff hV).mpr (Or.inr rfl))
    have hw_path : IsRootedGraphPath hV g (kuratowskiPair hV s0 w) :=
      (isRootedGraphPath_kuratowskiPair_iff hV).mpr
        ⟨succSet_mem_omegaSet hV (emptySet_mem_omegaSet hV), hwMap, hw0, rfl, fun k hk ↦ by
          rw [eq_emptySet_of_mem_succ_empty hV hk, hw0, hws0]; exact ha_ed⟩
    have hp0 := point_mem_graphVert_treeUnfold hV hg.isDirectedGraph
    rw [graphPoint_treeUnfold, setMem_graphVert_treeUnfold_iff] at hp0
    exact ⟨hw_path, hp0, hw_path, emptySet hV, _, w, rfl, rfl, fun p hp ↦
      (setMem_pairSet_iff hV).mpr (Or.inl ((setMem_singletonSet_iff hV).mp hp))⟩

/-- `treeIso hV` is a bisimulation on APGs (`IsBisimGraphRel`). -/
theorem isBisimGraphRel_treeIso : IsBisimGraphRel hV (treeIso hV) := by
  have hfwd : ∀ g g' : V, treeIso hV g g' → ∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
      ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
        treeIso hV (descSubgraph hV g a) (descSubgraph hV g' a') := by
    rintro g g' ⟨hg, hg', -, -, f, hf⟩ a ha
    let s0 := succSet hV (emptySet hV)
    let w :=
      pairSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g)) (kuratowskiPair hV s0 a)
    have hqa_ch := (graphChildren_treeUnfold_iff hV hg).mpr ⟨a, ha, rfl⟩
    have hqa_v := ((setMem_graphChildren_iff hV).mp hqa_ch).1
    have hgt := isAPG_treeUnfold hV hg; have hgt' := isAPG_treeUnfold hV hg'
    have hfq_ch : fnApp hV f (kuratowskiPair hV s0 w) ∈ₛ
        graphChildren hV (treeUnfold hV g') (graphPoint hV (treeUnfold hV g')) := by
      rw [← hf.2.1]; exact (isGraphIsoFun_graphChildren hV hf hgt.point_mem).mpr ⟨_, hqa_ch, rfl⟩
    obtain ⟨a', ha', hfq_eq⟩ := (graphChildren_treeUnfold_iff hV hg').mp hfq_ch
    let w' :=
      pairSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g')) (kuratowskiPair hV s0 a')
    have hfq_v : kuratowskiPair hV s0 w' ∈ₛ graphVert hV (treeUnfold hV g') :=
      hfq_eq ▸ ((setMem_graphChildren_iff hV).mp hfq_ch).1
    have hwa_fn : ∀ {g₀ a₀ w₀ : V}, kuratowskiPair hV s0 w₀ ∈ₛ graphVert hV (treeUnfold hV g₀) →
        w₀ = pairSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV g₀))
          (kuratowskiPair hV s0 a₀) → fnApp hV w₀ s0 = a₀ := fun hqv hw_eq ↦
      fnApp_eq_of_mem hV (isMapInto_isFn hV ((isRootedGraphPath_kuratowskiPair_iff hV).mp
        ((setMem_graphVert_treeUnfold_iff hV).mp hqv)).2.1)
        (hw_eq ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl))
    have hiso_sub := isGraphIso_descSubgraph hV hgt hgt' hf hqa_v; rw [hfq_eq] at hiso_sub
    have hiso1 := isGraphIso_descSubgraph_treeUnfold hV hg hqa_v; rw [hwa_fn hqa_v rfl] at hiso1
    have hiso2 := isGraphIso_descSubgraph_treeUnfold hV hg' hfq_v; rw [hwa_fn hfq_v rfl] at hiso2
    exact ⟨a', ha',
      isAPG_descSubgraph hV hg.isDirectedGraph ((setMem_graphChildren_iff hV).mp ha).1,
      isAPG_descSubgraph hV hg'.isDirectedGraph ((setMem_graphChildren_iff hV).mp ha').1,
      isGraphIso_trans hV (isGraphIso_symm hV hiso1) (isGraphIso_trans hV hiso_sub hiso2)⟩
  refine ⟨fun _ _ h ↦ ⟨h.1, h.2.1⟩, fun g g' h ↦ ⟨hfwd g g' h, fun b' hb' ↦ ?_⟩⟩
  obtain ⟨b, hb, hsim⟩ := hfwd g' g ((isRegularGraphRel_treeIso hV).symm h) b' hb'
  exact ⟨b, hb, (isRegularGraphRel_treeIso hV).symm hsim⟩

end TreeIsoSection

/-! ### 4. Syntactic formulas and uniform definability -/

namespace BoundedFormula

private def eqTreeUnfoldB2 : Language.set.BoundedFormula Empty 2 :=
  let g8 : Fin 9 := (1 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let t10 : Fin 10 :=
    (0 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let vSp : Language.set.BoundedFormula Empty 8 :=
    ((bmem (Fin.last 8) (Fin.last 7).castSucc).iff (isRootedGraphPathB g8 (Fin.last 8))).all
  let eSp : Language.set.BoundedFormula Empty 10 :=
    ((bmem (Fin.last 10) (Fin.last 9).castSucc).iff
      (bmem (Fin.last 10) (Fin.last 8).castSucc.castSucc ⊓
        isTreeUnfoldEdgePairB (Fin.last 10))).all
  letExistsB (isEmptyB (Fin.last 2)) (letExistsB (eqGraphPointB (Fin.last 3)
    (1 : Fin 2).castSucc.castSucc) (letExistsB (isPairB (Fin.last 4)
      (Fin.last 2).castSucc.castSucc (Fin.last 3).castSucc) (letExistsB (isPairSetB (Fin.last 5)
      (Fin.last 4).castSucc (Fin.last 4).castSucc) (letExistsB (isPairB (Fin.last 6)
        (Fin.last 2).castSucc.castSucc.castSucc.castSucc (Fin.last 5).castSucc)
      (letExistsB vSp (letExistsB (isCartProdB (Fin.last 8) (Fin.last 7).castSucc
        (Fin.last 7).castSucc) (letExistsB eSp (isTripleB t10 (Fin.last 7).castSucc.castSucc
          (Fin.last 9) (Fin.last 6).castSucc.castSucc.castSucc))))))))

/-- Universe-free formula asserting `xs t = treeUnfold hV (xs g)`. -/
def eqTreeUnfoldB {n : ℕ} (t g : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 eqTreeUnfoldB2 t g

@[simp]
theorem realize_eqTreeUnfoldB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (t g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqTreeUnfoldB t g).Realize v xs ↔ xs t = treeUnfold hV (xs g) := by
  simp only [eqTreeUnfoldB, realize_plug2, eqTreeUnfoldB2, realize_letExistsB, realize_isEmptyB,
    realize_eqGraphPointB hV, realize_isPairB_iff_isKuratowskiPair, realize_isPairSetB,
    realize_all, realize_iff, realize_bmem, realize_isRootedGraphPathB hV, realize_isCartProdB hV,
    realize_inf, realize_isTreeUnfoldEdgePairB hV, realize_isTripleB, isKuratowskiPair_iff_eq hV,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨e0, he0, _, rfl, _, rfl, sp0, hsp0, _, rfl, vert, hvert, _, rfl, edge, hedge,
      _, rfl, htr⟩
    have he0_eq := ext_of_model hV fun z ↦
      ⟨fun hz ↦ (he0 z hz).elim, fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩
    have hsp0_eq : sp0 = singletonSet hV (kuratowskiPair hV e0 (graphPoint hV (xs g))) :=
      ext_of_model hV fun z ↦ by rw [hsp0 z, or_self, setMem_singletonSet_iff]
    have hvert_eq :=
      ext_of_model hV fun q ↦ (hvert q).trans (setMem_graphVert_treeUnfold_iff hV).symm
    have hedge_eq : edge = graphEdge hV (treeUnfold hV (xs g)) := ext_of_model hV fun q ↦
      (hedge q).trans (by
        conv_rhs => rw [treeUnfold_def, graphEdge_mkGraph, setMem_sepFormulaSet_iff]
        simp only [realize_isTreeUnfoldEdgePairB hV]
        rw [hvert_eq, treeUnfold_def, graphVert_mkGraph]; rfl)
    rw [he0_eq] at hsp0_eq
    rw [htr, hvert_eq, hedge_eq, he0_eq, hsp0_eq, ← graphPoint_treeUnfold,
      ← mkGraph_def, ← mkGraph_treeUnfold]
  · intro ht; let vert := graphVert hV (treeUnfold hV (xs g))
    refine ⟨emptySet hV, not_setMem_emptySet hV, graphPoint hV (xs g), rfl, _, rfl,
      singletonSet hV (kuratowskiPair hV (emptySet hV) (graphPoint hV (xs g))),
      fun _ ↦ by rw [setMem_singletonSet_iff, or_self], _, rfl, vert,
      fun _ ↦ setMem_graphVert_treeUnfold_iff hV, cartProd hV vert vert, rfl,
      graphEdge hV (treeUnfold hV (xs g)), fun _ ↦ by
        conv_lhs => rw [treeUnfold_def, graphEdge_mkGraph, setMem_sepFormulaSet_iff]
        simp only [realize_isTreeUnfoldEdgePairB hV]
        rw [show vert = graphVert hV (treeUnfold hV (xs g)) from rfl, treeUnfold_def,
          graphVert_mkGraph]; rfl,
      _, rfl, by rw [ht, ← graphPoint_treeUnfold hV (xs g), ← mkGraph_def, ← mkGraph_treeUnfold]⟩

/-- Universe-free formula asserting `treeIso hV (xs g) (xs g')`. -/
def treeIsoB {n : ℕ} (g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (isAPGB (0 : Fin 2) ⊓ (isAPGB (1 : Fin 2) ⊓
    letExistsB (eqTreeUnfoldB (Fin.last 2) (0 : Fin 2).castSucc)
      (letExistsB (eqTreeUnfoldB (Fin.last 3) (1 : Fin 2).castSucc.castSucc)
        (isGraphIsoB (Fin.last 2).castSucc (Fin.last 3))))) g g'

@[simp]
theorem realize_treeIsoB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (treeIsoB g g').Realize v xs ↔ treeIso hV (xs g) (xs g') := by
  simp only [treeIsoB, realize_plug2, realize_inf, realize_isAPGB hV, realize_letExistsB,
    realize_eqTreeUnfoldB hV, realize_isGraphIsoB hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, treeIso_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, ht, _, ht', hiso⟩ ↦ ht ▸ ht' ▸ hiso, fun hiso ↦ ⟨_, rfl, _, rfl, hiso⟩⟩

end BoundedFormula

theorem UniformFODef.isRootedGraphPath {n : ℕ} (g q : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsRootedGraphPath hV (xs g) (xs q)) :=
  (UniformFODef.of_formula (BoundedFormula.isRootedGraphPathB g q)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isRootedGraphPathB hV g q _ _

theorem UniformFODef.eq_treeUnfold {n : ℕ} (t g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs t = treeUnfold hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.eqTreeUnfoldB t g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqTreeUnfoldB hV t g _ _

theorem UniformFODef.treeIso {n : ℕ} (g g' : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ treeIso hV (xs g) (xs g')) :=
  (UniformFODef.of_formula (BoundedFormula.treeIsoB g g')).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_treeIsoB hV g g' _ _

/-! ### 5. Scott's Anti-Foundation Axiom ($\mathrm{SAFA}$) and `ZFSet` witnesses -/

/-- Any tree equivalence pair lies inside the maximum bisimulation `maxBisim`. -/
theorem maxBisim_of_treeIso {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {g g' : V} (h : treeIso hV g g') : maxBisim hV g g' :=
  maxBisim_of_isBisimGraphRel hV ((UniformFODef.treeIso 0 1).foDefOn V hV)
    (isBisimGraphRel_treeIso hV) h

/-- Scott's Anti-Foundation Axiom $\mathrm{SAFA} := \mathrm{AFA}^{\cong^t}$. -/
def SAFA {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) : Prop :=
  IsAFASim hV (treeIso hV)

@[simp]
theorem safa_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    SAFA hV ↔ IsAFASim hV (treeIso hV) := Iff.rfl

/-- Scott's $\mathrm{SAFA}$ implies normality (`IsNormalAFA`). -/
theorem isNormalAFA_of_safa {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (hs : SAFA hV) : IsNormalAFA hV :=
  isNormalAFA_of_isAFASim hV (isRegularGraphRel_treeIso hV) hs

/-- Universe-free sentence expressing Scott's $\mathrm{SAFA}$. -/
def safaSentence : Language.set.Sentence := afaSimSentence (BoundedFormula.treeIsoB 0 1)

@[simp]
theorem realize_safaSentence {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    (V ⊨ safaSentence) ↔ SAFA hV := by
  rw [safaSentence, realize_afaSimSentence hV, safa_iff, show (fun x y ↦
    (BoundedFormula.treeIsoB 0 1).Realize Empty.elim ![x, y]) = treeIso hV from
      funext₂ fun x y ↦ propext (BoundedFormula.realize_treeIsoB hV 0 1 Empty.elim ![x, y])]

/-- Concrete positive and negative `ZFSet` witnesses for tree unfoldings and tree equivalence. -/
theorem zfset_treeUnfold_witnesses :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    let x0 := emptySet hZF
    let q1 := mkGraph hZF (singletonSet hZF x0) (singletonSet hZF (kuratowskiPair hZF x0 x0)) x0
    let g0 := mkGraph hZF (singletonSet hZF x0) (emptySet hZF) x0
    IsAPG hZF (treeUnfold hZF q1) ∧ HasParentlessPoint hZF (treeUnfold hZF q1) ∧
      treeIso hZF q1 (rootExt hZF q1) ∧ ¬ treeIso hZF g0 q1 := by
  intro hZF x0 q1 g0
  have hq1 : IsAPG hZF q1 := isAPG_mkGraph hZF ((isRelOn_iff hZF).mpr fun p hp ↦
    ⟨x0, x0, (setMem_singletonSet_iff hZF).mpr rfl, (setMem_singletonSet_iff hZF).mpr rfl,
      (setMem_singletonSet_iff hZF).mp hp⟩) ((setMem_singletonSet_iff hZF).mpr rfl) fun a ha ↦ by
    rw [setMem_singletonSet_iff] at ha; subst ha
    exact reachableInGraph_self hZF (by rw [graphVert_mkGraph, setMem_singletonSet_iff])
  refine ⟨isAPG_treeUnfold hZF hq1, hasParentlessPoint_treeUnfold hZF q1,
    (isRegularGraphRel_treeIso hZF).of_approxRel (approxRel_rootExt hZF hq1), fun htree ↦ ?_⟩
  have hx0_ch : x0 ∈ₛ graphChildren hZF q1 (graphPoint hZF q1) := by
    rw [setMem_graphChildren_iff, graphVert_mkGraph, graphPoint_mkGraph, graphEdge_mkGraph,
      setMem_singletonSet_iff, setMem_singletonSet_iff]; exact ⟨rfl, rfl⟩
  obtain ⟨a, ha, -⟩ := ((isBisimGraphRel_treeIso hZF).2 g0 q1 htree).2 x0 hx0_ch
  exact not_setMem_emptySet hZF _
    (by have := ((setMem_graphChildren_iff hZF).mp ha).2; rwa [graphEdge_mkGraph] at this)

end FirstOrder.Language
