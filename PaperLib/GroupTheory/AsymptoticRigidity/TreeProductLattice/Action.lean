module

public import PaperLib.GroupTheory.AsymptoticRigidity.AmalgamHomology
public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.CayleyBridge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tree-Product Lattice Actions and the Burger--Mozes Property

Under standard Lean axioms, geometric foundations for Burger--Mozes simple tree-product lattices:

1. **Edge-inversion-free actions and free-group Cayley trees**: `SimpleGraph.IsInversionFreeAction`,
   regularity bridges (`SimpleGraph.isRegularOfDegree_iff_ncard_neighborSet`,
   `SimpleGraph.exists_locallyFinite_isRegularOfDegree_iff`), and the canonical Cayley trees of
   free groups (`SimpleGraph.isTree_mulCayley_freeGroup`,
   `SimpleGraph.isInversionFreeAction_mulCayley_freeGroup`,
   `SimpleGraph.finite_and_ncard_neighborSet_mulCayley_freeGroup`).
2. **Canonical free cocompact tree-product lattice actions and the Burger--Mozes property**:
   `Group.treeProductMulAction`, orbit-transversal equivalence
   (`Group.exists_finite_orbit_transversal_iff_finite_orbitQuotient`),
   `Group.IsFreeCocompactTreeProductAction` with symmetry and isomorphism transport, canonical
   `[Nontrivial]` witnesses on `FreeGroup (Fin 2) × FreeGroup (Fin 2)` and `Multiplicative ℤ`,
   and the universe-polymorphic `Group.BurgerMozesSimpleTreeLattice` property with `ULift`
   universe lifting.

## Main declarations

- `SimpleGraph.IsInversionFreeAction`, `SimpleGraph.isRegularOfDegree_iff_ncard_neighborSet`,
  `SimpleGraph.exists_locallyFinite_isRegularOfDegree_iff`,
  `SimpleGraph.isTree_mulCayley_freeGroup`,
  `SimpleGraph.isInversionFreeAction_mulCayley_freeGroup`,
  `SimpleGraph.not_isInversionFreeAction_swap_completeGraph_fin_two`,
  `SimpleGraph.finite_and_ncard_neighborSet_mulCayley_freeGroup`: edge-inversion-free actions,
  regularity bridges, and canonical Cayley trees of free groups.
- `Group.treeProductMulAction`, `Group.exists_finite_orbit_transversal_iff_finite_orbitQuotient`,
  `Group.IsFreeCocompactTreeProductAction`, `Group.IsFreeCocompactTreeProductAction.symm`,
  `Group.IsFreeCocompactTreeProductAction.congr`,
  `Group.IsFreeCocompactTreeProductAction.congr_iff`,
  `Group.isFreeCocompactTreeProductAction_freeGroupProd`,
  `Group.not_isFreeCocompactTreeProductAction_trivial_int`,
  `Group.BurgerMozesSimpleTreeLattice`, `Group.burgerMozesSimpleTreeLattice_lift`: canonical
  tree-product lattice actions, `[Nontrivial]` witnesses, and the Burger--Mozes property.
-/

@[expose] public section

/-! ### 1. Canonical Tree-Product Lattice Actions, Bridges, and Witnesses -/

section TreeProductLatticeActions

namespace SimpleGraph

/-- An action $\alpha : \Gamma \to^* \mathrm{Aut}(T)$ on a simple graph $T$ is **inversion-free**
if no group element exchanges the endpoints of any edge of $T$. -/
def IsInversionFreeAction {Γ V : Type*} [Group Γ] (T : SimpleGraph V) (α : Γ →* (T ≃g T)) : Prop :=
  ∀ (γ : Γ) (u v : V), T.Adj u v → ¬ (α γ u = v ∧ α γ v = u)

/-- Definitional unfolding of `SimpleGraph.IsInversionFreeAction`. -/
lemma isInversionFreeAction_def {Γ V : Type*} [Group Γ] (T : SimpleGraph V) (α : Γ →* (T ≃g T)) :
    T.IsInversionFreeAction α =
      (∀ (γ : Γ) (u v : V), T.Adj u v → ¬ (α γ u = v ∧ α γ v = u)) := rfl

/-- Unfolding characterization of `SimpleGraph.IsInversionFreeAction`. -/
@[simp, grind =] lemma isInversionFreeAction_iff {Γ V : Type*} [Group Γ] (T : SimpleGraph V)
    (α : Γ →* (T ≃g T)) :
    T.IsInversionFreeAction α ↔
      ∀ (γ : Γ) (u v : V), T.Adj u v → ¬ (α γ u = v ∧ α γ v = u) := Iff.rfl

/-- Transport of `SimpleGraph.IsInversionFreeAction` along compatible group and graph
isomorphisms. -/
theorem IsInversionFreeAction.congr {Γ Γ' V V' : Type*} [Group Γ] [Group Γ']
    {T : SimpleGraph V} {T' : SimpleGraph V'} {α : Γ →* (T ≃g T)} {α' : Γ' →* (T' ≃g T')}
    (h : T.IsInversionFreeAction α) (eΓ : Γ ≃* Γ') (e : T ≃g T')
    (hα : ∀ (γ : Γ) (v : V), α' (eΓ γ) (e v) = e (α γ v)) :
    T'.IsInversionFreeAction α' := by
  intro γ' u' v' huv ⟨h1, h2⟩
  let γ := eΓ.symm γ'
  let u := e.symm u'
  let v := e.symm v'
  have huv₀ : T.Adj u v := (e.symm.map_rel_iff).mpr huv
  have h1₀ : α γ u = v := e.injective <| by
    rw [← hα γ u, eΓ.apply_symm_apply, e.apply_symm_apply, h1, e.apply_symm_apply]
  have h2₀ : α γ v = u := e.injective <| by
    rw [← hα γ v, eΓ.apply_symm_apply, e.apply_symm_apply, h2, e.apply_symm_apply]
  exact h γ u v huv₀ ⟨h1₀, h2₀⟩

/-- Equivalence of `SimpleGraph.IsInversionFreeAction` across compatible group and graph
isomorphisms. -/
theorem IsInversionFreeAction.congr_iff {Γ Γ' V V' : Type*} [Group Γ] [Group Γ']
    {T : SimpleGraph V} {T' : SimpleGraph V'} {α : Γ →* (T ≃g T)} {α' : Γ' →* (T' ≃g T')}
    (eΓ : Γ ≃* Γ') (e : T ≃g T')
    (hα : ∀ (γ : Γ) (v : V), α' (eΓ γ) (e v) = e (α γ v)) :
    T.IsInversionFreeAction α ↔ T'.IsInversionFreeAction α' := by
  refine ⟨fun h ↦ h.congr eΓ e hα, fun h' ↦ h'.congr eΓ.symm e.symm fun γ' v' ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, ← hα (eΓ.symm γ') (e.symm v'), eΓ.apply_symm_apply, e.apply_symm_apply]

/-- For a locally finite simple graph $T$, `SimpleGraph.IsRegularOfDegree` $d$ is equivalent to
every vertex having neighbor set of `Set.ncard` equal to $d$. -/
theorem isRegularOfDegree_iff_ncard_neighborSet {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (d : ℕ) : T.IsRegularOfDegree d ↔ ∀ v : V, (T.neighborSet v).ncard = d := by
  refine forall_congr' fun v ↦ ?_
  rw [← card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Existence of a `SimpleGraph.LocallyFinite` instance making $T$ `d`-regular is equivalent to
every vertex having a finite neighbor set of cardinality `d`. -/
theorem exists_locallyFinite_isRegularOfDegree_iff {V : Type*} (T : SimpleGraph V) (d : ℕ) :
    (∃ _ : T.LocallyFinite, T.IsRegularOfDegree d) ↔
      ∀ v : V, (T.neighborSet v).Finite ∧ (T.neighborSet v).ncard = d := by
  refine ⟨fun ⟨_, hreg⟩ v ↦
      ⟨Set.toFinite _, (isRegularOfDegree_iff_ncard_neighborSet T d).mp hreg v⟩,
    fun h ↦ ?_⟩
  let _ : T.LocallyFinite := fun v ↦ (h v).1.fintype
  exact ⟨inferInstance, (isRegularOfDegree_iff_ncard_neighborSet T d).mpr fun v ↦ (h v).2⟩

private def freeGroupSignedGen {α : Type*} (p : α × Bool) : FreeGroup α :=
  if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹

private lemma mulCayley_freeGroup_adj_iff {α : Type*} (u v : FreeGroup α) :
    (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).Adj u v ↔
      ∃ p : α × Bool, v = u * freeGroupSignedGen p := by
  rw [mulCayley_adj]
  constructor
  · rintro ⟨-, ⟨a, ha⟩ | ⟨a, ha⟩⟩
    · exact ⟨(a, true), by simp only [freeGroupSignedGen, ↓reduceIte, ha, mul_inv_cancel_left]⟩
    · exact ⟨(a, false), by
        simp only [freeGroupSignedGen, Bool.false_eq_true, ↓reduceIte, ha, mul_inv_rev, inv_inv,
          mul_inv_cancel_left]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    cases b with
    | true =>
      refine ⟨fun h ↦ FreeGroup.of_ne_one a
        (mul_left_cancel ((mul_one u).trans h).symm), Or.inl ⟨a, by simp [freeGroupSignedGen]⟩⟩
    | false =>
      refine ⟨fun h ↦ FreeGroup.of_ne_one a
        (inv_eq_one.mp (mul_left_cancel ((mul_one u).trans h).symm)),
        Or.inr ⟨a, by simp [freeGroupSignedGen]⟩⟩

private lemma adj_word_step_mulCayley_freeGroup {α : Type*} [DecidableEq α] {u v : FreeGroup α}
    (h : (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).Adj u v) :
    (∃ l, v⁻¹.toWord = l :: u⁻¹.toWord) ∨ (∃ l, u⁻¹.toWord = l :: v⁻¹.toWord) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (mulCayley_freeGroup_adj_iff u v).mp h
  have hinv : (u * freeGroupSignedGen (a, b))⁻¹ = freeGroupSignedGen (a, !b) * u⁻¹ := by
    cases b <;> simp [freeGroupSignedGen, mul_inv_rev]
  have hp : (freeGroupSignedGen (a, !b)).toWord = [(a, !b)] := by cases b <;> rfl
  rw [hinv, FreeGroup.toWord_mul, hp, List.singleton_append, FreeGroup.reduce.cons,
    FreeGroup.reduce_toWord]
  cases u⁻¹.toWord with
  | nil => exact Or.inl ⟨(a, !b), rfl⟩
  | cons hd _ => dsimp only; split_ifs; exacts [Or.inr ⟨hd, rfl⟩, Or.inl ⟨(a, !b), rfl⟩]

private lemma trail_word_grow_mulCayley_freeGroup {α : Type*} [DecidableEq α] :
    ∀ {u v w : FreeGroup α}
      (p : (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).Walk v w),
      p.IsTrail → (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).Adj u v →
      s(u, v) ∉ p.edges → u⁻¹.toWord.length < v⁻¹.toWord.length →
      v⁻¹.toWord.length + p.length = w⁻¹.toWord.length
  | _, _, _, .nil, _, _, _, _ => by simp
  | u, v, _, @Walk.cons _ _ _ v' _ hvw q, htrail, huv, hnot, hlt => by
    have hv_not : s(v, v') ∉ q.edges := (List.nodup_cons.mp htrail.edges_nodup).1
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hvw_eq : v'⁻¹.toWord.length = v⁻¹.toWord.length + 1 := by
      rcases adj_word_step_mulCayley_freeGroup hvw with ⟨l, hl⟩ | ⟨l, hl⟩
      · rw [hl]; simp
      · exfalso
        rcases adj_word_step_mulCayley_freeGroup huv with ⟨l', hl'⟩ | ⟨l', hl'⟩
        · have hu_eq : u = v' := inv_injective <|
            FreeGroup.toWord_injective (List.cons.inj (hl'.symm.trans hl)).2
          exact hnot.1 (by rw [hu_eq, Sym2.eq_swap])
        · rw [hl'] at hlt; simp at hlt
    have ih := trail_word_grow_mulCayley_freeGroup q htrail.of_cons hvw hv_not (by omega)
    simp only [Walk.length_cons]; omega

/-- The Cayley graph `SimpleGraph.mulCayley (Set.range FreeGroup.of)` of any free group
`FreeGroup α` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_mulCayley_freeGroup (α : Type*) :
    (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).IsTree := by
  classical
  let s : Set (FreeGroup α) := Set.range (FreeGroup.of : α → FreeGroup α)
  refine ⟨Connected.mk fun x y ↦ ?_, fun v c hc ↦ ?_⟩
  · suffices ∀ w : FreeGroup α, (mulCayley s).Reachable 1 w from (this x).symm.trans (this y)
    intro w
    induction w using FreeGroup.induction_on with
    | one => exact Reachable.refl 1
    | of a =>
      exact Adj.reachable ((mulCayley_freeGroup_adj_iff 1 (FreeGroup.of a)).mpr
        ⟨(a, true), by simp [freeGroupSignedGen]⟩)
    | inv_of a _ =>
      exact Adj.reachable ((mulCayley_freeGroup_adj_iff 1 (FreeGroup.of a)⁻¹).mpr
        ⟨(a, false), by simp [freeGroupSignedGen]⟩)
    | mul u v ihu ihv =>
      obtain ⟨p⟩ := ihv
      have hp : (mulCayley s).Reachable (mulCayleyLeftIso s u 1)
          (mulCayleyLeftIso s u v) := (p.map (mulCayleyLeftIso s u).toHom).reachable
      simp only [mulCayleyLeftIso_apply, mul_one] at hp
      exact ihu.trans hp
  · have hv1 : (mulCayleyLeftIso s v⁻¹).toHom v = 1 := inv_mul_cancel v
    let c₀ : (mulCayley s).Walk 1 1 := (c.map (mulCayleyLeftIso s v⁻¹).toHom).copy hv1 hv1
    have hc₀ : c₀.IsCycle :=
      (Walk.isCycle_copy (c.map (mulCayleyLeftIso s v⁻¹).toHom) hv1).mpr
        (hc.map (mulCayleyLeftIso s v⁻¹).injective)
    rcases h_eq : c₀ with _ | @⟨_, u, _, h1u, q⟩
    · exact hc₀.ne_nil h_eq
    · rw [h_eq] at hc₀
      have h1u_lt : (1 : FreeGroup α)⁻¹.toWord.length < u⁻¹.toWord.length := by
        rcases adj_word_step_mulCayley_freeGroup h1u with ⟨l, hl⟩ | ⟨l, hl⟩
        · rw [hl]; simp
        · simp at hl
      have hlen := trail_word_grow_mulCayley_freeGroup q hc₀.isTrail.of_cons h1u
        (List.nodup_cons.mp hc₀.isTrail.edges_nodup).1 h1u_lt
      simp only [inv_one, FreeGroup.toWord_one, List.length_nil] at h1u_lt hlen; omega

/-- Left multiplication of `FreeGroup α` on its Cayley tree `mulCayley (Set.range FreeGroup.of)`
is edge-inversion-free (`SimpleGraph.IsInversionFreeAction`). -/
theorem isInversionFreeAction_mulCayley_freeGroup (α : Type*) :
    (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).IsInversionFreeAction
      (mulCayleyLeftIsoHom _) := by
  classical
  intro g u v huv ⟨h1, h2⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (mulCayley_freeGroup_adj_iff u v).mp huv
  let φ : FreeGroup α →* Multiplicative ℤ :=
    FreeGroup.lift fun i ↦ if i = a then Multiplicative.ofAdd (1 : ℤ) else 1
  have he1 := congrArg (Multiplicative.toAdd ∘ φ) h1
  have he2 := congrArg (Multiplicative.toAdd ∘ φ) h2
  change Multiplicative.toAdd (φ (g * u)) =
    Multiplicative.toAdd (φ (u * freeGroupSignedGen (a, b))) at he1
  change Multiplicative.toAdd (φ (g * (u * freeGroupSignedGen (a, b)))) =
    Multiplicative.toAdd (φ u) at he2
  have hs : Multiplicative.toAdd (φ (freeGroupSignedGen (a, b))) = if b then 1 else -1 := by
    cases b <;> simp [freeGroupSignedGen, φ]
  simp only [map_mul, toAdd_mul, hs] at he1 he2
  cases b <;> simp at he1 he2 <;> omega

/-- Non-tautology witness for `SimpleGraph.IsInversionFreeAction`: the vertex-swapping involution
of `Multiplicative (ZMod 2)` on `completeGraph (Fin 2)` inverts the edge `{0, 1}`. -/
theorem not_isInversionFreeAction_swap_completeGraph_fin_two :
    ∃ α : Multiplicative (ZMod 2) →* (completeGraph (Fin 2) ≃g completeGraph (Fin 2)),
      ¬ (completeGraph (Fin 2)).IsInversionFreeAction α := by
  let sw : completeGraph (Fin 2) ≃g completeGraph (Fin 2) :=
    { Equiv.swap (0 : Fin 2) 1 with
      map_rel_iff' := (Equiv.swap (0 : Fin 2) 1).injective.ne_iff }
  let α : Multiplicative (ZMod 2) →* (completeGraph (Fin 2) ≃g completeGraph (Fin 2)) :=
    { toFun g := if g.toAdd = 0 then 1 else sw
      map_one' := by simp
      map_mul' g h := by
        rcases Multiplicative.ofAdd.surjective g with ⟨a, rfl⟩
        rcases Multiplicative.ofAdd.surjective h with ⟨b, rfl⟩
        fin_cases a <;> fin_cases b <;> ext x <;> fin_cases x <;> decide }
  refine ⟨α, fun h ↦ h (Multiplicative.ofAdd (1 : ZMod 2)) 0 1 (by decide) ⟨?_, ?_⟩⟩
  · change (if (1 : ZMod 2) = 0 then (1 : completeGraph (Fin 2) ≃g _) else sw) 0 = 1
    simp [sw]
  · change (if (1 : ZMod 2) = 0 then (1 : completeGraph (Fin 2) ≃g _) else sw) 1 = 0
    simp [sw]

/-- Every vertex of the Cayley tree of `FreeGroup α` for a finite generating type `α` has a finite
neighbor set of cardinality `2 * Fintype.card α`. -/
theorem finite_and_ncard_neighborSet_mulCayley_freeGroup {α : Type*} [Fintype α]
    (v : FreeGroup α) :
    ((mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).neighborSet v).Finite ∧
      ((mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).neighborSet v).ncard =
        2 * Fintype.card α := by
  classical
  let f : α × Bool → FreeGroup α := fun p ↦ v * freeGroupSignedGen p
  have hset : (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).neighborSet v =
      Set.range f := by
    ext y; simp [mem_neighborSet, mulCayley_freeGroup_adj_iff, f, eq_comm]
  have hinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have hw1 : (freeGroupSignedGen (a₁, b₁)).toWord = [(a₁, b₁)] := by cases b₁ <;> rfl
    have hw2 : (freeGroupSignedGen (a₂, b₂)).toWord = [(a₂, b₂)] := by cases b₂ <;> rfl
    exact List.singleton_injective
      (hw1.symm.trans ((congrArg FreeGroup.toWord (mul_left_cancel h)).trans hw2))
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, mul_comm]
  exact ⟨Set.finite_range f, rfl⟩

end SimpleGraph

namespace Group

/-- Diagonal `MulAction` of $\Gamma$ on $V_1 \times V_2$ induced by two graph-automorphism
homomorphisms $\alpha_1 : \Gamma \to^* \mathrm{Aut}(T_1)$ and
$\alpha_2 : \Gamma \to^* \mathrm{Aut}(T_2)$. -/
@[instance_reducible]
def treeProductMulAction {Γ V₁ V₂ : Type*} [Group Γ] {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)) : MulAction Γ (V₁ × V₂) where
  smul γ p := (α₁ γ p.1, α₂ γ p.2)
  one_smul p := Prod.ext (by change α₁ 1 p.1 = p.1; rw [map_one]; rfl)
    (by change α₂ 1 p.2 = p.2; rw [map_one]; rfl)
  mul_smul γ₁ γ₂ p := Prod.ext
    (by change α₁ (γ₁ * γ₂) p.1 = α₁ γ₁ (α₁ γ₂ p.1); rw [map_mul]; rfl)
    (by change α₂ (γ₁ * γ₂) p.2 = α₂ γ₁ (α₂ γ₂ p.2); rw [map_mul]; rfl)

/-- Scalar action formula for `Group.treeProductMulAction`. -/
@[simp] lemma treeProductMulAction_smul {Γ V₁ V₂ : Type*} [Group Γ]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)) (γ : Γ) (p : V₁ × V₂) :
    (treeProductMulAction α₁ α₂).smul γ p = (α₁ γ p.1, α₂ γ p.2) := rfl

/-- A group action of $\Gamma$ on $X$ admits a finite orbit transversal if and only if the orbit
quotient `MulAction.orbitRel.Quotient Γ X` is finite. -/
theorem exists_finite_orbit_transversal_iff_finite_orbitQuotient {Γ X : Type*} [Group Γ]
    [MulAction Γ X] :
    (∃ S : Set X, S.Finite ∧ ∀ p : X, ∃ q ∈ S, ∃ γ : Γ, γ • q = p) ↔
      Finite (MulAction.orbitRel.Quotient Γ X) := by
  constructor
  · rintro ⟨S, hSfin, hSorb⟩
    have : Finite S := hSfin.to_subtype
    refine Finite.of_surjective (fun q : S ↦ (⟦q.1⟧ : MulAction.orbitRel.Quotient Γ X)) fun x ↦ ?_
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, hqS, γ, hγ⟩ := hSorb p
    exact ⟨⟨q, hqS⟩, by rw [← hγ, MulAction.orbitRel.Quotient.quotient_smul_eq]⟩
  · intro hfin
    refine ⟨Set.range (Quotient.out : MulAction.orbitRel.Quotient Γ X → X), Set.finite_range _,
      fun p ↦ ?_⟩
    let q : X := (⟦p⟧ : MulAction.orbitRel.Quotient Γ X).out
    have hrel : (MulAction.orbitRel Γ X) q p := Quotient.exact (Quotient.out_eq' ⟦p⟧)
    obtain ⟨γ, hγ⟩ := hrel
    exact ⟨q, ⟨⟦p⟧, rfl⟩, γ⁻¹, by rw [← hγ, inv_smul_smul]⟩

/-- A pair of homomorphisms $\alpha_1 : \Gamma \to^* \mathrm{Aut}(T_1)$,
$\alpha_2 : \Gamma \to^* \mathrm{Aut}(T_2)$ is a **free cocompact $(d_1, d_2)$-regular
tree-product lattice action** if $T_1, T_2$ are trees, $d_1, d_2 \ge 3$, every vertex of $T_i$ has
finite neighbor set of cardinality $d_i$, both $\alpha_1$ and $\alpha_2$ are edge-inversion-free,
the diagonal action on $V_1 \times V_2$ has trivial vertex stabilizers, and $V_1 \times V_2$ admits
a finite orbit transversal. -/
def IsFreeCocompactTreeProductAction {Γ V₁ V₂ : Type*} [Group Γ]
    (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
    (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)) : Prop :=
  T₁.IsTree ∧ T₂.IsTree ∧ 3 ≤ d₁ ∧ 3 ≤ d₂ ∧
    (∀ v₁ : V₁, (T₁.neighborSet v₁).Finite ∧ (T₁.neighborSet v₁).ncard = d₁) ∧
    (∀ v₂ : V₂, (T₂.neighborSet v₂).Finite ∧ (T₂.neighborSet v₂).ncard = d₂) ∧
    T₁.IsInversionFreeAction α₁ ∧ T₂.IsInversionFreeAction α₂ ∧
    (∀ (γ : Γ) (v₁ : V₁) (v₂ : V₂), α₁ γ v₁ = v₁ → α₂ γ v₂ = v₂ → γ = 1) ∧
    ∃ S : Set (V₁ × V₂), S.Finite ∧ ∀ p, ∃ q ∈ S, ∃ γ : Γ, (α₁ γ q.1, α₂ γ q.2) = p

/-- Definitional unfolding of `Group.IsFreeCocompactTreeProductAction`. -/
lemma isFreeCocompactTreeProductAction_def {Γ V₁ V₂ : Type*} [Group Γ]
    (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
    (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)) :
    IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ =
      (T₁.IsTree ∧ T₂.IsTree ∧ 3 ≤ d₁ ∧ 3 ≤ d₂ ∧
        (∀ v₁ : V₁, (T₁.neighborSet v₁).Finite ∧ (T₁.neighborSet v₁).ncard = d₁) ∧
        (∀ v₂ : V₂, (T₂.neighborSet v₂).Finite ∧ (T₂.neighborSet v₂).ncard = d₂) ∧
        T₁.IsInversionFreeAction α₁ ∧ T₂.IsInversionFreeAction α₂ ∧
        (∀ (γ : Γ) (v₁ : V₁) (v₂ : V₂), α₁ γ v₁ = v₁ → α₂ γ v₂ = v₂ → γ = 1) ∧
        ∃ S : Set (V₁ × V₂), S.Finite ∧ ∀ p, ∃ q ∈ S, ∃ γ : Γ, (α₁ γ q.1, α₂ γ q.2) = p) := rfl

/-- Unfolding characterization of `Group.IsFreeCocompactTreeProductAction`. -/
@[simp, grind =] lemma isFreeCocompactTreeProductAction_iff {Γ V₁ V₂ : Type*} [Group Γ]
    (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
    (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)) :
    IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ ↔
      T₁.IsTree ∧ T₂.IsTree ∧ 3 ≤ d₁ ∧ 3 ≤ d₂ ∧
        (∀ v₁ : V₁, (T₁.neighborSet v₁).Finite ∧ (T₁.neighborSet v₁).ncard = d₁) ∧
        (∀ v₂ : V₂, (T₂.neighborSet v₂).Finite ∧ (T₂.neighborSet v₂).ncard = d₂) ∧
        T₁.IsInversionFreeAction α₁ ∧ T₂.IsInversionFreeAction α₂ ∧
        (∀ (γ : Γ) (v₁ : V₁) (v₂ : V₂), α₁ γ v₁ = v₁ → α₂ γ v₂ = v₂ → γ = 1) ∧
        ∃ S : Set (V₁ × V₂), S.Finite ∧ ∀ p, ∃ q ∈ S, ∃ γ : Γ, (α₁ γ q.1, α₂ γ q.2) = p :=
  Iff.rfl

section TreeProductActionAPI

variable {Γ V₁ V₂ : Type*} [Group Γ] {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
  {d₁ d₂ : ℕ} {α₁ : Γ →* (T₁ ≃g T₁)} {α₂ : Γ →* (T₂ ≃g T₂)}

/-- The first factor graph `T₁` is a tree. -/
lemma IsFreeCocompactTreeProductAction.isTree_left
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) : T₁.IsTree := h.1

/-- The second factor graph `T₂` is a tree. -/
lemma IsFreeCocompactTreeProductAction.isTree_right
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) : T₂.IsTree := h.2.1

/-- The degree `d₁` of the first factor tree is at least `3`. -/
lemma IsFreeCocompactTreeProductAction.three_le_deg₁
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) : 3 ≤ d₁ := h.2.2.1

/-- The degree `d₂` of the second factor tree is at least `3`. -/
lemma IsFreeCocompactTreeProductAction.three_le_deg₂
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) : 3 ≤ d₂ := h.2.2.2.1

/-- Every vertex of the first factor tree `T₁` has a finite neighbor set. -/
lemma IsFreeCocompactTreeProductAction.finite_neighborSet₁
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) (v₁ : V₁) :
    (T₁.neighborSet v₁).Finite := (h.2.2.2.2.1 v₁).1

/-- Every vertex of the first factor tree `T₁` has neighbor set of cardinality `d₁`. -/
lemma IsFreeCocompactTreeProductAction.ncard_neighborSet₁
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) (v₁ : V₁) :
    (T₁.neighborSet v₁).ncard = d₁ := (h.2.2.2.2.1 v₁).2

/-- Every vertex of the second factor tree `T₂` has a finite neighbor set. -/
lemma IsFreeCocompactTreeProductAction.finite_neighborSet₂
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) (v₂ : V₂) :
    (T₂.neighborSet v₂).Finite := (h.2.2.2.2.2.1 v₂).1

/-- Every vertex of the second factor tree `T₂` has neighbor set of cardinality `d₂`. -/
lemma IsFreeCocompactTreeProductAction.ncard_neighborSet₂
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) (v₂ : V₂) :
    (T₂.neighborSet v₂).ncard = d₂ := (h.2.2.2.2.2.1 v₂).2

/-- The action `α₁` on the first factor tree `T₁` is edge-inversion-free. -/
lemma IsFreeCocompactTreeProductAction.isInversionFreeAction_left
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) :
    T₁.IsInversionFreeAction α₁ := h.2.2.2.2.2.2.1

/-- The action `α₂` on the second factor tree `T₂` is edge-inversion-free. -/
lemma IsFreeCocompactTreeProductAction.isInversionFreeAction_right
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) :
    T₂.IsInversionFreeAction α₂ := h.2.2.2.2.2.2.2.1

/-- Any element fixing a vertex pair `(v₁, v₂)` in `V₁ × V₂` is the identity. -/
lemma IsFreeCocompactTreeProductAction.eq_one_of_fix
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) {γ : Γ} {v₁ : V₁} {v₂ : V₂}
    (hv₁ : α₁ γ v₁ = v₁) (hv₂ : α₂ γ v₂ = v₂) : γ = 1 :=
  h.2.2.2.2.2.2.2.2.1 γ v₁ v₂ hv₁ hv₂

/-- Existence of a finite orbit transversal in `V₁ × V₂` for the diagonal action. -/
lemma IsFreeCocompactTreeProductAction.exists_finite_orbit_transversal
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) :
    ∃ S : Set (V₁ × V₂), S.Finite ∧ ∀ p, ∃ q ∈ S, ∃ γ : Γ, (α₁ γ q.1, α₂ γ q.2) = p :=
  h.2.2.2.2.2.2.2.2.2

/-- Bridge to Mathlib's `SimpleGraph.LocallyFinite` and `SimpleGraph.IsRegularOfDegree` on the
first factor tree $T_1$. -/
theorem IsFreeCocompactTreeProductAction.exists_locallyFinite_isRegularOfDegree_left
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) :
    ∃ _ : T₁.LocallyFinite, T₁.IsRegularOfDegree d₁ :=
  (SimpleGraph.exists_locallyFinite_isRegularOfDegree_iff T₁ d₁).mpr
    fun v₁ ↦ ⟨h.finite_neighborSet₁ v₁, h.ncard_neighborSet₁ v₁⟩

/-- Bridge to Mathlib's `SimpleGraph.LocallyFinite` and `SimpleGraph.IsRegularOfDegree` on the
second factor tree $T_2$. -/
theorem IsFreeCocompactTreeProductAction.exists_locallyFinite_isRegularOfDegree_right
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) :
    ∃ _ : T₂.LocallyFinite, T₂.IsRegularOfDegree d₂ :=
  (SimpleGraph.exists_locallyFinite_isRegularOfDegree_iff T₂ d₂).mpr
    fun v₂ ↦ ⟨h.finite_neighborSet₂ v₂, h.ncard_neighborSet₂ v₂⟩

/-- Bridge to finiteness of the diagonal orbit quotient `MulAction.orbitRel.Quotient`. -/
theorem IsFreeCocompactTreeProductAction.finite_orbitQuotient
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) :
    Finite (@MulAction.orbitRel.Quotient Γ (V₁ × V₂) _ (treeProductMulAction α₁ α₂)) := by
  let _ := treeProductMulAction α₁ α₂
  exact exists_finite_orbit_transversal_iff_finite_orbitQuotient.mp
    h.exists_finite_orbit_transversal

/-- Symmetry of `Group.IsFreeCocompactTreeProductAction` under swapping the two tree factors. -/
theorem IsFreeCocompactTreeProductAction.symm
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) :
    IsFreeCocompactTreeProductAction T₂ T₁ d₂ d₁ α₂ α₁ := by
  obtain ⟨S, hSfin, hSorb⟩ := h.exists_finite_orbit_transversal
  refine ⟨h.isTree_right, h.isTree_left, h.three_le_deg₂, h.three_le_deg₁,
    fun v₂ ↦ ⟨h.finite_neighborSet₂ v₂, h.ncard_neighborSet₂ v₂⟩,
    fun v₁ ↦ ⟨h.finite_neighborSet₁ v₁, h.ncard_neighborSet₁ v₁⟩,
    h.isInversionFreeAction_right, h.isInversionFreeAction_left,
    fun γ v₂ v₁ hv₂ hv₁ ↦ h.eq_one_of_fix hv₁ hv₂,
    Prod.swap '' S, hSfin.image Prod.swap, fun ⟨p₂, p₁⟩ ↦ ?_⟩
  obtain ⟨⟨q₁, q₂⟩, hqS, γ, hγ⟩ := hSorb (p₁, p₂)
  exact ⟨(q₂, q₁), ⟨(q₁, q₂), hqS, rfl⟩, γ, Prod.ext (Prod.mk.inj hγ).2 (Prod.mk.inj hγ).1⟩

private lemma neighborSet_iso_image {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    (e : T ≃g T') (v' : V') : T'.neighborSet v' = e '' T.neighborSet (e.symm v') := by
  ext w'
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · intro hadj
    exact ⟨e.symm w', e.symm.map_rel_iff.mpr hadj, e.apply_symm_apply w'⟩
  · rintro ⟨w, hadj, rfl⟩
    have h1 := e.map_rel_iff.mpr hadj
    rwa [e.apply_symm_apply] at h1

/-- Transport of `Group.IsFreeCocompactTreeProductAction` along compatible group and graph
isomorphisms. -/
theorem IsFreeCocompactTreeProductAction.congr {Γ' V₁' V₂' : Type*} [Group Γ']
    {T₁' : SimpleGraph V₁'} {T₂' : SimpleGraph V₂'}
    {α₁' : Γ' →* (T₁' ≃g T₁')} {α₂' : Γ' →* (T₂' ≃g T₂')}
    (h : IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂)
    (eΓ : Γ ≃* Γ') (e₁ : T₁ ≃g T₁') (e₂ : T₂ ≃g T₂')
    (hα₁ : ∀ (γ : Γ) (v₁ : V₁), α₁' (eΓ γ) (e₁ v₁) = e₁ (α₁ γ v₁))
    (hα₂ : ∀ (γ : Γ) (v₂ : V₂), α₂' (eΓ γ) (e₂ v₂) = e₂ (α₂ γ v₂)) :
    IsFreeCocompactTreeProductAction T₁' T₂' d₁ d₂ α₁' α₂' := by
  obtain ⟨S, hSfin, hSorb⟩ := h.exists_finite_orbit_transversal
  refine ⟨e₁.isTree_iff.mp h.isTree_left, e₂.isTree_iff.mp h.isTree_right,
    h.three_le_deg₁, h.three_le_deg₂, fun v₁' ↦ ?_, fun v₂' ↦ ?_,
    h.isInversionFreeAction_left.congr eΓ e₁ hα₁,
    h.isInversionFreeAction_right.congr eΓ e₂ hα₂, fun γ' v₁' v₂' hv₁' hv₂' ↦ ?_,
    Prod.map e₁ e₂ '' S, hSfin.image (Prod.map e₁ e₂), fun ⟨p₁', p₂'⟩ ↦ ?_⟩
  · rw [neighborSet_iso_image e₁ v₁', Set.ncard_image_of_injective _ e₁.injective]
    exact ⟨(h.finite_neighborSet₁ _).image e₁, h.ncard_neighborSet₁ _⟩
  · rw [neighborSet_iso_image e₂ v₂', Set.ncard_image_of_injective _ e₂.injective]
    exact ⟨(h.finite_neighborSet₂ _).image e₂, h.ncard_neighborSet₂ _⟩
  · have h1 : α₁ (eΓ.symm γ') (e₁.symm v₁') = e₁.symm v₁' := e₁.injective <| by
      rw [← hα₁, eΓ.apply_symm_apply, e₁.apply_symm_apply, hv₁']
    have h2 : α₂ (eΓ.symm γ') (e₂.symm v₂') = e₂.symm v₂' := e₂.injective <| by
      rw [← hα₂, eΓ.apply_symm_apply, e₂.apply_symm_apply, hv₂']
    have hγ := h.eq_one_of_fix h1 h2
    simpa [hγ] using (eΓ.apply_symm_apply γ').symm
  · obtain ⟨⟨q₁, q₂⟩, hqS, γ, hγ⟩ := hSorb (e₁.symm p₁', e₂.symm p₂')
    refine ⟨(e₁ q₁, e₂ q₂), ⟨(q₁, q₂), hqS, rfl⟩, eΓ γ, Prod.ext ?_ ?_⟩
    · rw [hα₁, (Prod.mk.inj hγ).1, e₁.apply_symm_apply]
    · rw [hα₂, (Prod.mk.inj hγ).2, e₂.apply_symm_apply]

/-- Equivalence of `Group.IsFreeCocompactTreeProductAction` across compatible group and graph
isomorphisms. -/
theorem IsFreeCocompactTreeProductAction.congr_iff {Γ' V₁' V₂' : Type*} [Group Γ']
    {T₁' : SimpleGraph V₁'} {T₂' : SimpleGraph V₂'}
    {α₁' : Γ' →* (T₁' ≃g T₁')} {α₂' : Γ' →* (T₂' ≃g T₂')}
    (eΓ : Γ ≃* Γ') (e₁ : T₁ ≃g T₁') (e₂ : T₂ ≃g T₂')
    (hα₁ : ∀ (γ : Γ) (v₁ : V₁), α₁' (eΓ γ) (e₁ v₁) = e₁ (α₁ γ v₁))
    (hα₂ : ∀ (γ : Γ) (v₂ : V₂), α₂' (eΓ γ) (e₂ v₂) = e₂ (α₂ γ v₂)) :
    IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ ↔
      IsFreeCocompactTreeProductAction T₁' T₂' d₁ d₂ α₁' α₂' := by
  refine ⟨fun h ↦ h.congr eΓ e₁ e₂ hα₁ hα₂,
    fun h' ↦ h'.congr eΓ.symm e₁.symm e₂.symm (fun γ' v₁' ↦ ?_) (fun γ' v₂' ↦ ?_)⟩
  · apply e₁.injective
    rw [e₁.apply_symm_apply, ← hα₁, eΓ.apply_symm_apply, e₁.apply_symm_apply]
  · apply e₂.injective
    rw [e₂.apply_symm_apply, ← hα₂, eΓ.apply_symm_apply, e₂.apply_symm_apply]

end TreeProductActionAPI

/-- Positive `[Nontrivial]` base-case witness: the left-multiplication action of
`FreeGroup (Fin 2) × FreeGroup (Fin 2)` on the product $T_4 \times T_4$ of two $4$-regular Cayley
trees is a free cocompact $(4, 4)$-regular tree-product lattice action. -/
theorem isFreeCocompactTreeProductAction_freeGroupProd :
    IsFreeCocompactTreeProductAction
      (SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))))
      (SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))))
      4 4
      ((SimpleGraph.mulCayleyLeftIsoHom _).comp (MonoidHom.fst (FreeGroup (Fin 2)) _))
      ((SimpleGraph.mulCayleyLeftIsoHom _).comp (MonoidHom.snd (FreeGroup (Fin 2)) _)) := by
  have hdeg : ∀ v : FreeGroup (Fin 2),
      ((SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))).neighborSet
          v).Finite ∧
        ((SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))).neighborSet
          v).ncard = 4 := fun v ↦ by
    simpa using SimpleGraph.finite_and_ncard_neighborSet_mulCayley_freeGroup v
  refine ⟨SimpleGraph.isTree_mulCayley_freeGroup (Fin 2),
    SimpleGraph.isTree_mulCayley_freeGroup (Fin 2), by decide, by decide, hdeg, hdeg,
    fun ⟨g₁, _⟩ u v huv ↦ SimpleGraph.isInversionFreeAction_mulCayley_freeGroup (Fin 2) g₁ u v huv,
    fun ⟨_, g₂⟩ u v huv ↦ SimpleGraph.isInversionFreeAction_mulCayley_freeGroup (Fin 2) g₂ u v huv,
    ?_, ?_⟩
  · rintro ⟨g₁, g₂⟩ v₁ v₂ hv₁ hv₂
    change g₁ * v₁ = v₁ at hv₁; change g₂ * v₂ = v₂ at hv₂
    exact Prod.ext (mul_right_cancel (hv₁.trans (one_mul v₁).symm))
      (mul_right_cancel (hv₂.trans (one_mul v₂).symm))
  · refine ⟨{(1, 1)}, Set.finite_singleton _, fun ⟨p₁, p₂⟩ ↦ ⟨(1, 1), rfl, (p₁, p₂), ?_⟩⟩
    exact Prod.ext (mul_one p₁) (mul_one p₂)

/-- Negative `[Nontrivial]` sharpness witness: the trivial action of `Multiplicative ℤ` on
$T_4 \times T_4$ fails `Group.IsFreeCocompactTreeProductAction` (violating vertex-freeness). -/
theorem not_isFreeCocompactTreeProductAction_trivial_int :
    ¬ IsFreeCocompactTreeProductAction
      (SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))))
      (SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))))
      4 4
      (1 : Multiplicative ℤ →* _)
      (1 : Multiplicative ℤ →* _) := fun h ↦
  absurd (h.eq_one_of_fix (γ := Multiplicative.ofAdd (1 : ℤ)) (v₁ := 1) (v₂ := 1) rfl rfl)
    (by decide)

/-! ### 2. The Burger--Mozes Simple Tree-Product Lattice Property and Universe Lift -/

/-- **Burger--Mozes Simple Tree-Product Lattice Property** (at universe `u`): for every rank
threshold $f_0 \ge 3$, there exist a finitely generated free group $F$ of rank $\mathrm{rank}(F)
\ge f_0$, finite-index subgroups $G_1, G_2 \le F$ with $[F : G_1] \ge 4$ and an isomorphism
$\phi : G_1 \simeq^* G_2$, an infinite finitely generated torsion-free simple group $\Gamma$
isomorphic to $F *_{G_1 \cong_\phi G_2} F$ (`Subgroup.AmalgamatedProduct`), and a free cocompact
$(d_1, d_2)$-regular tree-product lattice action of $\Gamma$
(`Group.IsFreeCocompactTreeProductAction`). -/
def BurgerMozesSimpleTreeLattice.{u} : Prop :=
  ∀ f₀ : ℕ, 3 ≤ f₀ →
    ∃ (F Γ V₁ V₂ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
      (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
      (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
      (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
      (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)),
      f₀ ≤ Group.rank F ∧ 4 ≤ G₁.index ∧
        Nonempty (Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ) ∧
        IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂

/-- Definitional unfolding of `Group.BurgerMozesSimpleTreeLattice`. -/
lemma burgerMozesSimpleTreeLattice_def.{u} :
    BurgerMozesSimpleTreeLattice.{u} =
      (∀ f₀ : ℕ, 3 ≤ f₀ →
        ∃ (F Γ V₁ V₂ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
          (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
          (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
          (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
          (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)),
          f₀ ≤ Group.rank F ∧ 4 ≤ G₁.index ∧
            Nonempty (Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ) ∧
            IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂) := rfl

/-- Unfolding characterization of `Group.BurgerMozesSimpleTreeLattice`. -/
@[simp, grind =] lemma burgerMozesSimpleTreeLattice_iff.{u} :
    BurgerMozesSimpleTreeLattice.{u} ↔
      ∀ f₀ : ℕ, 3 ≤ f₀ →
        ∃ (F Γ V₁ V₂ : Type u) (_ : Group F) (_ : IsFreeGroup F) (_ : Group.FG F) (_ : Group Γ)
          (_ : Infinite Γ) (_ : Group.FG Γ) (_ : IsMulTorsionFree Γ) (_ : IsSimpleGroup Γ)
          (G₁ G₂ : Subgroup F) (_ : G₁.FiniteIndex) (_ : G₂.FiniteIndex) (ϕ : G₁ ≃* G₂)
          (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (d₁ d₂ : ℕ)
          (α₁ : Γ →* (T₁ ≃g T₁)) (α₂ : Γ →* (T₂ ≃g T₂)),
          f₀ ≤ Group.rank F ∧ 4 ≤ G₁.index ∧
            Nonempty (Subgroup.AmalgamatedProduct F F G₁ G₂ ϕ ≃* Γ) ∧
            IsFreeCocompactTreeProductAction T₁ T₂ d₁ d₂ α₁ α₂ := Iff.rfl

private def mulEquivComapSubgroup {A B : Type*} [Group A] [Group B] (e : A ≃* B) (H : Subgroup B) :
    H.comap e.toMonoidHom ≃* H where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by change e (e.symm y.1) ∈ H; rw [e.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)

private lemma isSimpleGroup_of_mulEquiv {A B : Type*} [Group A] [Group B] [IsSimpleGroup A]
    (e : A ≃* B) : IsSimpleGroup B := by
  have : Nontrivial B := e.injective.nontrivial
  refine ⟨fun N hN ↦ ?_⟩
  have : (N.comap e.toMonoidHom).Normal := hN.comap e.toMonoidHom
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.comap e.toMonoidHom) with hbot | htop
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro b hb
    have hmem : e.symm b ∈ N.comap e.toMonoidHom := by
      change e (e.symm b) ∈ N; rw [e.apply_symm_apply]; exact hb
    rw [hbot, Subgroup.mem_bot] at hmem
    have := congrArg e hmem
    simpa using this
  · right
    rw [Subgroup.eq_top_iff']
    intro b
    have hmem : e.symm b ∈ N.comap e.toMonoidHom := htop.symm ▸ Subgroup.mem_top _
    change e (e.symm b) ∈ N at hmem
    rwa [e.apply_symm_apply] at hmem

private lemma isMulTorsionFree_of_mulEquiv {A B : Type*} [Group A] [Group B] [IsMulTorsionFree A]
    (e : A ≃* B) : IsMulTorsionFree B where
  eq_of_pow_eq_pow_of_commute _ hn _ _ hab hpow := by
    apply e.symm.injective
    exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (hab.map e.symm)
      (by rw [← map_pow, ← map_pow, hpow])

private def graphIsoConjHom {Γ Γ' V V' : Type*} [Group Γ] [Group Γ']
    {T : SimpleGraph V} {T' : SimpleGraph V'} (α : Γ →* (T ≃g T))
    (eΓ : Γ' ≃* Γ) (e : T ≃g T') : Γ' →* (T' ≃g T') where
  toFun γ' := (e.symm.trans (α (eΓ γ'))).trans e
  map_one' := by ext v'; simp
  map_mul' γ₁' γ₂' := by ext v'; simp

/-- Universe lift of `Group.BurgerMozesSimpleTreeLattice` from `Type 0` to any universe `u` via
`ULift`. -/
theorem burgerMozesSimpleTreeLattice_lift.{u} (h : BurgerMozesSimpleTreeLattice.{0}) :
    BurgerMozesSimpleTreeLattice.{u} := by
  intro f₀ hf₀
  obtain ⟨F, Γ, V₁, V₂, _, _, _, _, _, _, _, _, G₁, G₂, _, _, ϕ, T₁, T₂, d₁, d₂, α₁, α₂,
    hf, hd, ⟨ψ⟩, hact⟩ := h f₀ hf₀
  let eF : ULift.{u} F ≃* F := MulEquiv.ulift
  let eΓ : ULift.{u} Γ ≃* Γ := MulEquiv.ulift
  have : IsFreeGroup (ULift.{u} F) := IsFreeGroup.ofMulEquiv eF.symm
  have : Group.FG (ULift.{u} F) :=
    Group.fg_of_surjective (f := eF.symm.toMonoidHom) eF.symm.surjective
  have : Infinite (ULift.{u} Γ) := Infinite.of_injective ULift.up ULift.up_injective
  have : Group.FG (ULift.{u} Γ) :=
    Group.fg_of_surjective (f := eΓ.symm.toMonoidHom) eΓ.symm.surjective
  have : IsMulTorsionFree (ULift.{u} Γ) := isMulTorsionFree_of_mulEquiv eΓ.symm
  have : IsSimpleGroup (ULift.{u} Γ) := isSimpleGroup_of_mulEquiv eΓ.symm
  let G₁' : Subgroup (ULift.{u} F) := G₁.comap eF.toMonoidHom
  let G₂' : Subgroup (ULift.{u} F) := G₂.comap eF.toMonoidHom
  have hG₁'_ind : G₁'.index = G₁.index := Subgroup.index_comap_of_surjective G₁ eF.surjective
  have hG₂'_ind : G₂'.index = G₂.index := Subgroup.index_comap_of_surjective G₂ eF.surjective
  have : G₁'.FiniteIndex := ⟨by rw [hG₁'_ind]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have : G₂'.FiniteIndex := ⟨by rw [hG₂'_ind]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  let eG₁ : G₁' ≃* G₁ := mulEquivComapSubgroup eF G₁
  let eG₂ : G₂' ≃* G₂ := mulEquivComapSubgroup eF G₂
  let ϕ' : G₁' ≃* G₂' := eG₁.trans (ϕ.trans eG₂.symm)
  let j₁' : ULift.{u} F →* ULift.{u} Γ :=
    (eΓ.symm.toMonoidHom.comp (ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ))).comp eF.toMonoidHom
  let j₂' : ULift.{u} F →* ULift.{u} Γ :=
    (eΓ.symm.toMonoidHom.comp (ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ))).comp eF.toMonoidHom
  have hpush₀ : IsPushoutSquare.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)
      (ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ))
      (ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ)) :=
    (IsGroupAmalgam.of_mulEquiv ψ rfl rfl).isPushoutSquare
  have hpush' : IsPushoutSquare.{u} G₁'.subtype (G₂'.subtype.comp ϕ'.toMonoidHom) j₁' j₂' :=
    hpush₀.of_mulEquiv (e₀ := eG₁.symm) (e₁ := eF.symm) (e₂ := eF.symm) (e := eΓ.symm)
      (by ext x; rfl) (by ext x; rfl) (by ext x; rfl) (by ext x; rfl)
  have hpush_ap : IsPushoutSquare.{u} G₁'.subtype (G₂'.subtype.comp ϕ'.toMonoidHom)
      (Subgroup.amalgamInl ϕ') (Subgroup.amalgamInr ϕ') :=
    (Subgroup.isGroupAmalgam_amalgamatedProduct ϕ').isPushoutSquare
  let ψ' : Subgroup.AmalgamatedProduct (ULift.{u} F) (ULift.{u} F) G₁' G₂' ϕ' ≃* ULift.{u} Γ :=
    hpush_ap.mulEquiv hpush'
  let T₁' : SimpleGraph (ULift.{u} V₁) := T₁.comap ULift.down
  let T₂' : SimpleGraph (ULift.{u} V₂) := T₂.comap ULift.down
  let e₁ : T₁ ≃g T₁' := { Equiv.ulift.symm with map_rel_iff' := Iff.rfl }
  let e₂ : T₂ ≃g T₂' := { Equiv.ulift.symm with map_rel_iff' := Iff.rfl }
  let α₁' : ULift.{u} Γ →* (T₁' ≃g T₁') := graphIsoConjHom α₁ eΓ e₁
  let α₂' : ULift.{u} Γ →* (T₂' ≃g T₂') := graphIsoConjHom α₂ eΓ e₂
  have hact' : IsFreeCocompactTreeProductAction T₁' T₂' d₁ d₂ α₁' α₂' :=
    hact.congr eΓ.symm e₁ e₂
      (fun γ v₁ ↦ by simp [α₁', graphIsoConjHom])
      (fun γ v₂ ↦ by simp [α₂', graphIsoConjHom])
  have hrank : Group.rank (ULift.{u} F) = Group.rank F := Group.rank_congr eF
  exact ⟨ULift.{u} F, ULift.{u} Γ, ULift.{u} V₁, ULift.{u} V₂, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    G₁', G₂', inferInstance, inferInstance, ϕ', T₁', T₂', d₁, d₂, α₁', α₂',
    hrank ▸ hf, hG₁'_ind ▸ hd, ⟨ψ'⟩, hact'⟩

end Group

end TreeProductLatticeActions
