module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.AsimowRoth
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg

/-!
# General-Dimension Zero-Extension Rigidity

This module establishes the zero-extension (vertex-addition) preservation theorem for
infinitesimal and generic $d$-rigidity in arbitrary Euclidean dimension $d \in \mathbb{N}$
under standard Lean axioms:

1. **General-dimension zero-extension lemma**
   (`EuclideanGeometry.isInfinitesimallyRigid_of_induce_ne`):
   if $(G - v, p|_{V \setminus \{v\}})$ is infinitesimally rigid in an arbitrary real inner
   product space $E$ and $\{p(v) - p(u) : u \in N_G(v)\}$ spans $E$, then $(G, p)$ is
   infinitesimally rigid in $E$.
2. **Option-type zero-extension graph (`SimpleGraph.zeroExtGraph`)**: adding a new vertex
   `none` joined to a neighbor subset `S : Set V`, with infinitesimal rigidity
   (`EuclideanGeometry.isInfinitesimallyRigid_zeroExtGraph`) and generic $d$-rigidity
   preservation (`SimpleGraph.IsRigidGraph.zeroExtGraph`, `SimpleGraph.IsRigidGraph.of_induce_ne`)
   whenever $|N_G(v)| \ge d$.
3. **Finite witnesses (`Option (Fin 3)`)**: positive $0$-extension witnesses in $\mathbb{R}^2$
   (extending a triangle across $\{1, 2\}$) and negative counterexamples when the new neighbor set
   has cardinality $< d$.
-/

public section

open scoped EuclideanGeometry InnerProductSpace

namespace SimpleGraph

section ZeroExtGraph

variable {V : Type*} (G : SimpleGraph V) (S : Set V)

/-- Adjoin a new vertex `none` to `G` connected to every vertex in `S`. -/
def zeroExtGraph : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b ∈ S
    | some a, none => a ∈ S
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only at h ⊢
    · exact h
    · exact h
    · exact (G.adj_comm _ _).mp h⟩
  loopless := ⟨by
    intro x h
    cases x with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

/-- Definitional unfolding of `SimpleGraph.zeroExtGraph`. -/
theorem zeroExtGraph_def :
    (G.zeroExtGraph S).Adj = fun x y ↦ match x, y with
      | some a, some b => G.Adj a b
      | none, some b => b ∈ S
      | some a, none => a ∈ S
      | none, none => False := by rfl

/-- Adjacency characterization of `SimpleGraph.zeroExtGraph` on `some a` and `some b`. -/
@[simp, grind =] theorem zeroExtGraph_adj_some {a b : V} :
    (G.zeroExtGraph S).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

/-- Adjacency characterization of `SimpleGraph.zeroExtGraph` between `none` and `some b`. -/
@[simp, grind =] theorem zeroExtGraph_adj_none_some {b : V} :
    (G.zeroExtGraph S).Adj none (some b) ↔ b ∈ S := Iff.rfl

/-- Adjacency characterization of `SimpleGraph.zeroExtGraph` between `some a` and `none`. -/
@[simp, grind =] theorem zeroExtGraph_adj_some_none {a : V} :
    (G.zeroExtGraph S).Adj (some a) none ↔ a ∈ S := Iff.rfl

/-- The subgraph of `G.zeroExtGraph S` obtained by deleting `none` is isomorphic to `G`. -/
def zeroExtGraphInduceNeNoneIso :
    ((G.zeroExtGraph S).induce {w : Option V | w ≠ none}) ≃g G where
  toFun w := w.1.get (Option.isSome_iff_ne_none.mpr w.2)
  invFun a := ⟨some a, Option.some_ne_none a⟩
  left_inv w := by
    obtain ⟨x, hx⟩ := w
    cases x with
    | none => exact (hx rfl).elim
    | some a => rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    cases a with
    | none => exact (ha rfl).elim
    | some a' =>
      cases b with
      | none => exact (hb rfl).elim
      | some b' => simp

/-- Definitional unfolding of `SimpleGraph.zeroExtGraphInduceNeNoneIso`. -/
theorem zeroExtGraphInduceNeNoneIso_apply (w : {w : Option V | w ≠ none}) :
    G.zeroExtGraphInduceNeNoneIso S w = w.1.get (Option.isSome_iff_ne_none.mpr w.2) := by rfl

/-- Neighbor set of `none` in `G.zeroExtGraph S`. -/
@[simp, grind =] theorem neighborSet_none_zeroExtGraph :
    (G.zeroExtGraph S).neighborSet none = some '' S := by
  ext x
  cases x with
  | none => simp
  | some a => simp [mem_neighborSet]

end ZeroExtGraph

end SimpleGraph

namespace EuclideanGeometry

section InfinitesimalZeroExt

/-- **General-dimension $0$-extension lemma**: if $(G - v, p|_{V \setminus \{v\}})$ is
infinitesimally rigid in a real inner product space $E$ and
$\{p(v) - p(u) \mid u \in N_G(v)\}$ spans $E$, then $(G, p)$ is infinitesimally rigid in $E$. -/
theorem isInfinitesimallyRigid_of_induce_ne {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph ι} {p : ι → E} (v : ι)
    (hrig : IsInfinitesimallyRigid (G.induce {w : ι | w ≠ v}) (fun w ↦ p w.1))
    (hspan : Submodule.span ℝ {p v - p u | u ∈ G.neighborSet v} = ⊤) :
    IsInfinitesimallyRigid G p := by
  rw [isInfinitesimallyRigid_iff]
  refine le_antisymm ?_ (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
  intro q hq
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hq
  let qSub : {w : ι | w ≠ v} → E := fun w ↦ q w.1
  have hqSub : qSub ∈ LinearMap.ker
      (asimowRothRigidityMap (G.induce {w : ι | w ≠ v}) (fun w ↦ p w.1)) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro w₁ w₂ hw
    exact hq w₁.1 w₂.1 hw
  rw [isInfinitesimallyRigid_iff] at hrig
  have htriv : qSub ∈ trivialFlexSubmodule (fun w : {w : ι | w ≠ v} ↦ p w.1) := hrig ▸ hqSub
  obtain ⟨f, hf_mot, hf_eq⟩ := mem_trivialFlexSubmodule_iff.mp htriv
  have hf_ne : ∀ w : ι, w ≠ v → f (p w) = q w := fun w hw ↦
    congrFun hf_eq ⟨w, hw⟩
  have hperp : ∀ y ∈ Submodule.span ℝ {p v - p u | u ∈ G.neighborSet v},
      ⟪y, f (p v) - q v⟫_ℝ = 0 := fun y hy ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x₁ x₂ _ _ ih₁ ih₂ ↦ by simp only [inner_add_left, ih₁, ih₂, add_zero])
      (fun r x _ ih ↦ by simp only [real_inner_smul_left, ih, mul_zero]) hy
    obtain ⟨u, hu, rfl⟩ := hx
    have huv : u ≠ v := (G.ne_of_adj hu).symm
    have hq_edge : ⟪p v - p u, q v - q u⟫_ℝ = 0 := hq v u hu
    have hf_edge : ⟪p v - p u, f (p v) - f (p u)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hf_mot (p v) (p u)
    have hsub : f (p v) - q v = (f (p v) - f (p u)) - (q v - q u) := by
      rw [hf_ne u huv]; abel
    rw [hsub, inner_sub_right, hf_edge, hq_edge, sub_zero]
  have hself : ⟪f (p v) - q v, f (p v) - q v⟫_ℝ = 0 :=
    hperp _ (hspan ▸ Submodule.mem_top)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
  refine mem_trivialFlexSubmodule_iff.mpr ⟨f, hf_mot, funext fun w ↦ ?_⟩
  by_cases hw : w = v
  · exact hw ▸ hself
  · exact hf_ne w hw

/-- Option-type zero-extension lemma: extending an infinitesimally rigid framework `(G, p)` in
`E` by a vertex `none` at `xStar` joined to `S` yields an infinitesimally rigid framework when
`{xStar - p u | u ∈ S}` spans `E`. -/
theorem isInfinitesimallyRigid_zeroExtGraph {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V} {S : Set V}
    {p : V → E} {xStar : E}
    (hrig : IsInfinitesimallyRigid G p)
    (hspan : Submodule.span ℝ {xStar - p u | u ∈ S} = ⊤) :
    IsInfinitesimallyRigid (G.zeroExtGraph S) (extendConfig p xStar) := by
  refine isInfinitesimallyRigid_of_induce_ne none ?_ ?_
  · have hrig' : IsInfinitesimallyRigid
        ((G.zeroExtGraph S).induce {w : Option V | w ≠ none})
        (p ∘ G.zeroExtGraphInduceNeNoneIso S) :=
      (isInfinitesimallyRigid_comp_iso_iff (G.zeroExtGraphInduceNeNoneIso S) p).mpr hrig
    have hcfg : (fun w : {w : Option V | w ≠ none} ↦ extendConfig p xStar w.1) =
        p ∘ G.zeroExtGraphInduceNeNoneIso S := by
      ext ⟨x, hx⟩
      cases x with
      | none => exact (hx rfl).elim
      | some a => rfl
    rwa [hcfg]
  · convert hspan using 2
    ext y
    simp only [SimpleGraph.neighborSet_none_zeroExtGraph, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨some a, ⟨a, ha, rfl⟩, rfl⟩

end InfinitesimalZeroExt

end EuclideanGeometry

namespace SimpleGraph

section GenericZeroExt

/-- **Generic $0$-extension theorem**: if $G - v$ is generically $d$-rigid on a finite vertex
type and $v$ has at least $d$ neighbors in $G$, then $G$ is generically $d$-rigid. -/
theorem IsRigidGraph.of_induce_ne {V : Type*} [Finite V] {d : ℕ} {G : SimpleGraph V} (v : V)
    (hdeg : d ≤ (G.neighborSet v).ncard)
    (hrig : (G.induce {w : V | w ≠ v}).IsRigidGraph d) :
    G.IsRigidGraph d := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  have hp_sub : EuclideanGeometry.IsGenericConfig (fun w : {w : V | w ≠ v} ↦ p w.1) :=
    hp.comp_injective Subtype.val_injective
  have hrig_sub : EuclideanGeometry.IsInfinitesimallyRigid
      (G.induce {w : V | w ≠ v}) (fun w ↦ p w.1) :=
    isRigidGraph_iff_forall_isGenericConfig.mp hrig _ hp_sub
  have hcard_fin : d ≤ (G.neighborSet v).toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_fin
  have hvS : v ∉ S := fun hv ↦ (G.loopless.irrefl v) (Set.mem_toFinset.mp (hSsub hv))
  have haff : AffineIndependent ℝ (fun w : (insert v S : Finset V) ↦ p w.1) :=
    hp.inGeneralPosition.affineIndependent (by rw [Finset.card_insert_of_notMem hvS, hScard])
  let v₀ : (insert v S : Finset V) := ⟨v, Finset.mem_insert_self v S⟩
  have hfin_span : Module.finrank ℝ
      (vectorSpan ℝ (Set.range (fun w : (insert v S : Finset V) ↦ p w.1))) = d :=
    haff.finrank_vectorSpan (by rw [Fintype.card_coe, Finset.card_insert_of_notMem hvS, hScard])
  have hvec_sub : vectorSpan ℝ (Set.range (fun w : (insert v S : Finset V) ↦ p w.1)) ≤
      Submodule.span ℝ {p v - p u | u ∈ G.neighborSet v} := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ _ v₀, Submodule.span_le]
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    by_cases hwv : w = v
    · subst hwv; simp [v₀]
    · have hwS : w ∈ S := (Finset.mem_insert.mp hw).elim (fun h ↦ (hwv h).elim) id
      have hmem : p v - p w ∈ Submodule.span ℝ {p v - p u | u ∈ G.neighborSet v} :=
        Submodule.subset_span ⟨w, Set.mem_toFinset.mp (hSsub hwS), rfl⟩
      have hsub : p w - p v = -(p v - p w) := by abel
      change p w - p v ∈ Submodule.span ℝ {p v - p u | u ∈ G.neighborSet v}
      rw [hsub]
      exact Submodule.neg_mem _ hmem
  have hspan_top : Submodule.span ℝ {p v - p u | u ∈ G.neighborSet v} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_euclideanSpace_fin]
    calc
      d = Module.finrank ℝ (vectorSpan ℝ (Set.range (fun w : (insert v S : Finset V) ↦ p w.1))) :=
        hfin_span.symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ {p v - p u | u ∈ G.neighborSet v}) :=
        Submodule.finrank_mono hvec_sub
  exact isRigidGraph_iff.mpr
    ⟨p, EuclideanGeometry.isInfinitesimallyRigid_of_induce_ne v hrig_sub hspan_top⟩

/-- Generic $0$-extension theorem (Option-type form): if $G$ is generically $d$-rigid on a
finite vertex type and $|S| \ge d$, then adjoining `none` joined to `S` preserves generic
$d$-rigidity. -/
theorem IsRigidGraph.zeroExtGraph {V : Type*} [Finite V] {d : ℕ} {G : SimpleGraph V} {S : Set V}
    (hS : d ≤ S.ncard) (hrig : G.IsRigidGraph d) :
    (G.zeroExtGraph S).IsRigidGraph d := by
  refine IsRigidGraph.of_induce_ne none ?_ ?_
  · rw [neighborSet_none_zeroExtGraph, Set.ncard_image_of_injective _ (Option.some_injective V)]
    exact hS
  · exact (Iso.isRigidGraph_iff (G.zeroExtGraphInduceNeNoneIso S) d).mpr hrig

end GenericZeroExt

end SimpleGraph

namespace EuclideanGeometry

section ZeroExtWitnesses

/-- Positive finite witness in $\mathbb{R}^2$: extending $K_3$ on `Fin 3` across `{1, 2}` at
$(1, 1)$ produces an infinitesimally rigid framework. -/
theorem isInfinitesimallyRigid_zeroExtGraph_fin3 :
    let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]
    IsInfinitesimallyRigid
      ((⊤ : SimpleGraph (Fin 3)).zeroExtGraph {1, 2}) (extendConfig p !₂[1, 1]) := by
  intro p
  have haff : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem : (1 - x 0 - x 1) • p 0 + x 0 • p 1 + x 1 • p 2 ∈ affineSpan ℝ (Set.range p) := by
      have hcomb : (Finset.univ : Finset (Fin 3)).affineCombination ℝ p
          ![1 - x 0 - x 1, x 0, x 1] ∈ affineSpan ℝ (Set.range p) :=
        affineCombination_mem_affineSpan (by simp [Fin.sum_univ_three]; ring) p
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        (by simp [Fin.sum_univ_three]; ring), Fin.sum_univ_three] at hcomb
      simpa [add_assoc] using hcomb
    convert hmem using 1
    ext i; fin_cases i <;> simp [p]
  have hrig3 : IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 3)) p :=
    isInfinitesimallyRigid_top_of_affineSpan_eq_top p haff
  refine isInfinitesimallyRigid_zeroExtGraph hrig3 ?_
  rw [eq_top_iff]
  intro y _
  have he1 : !₂[1, 1] - p 1 ∈ Submodule.span ℝ {!₂[1, 1] - p u | u ∈ ({1, 2} : Set (Fin 3))} :=
    Submodule.subset_span ⟨1, Or.inl rfl, rfl⟩
  have he2 : !₂[1, 1] - p 2 ∈ Submodule.span ℝ {!₂[1, 1] - p u | u ∈ ({1, 2} : Set (Fin 3))} :=
    Submodule.subset_span ⟨2, Or.inr rfl, rfl⟩
  have hy : y = y 1 • (!₂[1, 1] - p 1) + y 0 • (!₂[1, 1] - p 2) := by
    ext i; fin_cases i <;> simp [p]
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he1) (Submodule.smul_mem _ _ he2)

end ZeroExtWitnesses

end EuclideanGeometry

namespace SimpleGraph

/-- Positive generic $0$-extension witness: adding a degree-$2$ vertex to $K_3$ produces a
generically $2$-rigid graph on `Option (Fin 3)`. -/
theorem isRigidGraph_zeroExtGraph_top_fin3 :
    ((⊤ : SimpleGraph (Fin 3)).zeroExtGraph {1, 2}).IsRigidGraph 2 :=
  (isRigidGraph_top 2).zeroExtGraph (by rw [Set.ncard_pair (by decide)])

/-- Negative sharpness witness: adding a degree-$1$ vertex to $K_3$ does not yield a
generically $2$-rigid graph in $\mathbb{R}^2$. -/
theorem not_isRigidGraph_zeroExtGraph_singleton_top_fin3 :
    ¬ ((⊤ : SimpleGraph (Fin 3)).zeroExtGraph {0}).IsRigidGraph 2 := by
  intro hrig
  obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig (Option (Fin 3)) Finite.to_countable 2
  have hinf : EuclideanGeometry.IsInfinitesimallyRigid
      ((⊤ : SimpleGraph (Fin 3)).zeroExtGraph {0}) p :=
    isRigidGraph_iff_forall_isGenericConfig.mp hrig p hp
  have hcard : 2 + 1 ≤ Fintype.card (Option (Fin 3)) := by simp
  have haff : affineSpan ℝ (Set.range p) = ⊤ := hp.affineSpan_eq_top hcard
  have hge := hinf.card_edgeSet_ge haff
  have heq : Nat.card ((⊤ : SimpleGraph (Fin 3)).zeroExtGraph {0}).edgeSet = 4 := by
    classical
    let G0 : SimpleGraph (Option (Fin 3)) := (⊤ : SimpleGraph (Fin 3)).zeroExtGraph {0}
    have hset : G0.edgeSet =
        (({s(none, some 0), s(some 0, some 1), s(some 0, some 2), s(some 1, some 2)} :
          Finset (Sym2 (Option (Fin 3)))) : Set (Sym2 (Option (Fin 3)))) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with _ | a <;> rcases y with _ | b
        · simp [G0]
        · fin_cases b <;> simp [G0]
        · fin_cases a <;> simp [G0]
        · fin_cases a <;> fin_cases b <;> simp [G0]
    rw [show ((⊤ : SimpleGraph (Fin 3)).zeroExtGraph {0}).edgeSet = G0.edgeSet from rfl,
      hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  rw [heq] at hge
  simp at hge

end SimpleGraph
