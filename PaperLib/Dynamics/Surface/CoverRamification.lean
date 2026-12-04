module

public import PaperLib.Dynamics.Surface.KontsevichZorich
public import PaperLib.Dynamics.Surface.Pullback
public import PaperLib.Dynamics.Surface.SlitCover
public import PaperLib.Dynamics.Surface.SubdivisionHomology
public import PaperLib.Topology.VectorBundle.Equivariant
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Covering Ramification Data, Subdivision Affine Lifts, and Quotient Hodge Bundles

Reusable origami covering, affine-group, and Hodge-bundle theory on top of
`PaperLib.Dynamics.Surface.*` and `PaperLib.Topology.VectorBundle.Equivariant`:
1. `IsCovering.ramificationData`, affine invariance, unique-ramification fixed points,
   composition, Abhyankar–Hurwitz pullbacks, and slit-cover holonomy-orbit formula.
2. Torus congruence stabilizers (`CongruenceSubgroup.Gamma`).
3. Crisp–Paoluzzi two-generator `Aff` decomposition and subdivision affine lifting/descent.
4. $\mathrm{SL}(2, \mathbb{R})$-orbit quotient Hodge bundle `HodgeOrbitBundle O`, KZ flow,
   fiberwise symplectic form, and nontrivial invariant isotropic subbundle witnesses.

## Main declarations

- Ramification data: `Dynamics.Origami.IsCovering.ramificationData`,
  `Dynamics.Origami.AffDescendsAlong.ramificationData_affVertexHom`,
  `Dynamics.Origami.AffDescendsAlong.affVertexHom_eq_of_unique_ramificationData`,
  `Dynamics.Origami.IsCovering.ramificationData_comp`,
  `Dynamics.Origami.ramificationData_pullbackSnd`,
  `Dynamics.Origami.ramificationData_pullbackBase`,
  `Dynamics.Origami.ramificationData_slitProj`.
- Torus congruence stabilizers: `Dynamics.Origami.torus_affDerivative_mem_Gamma_of_fix_basis`,
  `Dynamics.Origami.torus_affVertexHom_eq_of_mem_Gamma_of_fix_zero`.
- Subdivision affine lifting: `Dynamics.Origami.aff_eq_autToAff_mul_closure_of_lifts_cpGenAB`,
  `Dynamics.Origami.subdivideLiftAPerm`, `Dynamics.Origami.subdivideLiftBPerm`,
  `Dynamics.Origami.exists_aff_of_subdivide_aff_of_lifts_cpGenAB`.
- Quotient Hodge bundles & KZ flow: `Dynamics.Origami.HodgeOrbitBundle`,
  `Dynamics.Origami.kzFlow`, `Dynamics.Origami.hodgeOrbitSymplecticForm`,
  `Dynamics.Origami.hodgeOrbitSubbundle`,
  `Dynamics.Origami.IsCovering.exists_sl2R_invariant_isotropic_hodgeSubbundle`.
-/

@[expose] public section

namespace Dynamics

namespace Origami

/-! ### 1. Ramification Data of Origami Coverings -/

section RamificationData

variable {Sq₁ Sq₂ Sq₃ : Type*}

lemma IsCovering.vertexMap_comp {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {O₃ : Origami Sq₃}
    {p : Sq₁ → Sq₂} {q : Sq₂ → Sq₃} (hp : IsCovering O₁ O₂ p) (hq : IsCovering O₂ O₃ q)
    (v : O₁.Vertices) : (hq.comp hp).vertexMap v = hq.vertexMap (hp.vertexMap v) := by
  obtain ⟨s, rfl⟩ := O₁.vertexMk_surjective v; rfl

/-- Multiplicativity of relative vertex branching indices along $O_1 \xrightarrow{p} O_2
\xrightarrow{q} O_3$: $e_{q \circ p}(u) = e_p(u) \cdot e_q(p_*(u))$. -/
theorem IsCovering.vertexBranchingIndex_comp [Finite Sq₃]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {O₃ : Origami Sq₃}
    {p : Sq₁ → Sq₂} {q : Sq₂ → Sq₃} (hp : IsCovering O₁ O₂ p) (hq : IsCovering O₂ O₃ q)
    (u : O₁.Vertices) : (hq.comp hp).vertexBranchingIndex u =
      hp.vertexBranchingIndex u * hq.vertexBranchingIndex (hp.vertexMap u) := by
  apply Nat.eq_of_mul_eq_mul_left (O₃.vertexRamification_pos ((hq.comp hp).vertexMap u))
  rw [← (hq.comp hp).vertexRamification_eq_mul_vertexBranchingIndex u,
    hp.vertexRamification_eq_mul_vertexBranchingIndex u,
    hq.vertexRamification_eq_mul_vertexBranchingIndex (hp.vertexMap u), hp.vertexMap_comp hq u]
  ring

private lemma finset_biUnion_val_eq_bind {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (hd : Set.PairwiseDisjoint (s : Set α) t) :
    (s.biUnion t).val = s.val.bind (fun a ↦ (t a).val) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hdisj : Disjoint (t a) (s.biUnion t) := Finset.disjoint_left.mpr fun x hxa hxs ↦ by
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxs
      have hne : a ≠ b := fun h ↦ ha (h ▸ hb)
      exact Finset.disjoint_left.mp (hd (by simp) (by simp [hb]) hne) hxa hxb
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ hdisj,
      Finset.disjUnion_val, ih (hd.subset (by simp)), ← Finset.cons_eq_insert a s ha,
      Finset.cons_val, Multiset.cons_bind]

private lemma multiset_map_filter_eq_bind_proj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (p : α → β) (f : α → ℕ) (hP : ∀ a, P a → Q (p a)) :
    (Finset.univ.filter P).val.map f = (Finset.univ.filter Q).val.bind
      (fun b ↦ (Finset.univ.filter (fun a ↦ p a = b ∧ P a)).val.map f) := by
  let _ := Classical.decEq α
  have hpart : Finset.univ.filter P = (Finset.univ.filter Q).biUnion
      (fun b ↦ Finset.univ.filter (fun a ↦ p a = b ∧ P a)) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ha ↦ ⟨p a, hP a ha, rfl, ha⟩, fun ⟨_, _, _, ha⟩ ↦ ha⟩
  rw [hpart, finset_biUnion_val_eq_bind _ _ fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1), Multiset.map_bind]

/-- The ramification data of $p : O_1 \to O_2$ over $v \in V(O_2)$: the multiset of relative
branching indices $e_p(u)$ for $u \in p_*^{-1}(v)$. -/
noncomputable def IsCovering.ramificationData [Finite Sq₁] {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (v : O₂.Vertices) : Multiset ℕ := by
  classical
  let _ : Fintype O₁.Vertices := Fintype.ofFinite O₁.Vertices
  exact (Finset.univ.filter (fun u : O₁.Vertices ↦ hp.vertexMap u = v)).val.map
    hp.vertexBranchingIndex

lemma IsCovering.ramificationData_def [Finite Sq₁] {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) [Fintype O₁.Vertices] [DecidableEq O₂.Vertices]
    (v : O₂.Vertices) : hp.ramificationData v =
      (Finset.univ.filter (fun u : O₁.Vertices ↦ hp.vertexMap u = v)).val.map
        hp.vertexBranchingIndex := by
  classical simp only [ramificationData]; congr 2; ext u; simp

@[grind =] lemma IsCovering.count_ramificationData_eq [Finite Sq₁] {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p)
    [Fintype O₁.Vertices] [DecidableEq O₂.Vertices] (v : O₂.Vertices) (k : ℕ) :
    (hp.ramificationData v).count k = (Finset.univ.filter (fun u : O₁.Vertices ↦
      hp.vertexMap u = v ∧ hp.vertexBranchingIndex u = k)).card := by
  rw [hp.ramificationData_def, Multiset.count_map]
  change (Multiset.filter (fun u : O₁.Vertices ↦ k = hp.vertexBranchingIndex u)
      (Finset.univ.filter (fun u : O₁.Vertices ↦ hp.vertexMap u = v)).val).card = _
  rw [← Finset.filter_val, Finset.filter_filter]
  congr 1; apply congrArg Finset.val; ext u; simp [eq_comm]

/-- Sum of `hp.ramificationData` over $[t]_{O_2}$ equals the fiber degree $|p^{-1}(t)|$. -/
@[grind =] theorem IsCovering.sum_ramificationData_eq_degree [Fintype Sq₁] [Finite Sq₂]
    [DecidableEq Sq₂] {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (hconn : O₂.IsConnected) (t : Sq₂) :
    (hp.ramificationData (O₂.vertexMk t)).sum = Fintype.card {s : Sq₁ // p s = t} := by
  classical
  rw [hp.ramificationData_def]; exact hp.sum_vertexBranchingIndex_fiber_eq hconn (O₂.vertexMk t) t

/-- **Invariance of ramification data under affine descent**:
$\mathrm{ram}_p(\Psi_{O_2}(f_2)(v)) = \mathrm{ram}_p(v)$ for every $v \in V(O_2)$. -/
theorem AffDescendsAlong.ramificationData_affVertexHom [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hp : IsCovering O₁ O₂ p)
    (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) (v : O₂.Vertices) :
    hp.ramificationData (O₂.affVertexHom f₂ v) = hp.ramificationData v := by
  classical
  let _ : Fintype O₁.Vertices := Fintype.ofFinite O₁.Vertices
  rw [hp.ramificationData_def, hp.ramificationData_def,
    show Finset.univ.filter (fun u : O₁.Vertices ↦ hp.vertexMap u = O₂.affVertexHom f₂ v) =
      (Finset.univ.filter (fun u : O₁.Vertices ↦ hp.vertexMap u = v)).map
        (O₁.affVertexHom f₁).toEmbedding from by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun hu ↦ ⟨(O₁.affVertexHom f₁).symm u, (O₂.affVertexHom f₂).injective <| by
          rw [← hd.vertexMap_affVertexHom hp, (O₁.affVertexHom f₁).apply_symm_apply, hu],
        (O₁.affVertexHom f₁).apply_symm_apply u⟩,
        fun ⟨w, hw, h⟩ ↦ by rw [← h, hd.vertexMap_affVertexHom hp, hw]⟩,
    Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun u _ ↦ hd.vertexBranchingIndex_affVertexHom hp u

/-- **Unique ramification-data fixed point**: if $v \in V(O_2)$ has unique ramification multiset
$\mathrm{ram}_p(v)$, then $f_2$ fixes $v$. -/
theorem AffDescendsAlong.affVertexHom_eq_of_unique_ramificationData [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hp : IsCovering O₁ O₂ p)
    (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) {v : O₂.Vertices}
    (huniq : ∀ w : O₂.Vertices, hp.ramificationData w = hp.ramificationData v → w = v) :
    O₂.affVertexHom f₂ v = v := huniq _ (hd.ramificationData_affVertexHom hp v)

/-- Relative unique ramification-data fixed-point criterion on an invariant subset
$S \subseteq V(O_2)$. -/
theorem AffDescendsAlong.affVertexHom_eq_of_unique_ramificationData_on [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hp : IsCovering O₁ O₂ p)
    (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) {S : Set O₂.Vertices}
    (hS : ∀ w ∈ S, O₂.affVertexHom f₂ w ∈ S) {v : O₂.Vertices} (hv : v ∈ S)
    (huniq : ∀ w ∈ S, hp.ramificationData w = hp.ramificationData v → w = v) :
    O₂.affVertexHom f₂ v = v := huniq _ (hS v hv) (hd.ramificationData_affVertexHom hp v)

/-- **Composition formula for ramification data**:
$\mathrm{ram}_{q \circ p}(v) = \bigsqcup_{u \in q_*^{-1}(v)} e_q(u) \cdot \mathrm{ram}_p(u)$. -/
theorem IsCovering.ramificationData_comp [Finite Sq₁] [Finite Sq₃]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {O₃ : Origami Sq₃}
    {p : Sq₁ → Sq₂} {q : Sq₂ → Sq₃} (hp : IsCovering O₁ O₂ p) (hq : IsCovering O₂ O₃ q)
    [Fintype O₂.Vertices] [DecidableEq O₃.Vertices] (v : O₃.Vertices) :
    (hq.comp hp).ramificationData v =
      (Finset.univ.filter (fun u : O₂.Vertices ↦ hq.vertexMap u = v)).val.bind
        (fun u ↦ (hp.ramificationData u).map (fun e ↦ e * hq.vertexBranchingIndex u)) := by
  classical
  let _ : Fintype O₁.Vertices := Fintype.ofFinite O₁.Vertices
  rw [(hq.comp hp).ramificationData_def,
    multiset_map_filter_eq_bind_proj (fun w ↦ (hq.comp hp).vertexMap w = v)
      (fun u ↦ hq.vertexMap u = v) hp.vertexMap _ fun w hw ↦ by rwa [← hp.vertexMap_comp hq w]]
  refine Multiset.bind_congr fun u hu ↦ ?_
  rw [hp.ramificationData_def, Multiset.map_map,
    show Finset.univ.filter (fun w ↦ hp.vertexMap w = u ∧ (hq.comp hp).vertexMap w = v) =
      Finset.univ.filter (fun w ↦ hp.vertexMap w = u) from by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [hp.vertexMap_comp hq, h]; exact
        (Finset.mem_filter.mp hu).2⟩⟩]
  exact Multiset.map_congr rfl fun w hw ↦ by
    rw [hp.vertexBranchingIndex_comp hq w, (Finset.mem_filter.mp hw).2]; rfl

lemma vertexBranchingIndex_pullbackBase_eq [Finite Sq₃]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami Sq₃} {π₁ : Sq₁ → Sq₃} {π₂ : Sq₂ → Sq₃}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (u : (pullback h₁ h₂).Vertices) :
    (isCovering_pullbackBase h₁ h₂).vertexBranchingIndex u =
      Nat.lcm (h₁.vertexBranchingIndex ((isCovering_pullbackFst h₁ h₂).vertexMap u))
        (h₂.vertexBranchingIndex ((isCovering_pullbackSnd h₁ h₂).vertexMap u)) := by
  obtain ⟨x, rfl⟩ := (pullback h₁ h₂).vertexMk_surjective u
  rw [IsCovering.vertexBranchingIndex_def, (isCovering_pullbackBase h₁ h₂).vertexMap_vertexMk,
    (isCovering_pullbackFst h₁ h₂).vertexMap_vertexMk,
    (isCovering_pullbackSnd h₁ h₂).vertexMap_vertexMk, pullbackBase_def, pullbackFst_def,
    pullbackSnd_def, vertexRamification_pullback,
    h₁.vertexRamification_eq_mul_vertexBranchingIndex,
    h₂.vertexRamification_eq_mul_vertexBranchingIndex,
    show h₂.vertexMap (O₂.vertexMk x.1.2) = h₁.vertexMap (O₁.vertexMk x.1.1) by
      rw [h₁.vertexMap_vertexMk, h₂.vertexMap_vertexMk, x.2],
    h₁.vertexMap_vertexMk, Nat.lcm_mul_left, Nat.mul_div_right _ (B.vertexRamification_pos _)]

lemma vertexBranchingIndex_pullbackSnd_eq [Finite Sq₂] [Finite Sq₃]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami Sq₃} {π₁ : Sq₁ → Sq₃} {π₂ : Sq₂ → Sq₃}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (u : (pullback h₁ h₂).Vertices) :
    (isCovering_pullbackSnd h₁ h₂).vertexBranchingIndex u =
      Nat.lcm (h₁.vertexBranchingIndex ((isCovering_pullbackFst h₁ h₂).vertexMap u))
          (h₂.vertexBranchingIndex ((isCovering_pullbackSnd h₁ h₂).vertexMap u)) /
        h₂.vertexBranchingIndex ((isCovering_pullbackSnd h₁ h₂).vertexMap u) := by
  have hvm : (isCovering_pullbackBase h₁ h₂).vertexMap u =
      (h₂.comp (isCovering_pullbackSnd h₁ h₂)).vertexMap u := by
    obtain ⟨x, rfl⟩ := (pullback h₁ h₂).vertexMk_surjective u
    exact congrArg B.vertexMk (pullbackBase_eq_π₂_pullbackSnd x)
  have hmul : (isCovering_pullbackBase h₁ h₂).vertexBranchingIndex u =
      (isCovering_pullbackSnd h₁ h₂).vertexBranchingIndex u *
        h₂.vertexBranchingIndex ((isCovering_pullbackSnd h₁ h₂).vertexMap u) := by
    rw [← (isCovering_pullbackSnd h₁ h₂).vertexBranchingIndex_comp h₂ u,
      IsCovering.vertexBranchingIndex_def, IsCovering.vertexBranchingIndex_def, hvm]
  rw [← vertexBranchingIndex_pullbackBase_eq h₁ h₂ u, hmul, Nat.mul_div_cancel _
    ((h₂.vertexBranchingIndex_pos _))]

/-- **Abhyankar–Hurwitz pullback ramification data along `pullbackSnd`**: each
$e_1 \in \mathrm{ram}_{\pi_1}((\pi_2)_*(u_2))$ contributes $\gcd(e_1, e_2)$ copies of
$\mathrm{lcm}(e_1, e_2) / e_2$. -/
theorem ramificationData_pullbackSnd [Finite Sq₁] [Finite Sq₂] [Finite Sq₃]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami Sq₃} {π₁ : Sq₁ → Sq₃} {π₂ : Sq₂ → Sq₃}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (u₂ : O₂.Vertices) :
    (isCovering_pullbackSnd h₁ h₂).ramificationData u₂ =
      (h₁.ramificationData (h₂.vertexMap u₂)).bind (fun e₁ ↦
        Multiset.replicate (Nat.gcd e₁ (h₂.vertexBranchingIndex u₂))
          (Nat.lcm e₁ (h₂.vertexBranchingIndex u₂) / h₂.vertexBranchingIndex u₂)) := by
  classical
  let _ : Fintype (pullback h₁ h₂).Vertices := Fintype.ofFinite _
  let _ : Fintype O₁.Vertices := Fintype.ofFinite _
  set pFst := isCovering_pullbackFst h₁ h₂; set pSnd := isCovering_pullbackSnd h₁ h₂
  rw [pSnd.ramificationData_def, h₁.ramificationData_def, Multiset.bind_map,
    multiset_map_filter_eq_bind_proj (fun u ↦ pSnd.vertexMap u = u₂)
      (fun v₁ ↦ h₁.vertexMap v₁ = h₂.vertexMap u₂) pFst.vertexMap _ fun u hu ↦ by
        obtain ⟨x, rfl⟩ := (pullback h₁ h₂).vertexMk_surjective u
        rw [pFst.vertexMap_vertexMk, h₁.vertexMap_vertexMk, ← hu, pSnd.vertexMap_vertexMk,
          h₂.vertexMap_vertexMk, pullbackFst_def, pullbackSnd_def, x.2]]
  refine Multiset.bind_congr fun v₁ hv₁ ↦ ?_
  rw [Multiset.map_congr rfl fun u hu ↦ by
      have ⟨hu₁, hu₂⟩ := (Finset.mem_filter.mp hu).2
      rw [vertexBranchingIndex_pullbackSnd_eq h₁ h₂ u, hu₁, hu₂], Multiset.map_const']
  exact congrArg (fun n ↦ Multiset.replicate n _)
    (card_filter_jointVertexFiber_pullback h₁ h₂ (Finset.mem_filter.mp hv₁).2)

/-- **Abhyankar–Hurwitz pullback ramification data along `pullbackBase`**: each pair
$(e_1, e_2) \in \mathrm{ram}_{\pi_1}(v) \times \mathrm{ram}_{\pi_2}(v)$ contributes
$\gcd(e_1, e_2)$ copies of $\mathrm{lcm}(e_1, e_2)$. -/
theorem ramificationData_pullbackBase [Finite Sq₁] [Finite Sq₂] [Finite Sq₃]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami Sq₃} {π₁ : Sq₁ → Sq₃} {π₂ : Sq₂ → Sq₃}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (v : B.Vertices) :
    (isCovering_pullbackBase h₁ h₂).ramificationData v =
      (h₂.ramificationData v).bind (fun e₂ ↦ (h₁.ramificationData v).bind (fun e₁ ↦
        Multiset.replicate (Nat.gcd e₁ e₂) (Nat.lcm e₁ e₂))) := by
  classical
  let _ : Fintype O₂.Vertices := Fintype.ofFinite _
  let _ : Fintype (pullback h₁ h₂).Vertices := Fintype.ofFinite _
  have hvm : ∀ u : (pullback h₁ h₂).Vertices, (isCovering_pullbackBase h₁ h₂).vertexMap u =
      (h₂.comp (isCovering_pullbackSnd h₁ h₂)).vertexMap u := fun u ↦ by
    obtain ⟨x, rfl⟩ := (pullback h₁ h₂).vertexMk_surjective u
    exact congrArg B.vertexMk (pullbackBase_eq_π₂_pullbackSnd x)
  rw [show (isCovering_pullbackBase h₁ h₂).ramificationData v =
        (h₂.comp (isCovering_pullbackSnd h₁ h₂)).ramificationData v from by
      rw [(isCovering_pullbackBase h₁ h₂).ramificationData_def,
        (h₂.comp (isCovering_pullbackSnd h₁ h₂)).ramificationData_def]; simp_rw [hvm]
      exact Multiset.map_congr rfl fun u _ ↦ by
        rw [IsCovering.vertexBranchingIndex_def, IsCovering.vertexBranchingIndex_def, hvm u],
    (isCovering_pullbackSnd h₁ h₂).ramificationData_comp h₂ v, h₂.ramificationData_def,
    Multiset.bind_map]
  refine Multiset.bind_congr fun u₂ hu₂ ↦ ?_
  rw [ramificationData_pullbackSnd h₁ h₂ u₂, (Finset.mem_filter.mp hu₂).2, Multiset.map_bind]
  exact Multiset.bind_congr fun e₁ _ ↦ by
    rw [Multiset.map_replicate, Nat.div_mul_cancel (Nat.dvd_lcm_right e₁ _)]

/-- **Slit-cover ramification data formula**: `ramificationData` of `isCovering_slitProj`
over $[s]_O$ equals the multiset of `orbitMinPeriod` values of `O.vertexHolonomy α β s`. -/
theorem ramificationData_slitProj [Finite Sq₁] {K : Type*} [Finite K]
    (O : Origami Sq₁) (α β : Sq₁ → Equiv.Perm K) (s : Sq₁)
    [Fintype (O.vertexHolonomy α β s).OrbitQuotient] :
    (O.isCovering_slitProj α β).ramificationData (O.vertexMk s) =
      (Finset.univ : Finset (O.vertexHolonomy α β s).OrbitQuotient).val.map
        (O.vertexHolonomy α β s).orbitMinPeriod := by
  classical
  let _ : Fintype (O.slitCover α β).Vertices := Fintype.ofFinite _
  set hp := O.isCovering_slitProj α β; let e := O.slitVertexFiberEquiv α β s
  rw [hp.ramificationData_def, show Finset.univ.filter (fun u : (O.slitCover α β).Vertices ↦
      hp.vertexMap u = O.vertexMk s) =
      Finset.univ.map ⟨fun ω ↦ (e ω).1, Subtype.val_injective.comp e.injective⟩ from by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hu ↦ ⟨e.symm ⟨u, hu⟩, congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩,
        fun ⟨ω, hω⟩ ↦ hω ▸ (e ω).2⟩, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun ω _ ↦ ?_
  obtain ⟨k, rfl⟩ := (O.vertexHolonomy α β s).mkOrbitQuotient_surjective ω
  exact (O.vertexBranchingIndex_slitProj_vertexMk α β s k).trans
    (Equiv.Perm.orbitMinPeriod_mkOrbitQuotient _ k).symm

/-- Unramified slit-cover corollary: if `O.vertexHolonomy α β s = 1`, then the ramification data
over `[s]_O` consists of $|K|$ copies of `1`. -/
@[grind =] theorem ramificationData_slitProj_of_vertexHolonomy_eq_one [Finite Sq₁] {K : Type*}
    [Fintype K] (O : Origami Sq₁) (α β : Sq₁ → Equiv.Perm K) {s : Sq₁}
    (h : O.vertexHolonomy α β s = 1) :
    (O.isCovering_slitProj α β).ramificationData (O.vertexMk s) =
      Multiset.replicate (Fintype.card K) 1 := by
  classical
  have : Finite (O.vertexHolonomy α β s).OrbitQuotient :=
    Finite.of_surjective _ (O.vertexHolonomy α β s).mkOrbitQuotient_surjective
  let _ : Fintype (O.vertexHolonomy α β s).OrbitQuotient := Fintype.ofFinite _
  rw [ramificationData_slitProj]
  have hconst : ∀ ω ∈ (Finset.univ : Finset (O.vertexHolonomy α β s).OrbitQuotient).val,
      (O.vertexHolonomy α β s).orbitMinPeriod ω = 1 := fun ω _ ↦ by
    obtain ⟨k, rfl⟩ := (O.vertexHolonomy α β s).mkOrbitQuotient_surjective ω
    rw [Equiv.Perm.orbitMinPeriod_mkOrbitQuotient, h, Equiv.Perm.coe_one, Function.minimalPeriod_id]
  rw [Multiset.map_congr rfl hconst, Multiset.map_const']
  congr 1; exact Fintype.card_congr
    { toFun := fun ω ↦ Quotient.liftOn ω id fun _ _ ⟨_, hr⟩ ↦ by simpa [h] using hr
      invFun := (O.vertexHolonomy α β s).mkOrbitQuotient
      left_inv := fun ω ↦ by
        obtain ⟨k, rfl⟩ := (O.vertexHolonomy α β s).mkOrbitQuotient_surjective ω; rfl
      right_inv := fun _ ↦ rfl }

end RamificationData

/-! ### 2. Torus Congruence Stabilizers -/

section TorusCongruenceStabilizers

/-- Divisibility monotonicity of principal congruence subgroups: $d \mid m \implies
\Gamma(m) \le \Gamma(d)$. -/
theorem mem_Gamma_of_dvd {m d : ℕ} (hd : d ∣ m) {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : A ∈ CongruenceSubgroup.Gamma m) : A ∈ CongruenceSubgroup.Gamma d := by
  rw [CongruenceSubgroup.Gamma_mem] at hA ⊢
  have hc : ∀ z w : ℤ, (z : ZMod m) = (w : ZMod m) → (z : ZMod d) = (w : ZMod d) :=
    fun z w hzw ↦ by simpa using congrArg (ZMod.castHom hd (ZMod d)) hzw
  exact ⟨by simpa using hc (A 0 0) 1 (by simpa using hA.1),
    by simpa using hc (A 0 1) 0 (by simpa using hA.2.1),
    by simpa using hc (A 1 0) 0 (by simpa using hA.2.2.1),
    by simpa using hc (A 1 1) 1 (by simpa using hA.2.2.2)⟩

/-- **Torus basis-fixing congruence criterion**: if $h \in \mathrm{Aff}(T_m)$ fixes the origin
and two unit-scaled axes `![u, 0]`, `![0, v]`, then `torusAffTranslation m h = 0` and
`(torus m).affDerivative h ∈ CongruenceSubgroup.Gamma m`. -/
theorem torus_affDerivative_mem_Gamma_of_fix_basis (m : ℕ)
    (h : (torus m).Aff) {u v : ZMod m} (hu : IsUnit u) (hv : IsUnit v)
    (h0 : (torus m).affVertexHom h ((torusVertexCornerEquiv m).symm 0) =
      (torusVertexCornerEquiv m).symm 0)
    (h1 : (torus m).affVertexHom h ((torusVertexCornerEquiv m).symm ![u, 0]) =
      (torusVertexCornerEquiv m).symm ![u, 0])
    (h2 : (torus m).affVertexHom h ((torusVertexCornerEquiv m).symm ![0, v]) =
      (torusVertexCornerEquiv m).symm ![0, v]) :
    torusAffTranslation m h = 0 ∧ (torus m).affDerivative h ∈ CongruenceSubgroup.Gamma m := by
  have ht0 : torusAffTranslation m h = 0 := by
    rw [torusAffTranslation_def, h0, Equiv.apply_symm_apply]
  refine ⟨ht0, ?_⟩
  have he1 := torusVertexCornerEquiv_affVertexHom_symm m h ![u, 0]
  have he2 := torusVertexCornerEquiv_affVertexHom_symm m h ![0, v]
  rw [h1, Equiv.apply_symm_apply, ht0, add_zero] at he1
  rw [h2, Equiv.apply_symm_apply, ht0, add_zero] at he2
  rw [CongruenceSubgroup.Gamma_mem]
  exact ⟨hu.mul_right_cancel (by simpa [Matrix.mulVec, dotProduct] using (congrFun he1 0).symm),
    hv.mul_right_cancel (by simpa [Matrix.mulVec, dotProduct] using (congrFun he2 0).symm),
    hu.mul_right_cancel (by simpa [Matrix.mulVec, dotProduct] using (congrFun he1 1).symm),
    hv.mul_right_cancel (by simpa [Matrix.mulVec, dotProduct] using (congrFun he2 1).symm)⟩

/-- Conversely, if $h \in \mathrm{Aff}(T_m)$ fixes the origin and has derivative in $\Gamma(m)$,
then $h$ fixes every vertex of $T_m$. -/
theorem torus_affVertexHom_eq_of_mem_Gamma_of_fix_zero (m : ℕ) (h : (torus m).Aff)
    (h0 : (torus m).affVertexHom h ((torusVertexCornerEquiv m).symm 0) =
      (torusVertexCornerEquiv m).symm 0)
    (hG : (torus m).affDerivative h ∈ CongruenceSubgroup.Gamma m) :
    (torus m).affVertexHom h = 1 := by
  have ht0 : torusAffTranslation m h = 0 := by
    rw [torusAffTranslation_def, h0, Equiv.apply_symm_apply]
  rw [CongruenceSubgroup.Gamma_mem] at hG; rcases hG with ⟨h00, h01, h10, h11⟩
  ext w; apply (torusVertexCornerEquiv m).injective
  obtain ⟨v, rfl⟩ := (torusVertexCornerEquiv m).symm.surjective w
  rw [torusVertexCornerEquiv_affVertexHom_symm, ht0, add_zero, Equiv.Perm.one_apply,
    Equiv.apply_symm_apply]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]

end TorusCongruenceStabilizers

/-! ### 3. Two-Generator `Aff` Decomposition and Subdivision Affine Lifting -/

section SubdivisionAffineLifting

variable {Sq : Type*}

/-- Crisp–Paoluzzi relation $c = \mathrm{conj}(x_1) \cdot a$ in `FreeGroup.specialAutTwo`. -/
theorem cpGenC_eq_conj_mul_cpGenA : FreeGroup.cpGenC =
    ⟨MulAut.conj (FreeGroup.of 1), FreeGroup.conj_mem_specialAutTwo _⟩ * FreeGroup.cpGenA := by
  apply Subtype.ext; apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom
  intro i; fin_cases i
  · change FreeGroup.cpAutC (FreeGroup.of 0) =
      MulAut.conj (FreeGroup.of 1) (FreeGroup.cpAutA (FreeGroup.of 0))
    simp only [FreeGroup.cpAutC_of_zero, FreeGroup.cpAutA_of_zero, MulAut.conj_apply]; group
  · change FreeGroup.cpAutC (FreeGroup.of 1) =
      MulAut.conj (FreeGroup.of 1) (FreeGroup.cpAutA (FreeGroup.of 1))
    simp only [FreeGroup.cpAutC_of_one, FreeGroup.cpAutA_of_one, MulAut.conj_apply]; group

/-- **Two-generator `Aff` decomposition**: if $O$ lifts `cpAutA` and `cpAutB`, then its Veech
group is $\mathrm{SL}_2(\mathbb{Z})$ and every $f \in \mathrm{Aff}(O)$ factors as
`O.autToAff u * w` with $w \in \langle g_A, g_B \rangle$. -/
theorem aff_eq_autToAff_mul_closure_of_lifts_cpGenAB (O : Origami Sq)
    {τA τB : Equiv.Perm Sq} (hA : O.IsAffineIntertwining FreeGroup.cpAutA τA)
    (hB : O.IsAffineIntertwining FreeGroup.cpAutB τB) :
    O.veechSubgroup = ⊤ ∧ ∀ f : O.Aff, ∃ u : O.autSubgroup, ∃ w ∈ Subgroup.closure
        ({O.affMk ⟨(FreeGroup.cpGenA, τA), hA⟩,
          O.affMk ⟨(FreeGroup.cpGenB, τB), hB⟩} : Set O.Aff), f = O.autToAff u * w := by
  set gA : O.Aff := O.affMk ⟨(FreeGroup.cpGenA, τA), hA⟩
  set gB : O.Aff := O.affMk ⟨(FreeGroup.cpGenB, τB), hB⟩
  set H : Subgroup O.Aff := Subgroup.closure ({gA, gB} : Set O.Aff)
  have hsurj : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ w ∈ H, O.affDerivative w = A := by
    intro A; obtain ⟨φ, rfl⟩ := FreeGroup.specialAutTwoToSL_surjective A
    refine Subgroup.closure_induction
      (p := fun ψ _ ↦ ∃ w ∈ H, O.affDerivative w = FreeGroup.specialAutTwoToSL ψ)
      ?_ ⟨1, H.one_mem, by simp⟩
      (fun _ _ _ _ ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩ ↦
        ⟨w₁ * w₂, H.mul_mem hw₁ hw₂, by rw [map_mul, h₁, h₂, map_mul]⟩)
      (fun _ _ ⟨w, hw, h⟩ ↦ ⟨w⁻¹, H.inv_mem hw, by rw [map_inv, h, map_inv]⟩)
      (by rw [FreeGroup.closure_cpGen_eq_top]; trivial)
    rintro ψ (rfl | rfl | rfl)
    · exact ⟨gA, Subgroup.subset_closure (by simp), rfl⟩
    · exact ⟨gB, Subgroup.subset_closure (by simp), rfl⟩
    · refine ⟨gA, Subgroup.subset_closure (by simp), ?_⟩
      rw [cpGenC_eq_conj_mul_cpGenA, map_mul, show FreeGroup.specialAutTwoToSL
          ⟨MulAut.conj (FreeGroup.of 1), FreeGroup.conj_mem_specialAutTwo _⟩ = 1 from
        Subtype.ext (FreeGroup.abMatrixTwo_conj _), one_mul]; rfl
  refine ⟨eq_top_iff.mpr fun A _ ↦ let ⟨w, _, hw⟩ := hsurj A; ⟨w, hw⟩, fun f ↦ ?_⟩
  obtain ⟨w, hw, hdw⟩ := hsurj (O.affDerivative f)
  obtain ⟨u, hu⟩ := O.ker_affDerivative_eq_range_autToAff ▸ show f * w⁻¹ ∈ O.affDerivative.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hdw, mul_inv_cancel]
  exact ⟨u, w, hw, by rw [hu, inv_mul_cancel_right]⟩

/-- Coordinatewise translation automorphism `(a, i, j) ↦ (τ a, i, j)`. -/
def subdivideAutPerm (τ : Equiv.Perm Sq) (m : ℕ) : Equiv.Perm (Sq × ZMod m × ZMod m) where
  toFun p := (τ p.1, p.2.1, p.2.2); invFun p := (τ⁻¹ p.1, p.2.1, p.2.2)
  left_inv := fun ⟨a, _, _⟩ ↦ Prod.ext (τ.symm_apply_apply a) rfl
  right_inv := fun ⟨a, _, _⟩ ↦ Prod.ext (τ.apply_symm_apply a) rfl

lemma subdivideAutPerm_def (τ : Equiv.Perm Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    subdivideAutPerm τ m (a, i, j) = (τ a, i, j) := rfl

@[simp, grind =] lemma subdivideAutPerm_apply (τ : Equiv.Perm Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    subdivideAutPerm τ m (a, i, j) = (τ a, i, j) := rfl

@[simp, grind =] lemma subdivideAutPerm_inv_apply (τ : Equiv.Perm Sq) (m : ℕ) (a : Sq)
    (i j : ZMod m) : (subdivideAutPerm τ m)⁻¹ (a, i, j) = (τ⁻¹ a, i, j) := rfl

lemma isTranslationAut_subdivideAutPerm {O : Origami Sq} {τ : Equiv.Perm Sq}
    (hτ : O.IsTranslationAut τ) (m : ℕ) :
    (O.subdivide m).IsTranslationAut (subdivideAutPerm τ m) := by
  rw [isTranslationAut_iff] at hτ ⊢
  refine ⟨fun ⟨a, i, j⟩ ↦ ?_, fun ⟨a, i, j⟩ ↦ ?_⟩
  · by_cases hj : j + 1 = 0 <;> simp [hj, hτ.1]
  · by_cases hi : i + 1 = 0 <;> simp [hi, hτ.2]

/-- Homomorphism `O.autSubgroup →* (O.subdivide m).autSubgroup` sending `τ` to
`subdivideAutPerm τ m`. -/
def subdivideAutHom (O : Origami Sq) (m : ℕ) : O.autSubgroup →* (O.subdivide m).autSubgroup where
  toFun u := ⟨subdivideAutPerm u.1 m, ((O.subdivide m).mem_autSubgroup_iff _).mpr
    (isTranslationAut_subdivideAutPerm ((O.mem_autSubgroup_iff u.1).mp u.2) m)⟩
  map_one' := Subtype.ext (Equiv.ext fun ⟨_, _, _⟩ ↦ rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun ⟨_, _, _⟩ ↦ rfl)

lemma subdivideAutHom_def (O : Origami Sq) (m : ℕ) (u : O.autSubgroup) :
    (O.subdivideAutHom m u : Equiv.Perm (Sq × ZMod m × ZMod m)) = subdivideAutPerm u.1 m := rfl

@[simp, grind =] lemma subdivideAutHom_apply (O : Origami Sq) (m : ℕ) (u : O.autSubgroup)
    (a : Sq) (i j : ZMod m) : (O.subdivideAutHom m u).1 (a, i, j) = (u.1 a, i, j) := rfl

lemma subdivideAutHom_mem_deckSubgroup (O : Origami Sq) (m : ℕ) (u : O.autSubgroup) :
    O.subdivideAutHom m u ∈ (O.subdivide m).deckSubgroup (subdivideProj Sq m) := fun ⟨_, _, _⟩ ↦ rfl

/-- **Normality of subdivided covers**: if `unitProjection O` is normal, then `subdivideProj Sq m`
is also normal. -/
theorem IsNormalCovering.subdivide_unit {O : Origami Sq}
    (hnorm : IsNormalCovering O trivial (unitProjection Sq)) (m : ℕ) :
    IsNormalCovering (O.subdivide m) (torus m) (subdivideProj Sq m) := by
  rw [isNormalCovering_iff] at hnorm ⊢
  refine ⟨O.isCovering_subdivideProj m, fun ⟨a₁, i₁, j₁⟩ ⟨a₂, i₂, j₂⟩ hproj ↦ ?_⟩
  rcases Prod.mk.inj hproj with ⟨rfl, rfl⟩; obtain ⟨δ, -, hδ⟩ := hnorm.2 a₁ a₂ rfl
  exact ⟨O.subdivideAutHom m δ, O.subdivideAutHom_mem_deckSubgroup m δ, Prod.ext hδ rfl⟩

/-- `subdivideAutHom` commutes with `subdivideVertexEmbed` under `affVertexHom`. -/
theorem affVertexHom_autToAff_subdivideAutHom (O : Origami Sq) (m : ℕ) (u : O.autSubgroup)
    (v : O.Vertices) : (O.subdivide m).affVertexHom ((O.subdivide m).autToAff
        (O.subdivideAutHom m u)) (O.subdivideVertexEmbed m v) =
      O.subdivideVertexEmbed m (O.affVertexHom (O.autToAff u) v) := by
  obtain ⟨a, rfl⟩ := O.vertexMk_surjective v
  rw [O.subdivideVertexEmbed_vertexMk, affVertexHom_autToAff_vertexMk,
    affVertexHom_autToAff_vertexMk, O.subdivideVertexEmbed_vertexMk, subdivideAutHom_apply]

/-- `subdivideChainCollapse` intertwines the translation action of `subdivideAutHom`. -/
theorem subdivideChainCollapse_comp_affChainMap_subdivideAutHom (O : Origami Sq) (m : ℕ)
    (R : Type*) [CommRing R] (u : O.autSubgroup) :
    (O.subdivideChainCollapse m R).comp
        ((O.subdivide m).affChainMap R 1 (O.subdivideAutHom m u).1) =
      (O.affChainMap R 1 u.1).comp (O.subdivideChainCollapse m R) := by
  refine Finsupp.lhom_ext' fun ⟨⟨a, i, j⟩, d⟩ ↦ LinearMap.ext fun r ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affChainMap_single, MulAut.one_apply,
      schreierChain_of, Finsupp.smul_single', mul_one, subdivideAutHom_apply,
      subdivideChainCollapse_single_zero, subdivideChainCollapse_single_one]
  · by_cases hj : j = -1 <;> simp [hj]
  · by_cases hi : i = -1 <;> simp [hi]

/-- Homology compatibility of `subdivideHomologyCollapse` with `subdivideAutHom`. -/
theorem subdivideHomologyCollapse_affHomologyRep_subdivideAutHom (O : Origami Sq) (m : ℕ)
    (R : Type*) [CommRing R] (u : O.autSubgroup) (β : (O.subdivide m).Homology1 R) :
    O.subdivideHomologyCollapse m R ((O.subdivide m).affHomologyRep R
        ((O.subdivide m).autToAff (O.subdivideAutHom m u)) β) =
      O.affHomologyRep R (O.autToAff u) (O.subdivideHomologyCollapse m R β) := by
  obtain ⟨z, rfl⟩ := (O.subdivide m).surjective_homologyMk R β
  simp only [autToAff_def, affHomologyRep_affMk_homologyMk, subdivideHomologyCollapse_homologyMk]
  congr 1; ext1; exact LinearMap.congr_fun
    (O.subdivideChainCollapse_comp_affChainMap_subdivideAutHom m R u) z.1

private lemma zmod_val_add_of_ge {m : ℕ} [NeZero m] {x y : ZMod m} (h : ¬ x.val + y.val < m) :
    (x + y).val = x.val + y.val - m := by
  have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
  rw [ZMod.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma zmod_val_sub_of_lt {m : ℕ} [NeZero m] {x y : ZMod m} (h : ¬ y.val ≤ x.val) :
    (x - y).val = m + x.val - y.val := by
  have h1 : (x - y + y).val = x.val := by simp
  have hx := ZMod.val_lt x; have hy := ZMod.val_lt y; have hs := ZMod.val_lt (x - y)
  by_cases hlt : (x - y).val + y.val < m
  · rw [ZMod.val_add, Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [zmod_val_add_of_ge hlt] at h1; omega

private lemma zmod_add_one_eq_zero_iff {m : ℕ} [NeZero m] (x : ZMod m) :
    x + 1 = 0 ↔ x.val + 1 = m := by
  have hx := ZMod.val_lt x
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [Nat.cast_add, ZMod.natCast_zmod_val] using
    (show ((x.val + 1 : ℕ) : ZMod m) = 0 by rw [h, ZMod.natCast_self])⟩
  have hv : (x + 1).val = 0 := by rw [h, ZMod.val_zero]
  by_cases hm1 : m = 1
  · omega
  · rw [ZMod.val_add, ZMod.val_one'' hm1] at hv
    by_cases hlt : x.val + 1 < m <;> [rw [Nat.mod_eq_of_lt hlt] at hv; skip] <;> omega

private lemma zmod_val_add_one_of_ne_zero {m : ℕ} [NeZero m] {x : ZMod m} (hx : x + 1 ≠ 0) :
    (x + 1).val = x.val + 1 := by
  have hlt := ZMod.val_lt x
  have hne : x.val + 1 ≠ m := fun h ↦ hx ((zmod_add_one_eq_zero_iff x).mpr h)
  rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma zmod_val_neg_one {m : ℕ} [NeZero m] : (-1 : ZMod m).val = m - 1 := by
  have h := (zmod_add_one_eq_zero_iff (-1 : ZMod m)).mp (neg_add_cancel 1)
  have := Nat.pos_of_ne_zero (NeZero.ne m); omega

/-- Universal lift permutation of `FreeGroup.cpAutA` to `O.subdivide m`. -/
def subdivideLiftAPerm (O : Origami Sq) (m : ℕ) [NeZero m] (τ : Equiv.Perm Sq) :
    Equiv.Perm (Sq × ZMod m × ZMod m) where
  toFun p := (if p.2.1.val + p.2.2.val < m then τ p.1 else O.σb (τ p.1), p.2.1 + p.2.2, p.2.2)
  invFun p := (if p.2.2.val ≤ p.2.1.val then τ⁻¹ p.1 else τ⁻¹ (O.σb⁻¹ p.1), p.2.1 - p.2.2, p.2.2)
  left_inv := fun ⟨_, i, j⟩ ↦ Prod.ext (by
    have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
    by_cases hlt : i.val + j.val < m
    · simp [hlt, show j.val ≤ (i + j).val by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]; omega]
    · simp [hlt, show ¬ j.val ≤ (i + j).val by rw [zmod_val_add_of_ge hlt]; omega])
    (Prod.ext (add_sub_cancel_right i j) rfl)
  right_inv := fun ⟨_, i, j⟩ ↦ Prod.ext (by
    have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
    by_cases hle : j.val ≤ i.val
    · simp [hle, show (i - j).val + j.val < m by rw [ZMod.val_sub hle]; omega]
    · simp [hle, show ¬ (i - j).val + j.val < m by rw [zmod_val_sub_of_lt hle]; omega])
    (Prod.ext (sub_add_cancel i j) rfl)

lemma subdivideLiftAPerm_def (O : Origami Sq) (m : ℕ) [NeZero m] (τ : Equiv.Perm Sq)
    (a : Sq) (i j : ZMod m) : O.subdivideLiftAPerm m τ (a, i, j) =
      (if i.val + j.val < m then τ a else O.σb (τ a), i + j, j) := rfl

@[simp, grind =] lemma subdivideLiftAPerm_apply (O : Origami Sq) (m : ℕ) [NeZero m]
    (τ : Equiv.Perm Sq) (a : Sq) (i j : ZMod m) : O.subdivideLiftAPerm m τ (a, i, j) =
      (if i.val + j.val < m then τ a else O.σb (τ a), i + j, j) := rfl

@[simp, grind =] lemma subdivideLiftAPerm_inv_apply (O : Origami Sq) (m : ℕ) [NeZero m]
    (τ : Equiv.Perm Sq) (a : Sq) (i j : ZMod m) : (O.subdivideLiftAPerm m τ)⁻¹ (a, i, j) =
      (if j.val ≤ i.val then τ⁻¹ a else τ⁻¹ (O.σb⁻¹ a), i - j, j) := rfl

/-- Universal lift permutation of `FreeGroup.cpAutB` to `O.subdivide m`. -/
def subdivideLiftBPerm (O : Origami Sq) (m : ℕ) [NeZero m] (τ : Equiv.Perm Sq) :
    Equiv.Perm (Sq × ZMod m × ZMod m) where
  toFun p := (if p.2.1.val ≤ p.2.2.val then τ p.1 else O.σa⁻¹ (τ p.1), p.2.1, p.2.2 - p.2.1)
  invFun p := (if p.2.1.val + p.2.2.val < m then τ⁻¹ p.1 else τ⁻¹ (O.σa p.1), p.2.1, p.2.2 + p.2.1)
  left_inv := fun ⟨_, i, j⟩ ↦ Prod.ext (by
    have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
    by_cases hle : i.val ≤ j.val
    · simp [hle, show i.val + (j - i).val < m by rw [ZMod.val_sub hle]; omega]
    · simp [hle, show ¬ i.val + (j - i).val < m by rw [zmod_val_sub_of_lt hle]; omega])
    (Prod.ext rfl (sub_add_cancel j i))
  right_inv := fun ⟨_, i, j⟩ ↦ Prod.ext (by
    have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
    by_cases hlt : i.val + j.val < m
    · simp [hlt, show i.val ≤ (j + i).val by rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]; omega]
    · simp [hlt, show ¬ i.val ≤ (j + i).val by rw [zmod_val_add_of_ge (by omega)]; omega])
    (Prod.ext rfl (add_sub_cancel_right j i))

lemma subdivideLiftBPerm_def (O : Origami Sq) (m : ℕ) [NeZero m] (τ : Equiv.Perm Sq)
    (a : Sq) (i j : ZMod m) : O.subdivideLiftBPerm m τ (a, i, j) =
      (if i.val ≤ j.val then τ a else O.σa⁻¹ (τ a), i, j - i) := rfl

@[simp, grind =] lemma subdivideLiftBPerm_apply (O : Origami Sq) (m : ℕ) [NeZero m]
    (τ : Equiv.Perm Sq) (a : Sq) (i j : ZMod m) : O.subdivideLiftBPerm m τ (a, i, j) =
      (if i.val ≤ j.val then τ a else O.σa⁻¹ (τ a), i, j - i) := rfl

@[simp, grind =] lemma subdivideLiftBPerm_inv_apply (O : Origami Sq) (m : ℕ) [NeZero m]
    (τ : Equiv.Perm Sq) (a : Sq) (i j : ZMod m) : (O.subdivideLiftBPerm m τ)⁻¹ (a, i, j) =
      (if i.val + j.val < m then τ⁻¹ a else τ⁻¹ (O.σa a), i, j + i) := rfl

private lemma zmod_carry_step_eq {α : Type*} {m : ℕ} [NeZero m]
    (x y : ZMod m) (f : α → α) (u : α) (hy : y + 1 ≠ 0) :
    (if x.val + (y + 1).val < m then u else f u) =
      if x + y + 1 = 0 then f (if x.val + y.val < m then u else f u)
      else if x.val + y.val < m then u else f u := by
  have hx := ZMod.val_lt x; have hy' := ZMod.val_lt y; have hyv := zmod_val_add_one_of_ne_zero hy
  have hy_lt : y.val + 1 < m := lt_of_le_of_ne hy' fun h ↦ hy ((zmod_add_one_eq_zero_iff y).mpr h)
  rw [hyv]; by_cases hlt1 : x.val + y.val + 1 < m
  · have hlt0 : x.val + y.val < m := by omega
    rw [ite_eq_left (by omega), ite_eq_right fun h ↦ by
      have h' := (zmod_add_one_eq_zero_iff (x + y)).mp h
      rw [ZMod.val_add, Nat.mod_eq_of_lt hlt0] at h'; omega, ite_eq_left hlt0]
  · by_cases heq : x.val + y.val + 1 = m
    · have hlt0 : x.val + y.val < m := by omega
      rw [ite_eq_right (by omega), ite_eq_left (by
        rw [zmod_add_one_eq_zero_iff, ZMod.val_add, Nat.mod_eq_of_lt hlt0]; exact heq),
        ite_eq_left hlt0]
    · have hnot0 : ¬ x.val + y.val < m := by omega
      rw [ite_eq_right (by omega), ite_eq_right fun h ↦ by
        have h' := (zmod_add_one_eq_zero_iff (x + y)).mp h
        rw [zmod_val_add_of_ge hnot0] at h'; omega, ite_eq_right hnot0]

private lemma zmod_sub_add_one_zero_iff {m : ℕ} [NeZero m] {x y : ZMod m} (hy : y + 1 ≠ 0) :
    y - x + 1 = 0 ↔ y.val + 1 = x.val := by
  have h1 : y + 1 - x = y - x + 1 := by ring
  rw [← h1, sub_eq_zero, ← zmod_val_add_one_of_ne_zero hy]
  exact ⟨congrArg ZMod.val, fun h ↦ ZMod.val_injective m h⟩

private lemma zmod_sub_eq_zero_iff_val {m : ℕ} [NeZero m] (x y : ZMod m) :
    y - x = 0 ↔ x.val = y.val :=
  ⟨fun h ↦ (congrArg ZMod.val (sub_eq_zero.mp h)).symm,
    fun h ↦ by rw [ZMod.val_injective m h.symm, sub_self]⟩

/-- If `(cpAutA, τ)` intertwines $O$, then `(cpAutA, O.subdivideLiftAPerm m τ)` intertwines
`O.subdivide m`. -/
theorem isAffineIntertwining_subdivideLiftAPerm (O : Origami Sq) (m : ℕ) [NeZero m]
    {τ : Equiv.Perm Sq} (hA : O.IsAffineIntertwining FreeGroup.cpAutA τ) :
    (O.subdivide m).IsAffineIntertwining FreeGroup.cpAutA (O.subdivideLiftAPerm m τ) := by
  rw [isAffineIntertwining_iff] at hA ⊢; rcases hA with ⟨hAa, hAb⟩
  simp only [FreeGroup.cpAutA_of_zero, FreeGroup.cpAutA_of_one, map_mul, freeMonodromyHom_of_zero,
    freeMonodromyHom_of_one, Equiv.Perm.mul_apply] at hAa hAb ⊢
  have hm_pos := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨fun ⟨a, i, j⟩ ↦ ?_, fun ⟨a, i, j⟩ ↦ ?_⟩ <;>
    simp only [subdivide_σa_apply, subdivide_σb_apply, subdivideLiftAPerm_apply] <;>
    refine Prod.ext ?_ (Prod.ext (by ring) rfl) <;> have hi := ZMod.val_lt i <;>
    have hj := ZMod.val_lt j
  · by_cases hj1 : j + 1 = 0
    · have hjv := (zmod_add_one_eq_zero_iff j).mp hj1
      have hij : i + j + 1 = i := by rw [add_assoc, hj1, add_zero]
      by_cases hi0 : i = 0
      · subst hi0; simp [hj1, hm_pos, hj, hAa a]
      · have hiv : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 ((ZMod.val_eq_zero i).mp h)
        simp [hj1, show ¬ i.val + j.val < m by omega, hi, hij, hi0, hAa a]
    · simp only [ite_eq_right hj1]; exact zmod_carry_step_eq i j O.σb (τ a) hj1
  · by_cases hi1 : i + 1 = 0
    · have hiv := (zmod_add_one_eq_zero_iff i).mp hi1
      have hij : i + j + 1 = j := by rw [add_right_comm, hi1, zero_add]
      by_cases hj0 : j = 0
      · subst hj0; simp [hi1, hm_pos, hi, hAb a]
      · have hjv : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj0 ((ZMod.val_eq_zero j).mp h)
        simp [hi1, show ¬ i.val + j.val < m by omega, hj, hij, hj0, hAb a]
    · simp only [ite_eq_right hi1, add_comm i.val, add_comm (i + 1).val, add_comm i j]
      exact zmod_carry_step_eq j i O.σb (τ a) hi1

/-- If `(cpAutB, τ)` intertwines $O$, then `(cpAutB, O.subdivideLiftBPerm m τ)` intertwines
`O.subdivide m`. -/
theorem isAffineIntertwining_subdivideLiftBPerm (O : Origami Sq) (m : ℕ) [NeZero m]
    {τ : Equiv.Perm Sq} (hB : O.IsAffineIntertwining FreeGroup.cpAutB τ) :
    (O.subdivide m).IsAffineIntertwining FreeGroup.cpAutB (O.subdivideLiftBPerm m τ) := by
  rw [isAffineIntertwining_iff] at hB ⊢; rcases hB with ⟨hBa, hBb⟩
  simp only [FreeGroup.cpAutB_of_zero, FreeGroup.cpAutB_of_one, map_mul, map_inv,
    freeMonodromyHom_of_zero, freeMonodromyHom_of_one, Equiv.Perm.mul_apply] at hBa hBb ⊢
  refine ⟨fun ⟨a, i, j⟩ ↦ ?_, fun ⟨a, i, j⟩ ↦ ?_⟩ <;>
    simp only [subdivide_σa_apply, subdivide_σb_apply, subdivide_σa_inv_apply,
      subdivideLiftBPerm_apply] <;>
    refine Prod.ext ?_ (Prod.ext rfl (by ring)) <;> have hi := ZMod.val_lt i <;>
    have hj := ZMod.val_lt j
  · by_cases hj1 : j + 1 = 0
    · have hjv := (zmod_add_one_eq_zero_iff j).mp hj1
      by_cases hi0 : i = 0
      · subst hi0; simp [hj1, hBa a]
      · have hji_ne : j - i + 1 ≠ 0 := fun h ↦ hi0 <| by
          have h' : j + 1 - i = 0 := by rw [← h]; ring
          rwa [hj1, zero_sub, neg_eq_zero] at h'
        simp [hj1, hi0, show i.val ≤ j.val by omega, hji_ne, hBa a]
    · have hjv := zmod_val_add_one_of_ne_zero hj1
      have hsub := zmod_sub_add_one_zero_iff (x := i) hj1
      by_cases hlt : i.val ≤ j.val
      · simp [hj1, hlt, hjv, show i.val ≤ j.val + 1 by omega, mt hsub.mp (by omega)]
      · by_cases heq : j.val + 1 = i.val
        · simp [hj1, hlt, hjv, show i.val ≤ j.val + 1 by omega, hsub.mpr heq]
        · simp [hj1, hlt, hjv, show ¬ i.val ≤ j.val + 1 by omega, mt hsub.mp heq]
  · have hje := zmod_sub_eq_zero_iff_val i j
    by_cases hi1 : i + 1 = 0
    · have hiv := (zmod_add_one_eq_zero_iff i).mp hi1
      by_cases heq : i.val = j.val
      · simp [hi1, show i.val ≤ j.val by omega, hje.mpr heq, hBb a]
      · simp [hi1, show ¬ i.val ≤ j.val by omega, mt hje.mp heq, hBb a]
    · have hiv := zmod_val_add_one_of_ne_zero hi1
      by_cases hlt : i.val < j.val
      · simp [hi1, hiv, show i.val ≤ j.val by omega, show i.val + 1 ≤ j.val by omega,
          mt hje.mp (by omega)]
      · by_cases heq : i.val = j.val
        · simp [hi1, hiv, show i.val ≤ j.val by omega, show ¬ i.val + 1 ≤ j.val by omega,
            hje.mpr heq]
        · simp [hi1, hiv, show ¬ i.val ≤ j.val by omega, show ¬ i.val + 1 ≤ j.val by omega,
            mt hje.mp heq]

/-- Vertex-embedding compatibility for `subdivideLiftAPerm`. -/
theorem affVertexHom_subdivideLiftAPerm (O : Origami Sq) (m : ℕ) [NeZero m]
    {τ : Equiv.Perm Sq} (hA : O.IsAffineIntertwining FreeGroup.cpAutA τ) (v : O.Vertices) :
    (O.subdivide m).affVertexHom ((O.subdivide m).affMk ⟨(FreeGroup.cpGenA,
          O.subdivideLiftAPerm m τ), O.isAffineIntertwining_subdivideLiftAPerm m hA⟩)
        (O.subdivideVertexEmbed m v) =
      O.subdivideVertexEmbed m (O.affVertexHom (O.affMk ⟨(FreeGroup.cpGenA, τ), hA⟩) v) := by
  obtain ⟨a, rfl⟩ := O.vertexMk_surjective v
  have hconj : FreeGroup.cpGenA.1 FreeGroup.cornerWordTwo =
      (FreeGroup.of 1)⁻¹ * FreeGroup.cornerWordTwo * ((FreeGroup.of 1)⁻¹)⁻¹ := by
    simp only [FreeGroup.coe_cpGenA, FreeGroup.cornerWordTwo_def, _root_.map_mul, _root_.map_inv,
      FreeGroup.cpAutA_of_zero, FreeGroup.cpAutA_of_one]; group
  rw [O.subdivideVertexEmbed_vertexMk, (O.subdivide m).affVertexHom_affMk_vertexMk _ hconj
    (a, -1, -1), O.affVertexHom_affMk_vertexMk _ hconj a, O.subdivideVertexEmbed_vertexMk]
  simp only [inv_inv, freeMonodromyHom_of_one, subdivideLiftAPerm_apply, subdivide_σb_apply]
  have hm_pos := Nat.pos_of_ne_zero (NeZero.ne m)
  have hcoord : (-1 : ZMod m) + -1 + 1 = -1 := by ring
  congr 1; refine Prod.ext ?_ (Prod.ext hcoord rfl)
  by_cases hm1 : m = 1
  · subst hm1
    rw [ite_eq_left (Subsingleton.elim _ _), ite_eq_left (by simp : (-1 : ZMod 1).val + _ < 1)]
  · have hne : (-1 : ZMod m) + -1 + 1 ≠ 0 := fun h1 ↦ by
      have hv := congrArg ZMod.val (neg_eq_zero.mp (hcoord ▸ h1))
      rw [ZMod.val_one'' hm1, ZMod.val_zero] at hv; omega
    rw [ite_eq_right hne, ite_eq_right (by rw [zmod_val_neg_one]; omega)]

/-- Vertex-embedding compatibility for `subdivideLiftBPerm`. -/
theorem affVertexHom_subdivideLiftBPerm (O : Origami Sq) (m : ℕ) [NeZero m]
    {τ : Equiv.Perm Sq} (hB : O.IsAffineIntertwining FreeGroup.cpAutB τ) (v : O.Vertices) :
    (O.subdivide m).affVertexHom ((O.subdivide m).affMk ⟨(FreeGroup.cpGenB,
          O.subdivideLiftBPerm m τ), O.isAffineIntertwining_subdivideLiftBPerm m hB⟩)
        (O.subdivideVertexEmbed m v) =
      O.subdivideVertexEmbed m (O.affVertexHom (O.affMk ⟨(FreeGroup.cpGenB, τ), hB⟩) v) := by
  obtain ⟨a, rfl⟩ := O.vertexMk_surjective v
  have hconj : FreeGroup.cpGenB.1 FreeGroup.cornerWordTwo =
      FreeGroup.of 0 * FreeGroup.cornerWordTwo * (FreeGroup.of 0)⁻¹ := by
    simp only [FreeGroup.coe_cpGenB, FreeGroup.cornerWordTwo_def, _root_.map_mul, _root_.map_inv,
      FreeGroup.cpAutB_of_zero, FreeGroup.cpAutB_of_one]; group
  rw [O.subdivideVertexEmbed_vertexMk, (O.subdivide m).affVertexHom_affMk_vertexMk _ hconj
    (a, -1, -1), O.affVertexHom_affMk_vertexMk _ hconj a, O.subdivideVertexEmbed_vertexMk]
  simp [map_inv, freeMonodromyHom_of_zero, subdivideLiftBPerm_apply, subdivide_σa_inv_apply]

/-- Exact chain-level identity for `subdivideLiftAPerm`:
$\kappa_m \circ \Phi_{a, \tilde\tau_A} \circ \iota_m = \Phi_{a, \tau}$ on $C_1(O; R)$. -/
theorem subdivideChainCollapse_comp_affChainMap_subdivideLiftAPerm_comp_embed
    (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*) [CommRing R] (τ : Equiv.Perm Sq) :
    (O.subdivideChainCollapse m R).comp
        (((O.subdivide m).affChainMap R FreeGroup.cpAutA (O.subdivideLiftAPerm m τ)).comp
          (O.subdivideChainEmbed m R)) =
      O.affChainMap R FreeGroup.cpAutA τ := by
  refine Finsupp.lhom_ext' fun ⟨a, d⟩ ↦ LinearMap.ext fun r ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, subdivideChainEmbed_single_zero,
      map_sum, affChainMap_single, FreeGroup.cpAutA_of_zero, schreierChain_mul,
      schreierChain_of, freeMonodromyHom_of_one, smul_add, Finsupp.smul_single', mul_one,
      subdivideLiftAPerm_apply, subdivide_σb_apply, map_add, subdivideChainCollapse_single_zero,
      subdivideChainCollapse_single_one]
    trans ∑ j : ZMod m, ((if j = -1 then Finsupp.single (O.σb (τ a), 0) r else 0) +
        if j = -1 then Finsupp.single (τ a, 1) r else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_left (by rw [ZMod.val_zero, zero_add]; exact ZMod.val_lt j :
          ZMod.val (0 : ZMod m) + j.val < m), zero_add]
      by_cases hj : j = -1
      · subst hj; rw [ite_eq_left (neg_add_cancel (1 : ZMod m)), ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right fun h ↦ hj (eq_neg_of_add_eq_zero_left h), ite_eq_right hj,
          ite_eq_right hj, ite_eq_right hj, add_zero]
    · rw [Finset.sum_add_distrib]; simp
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, subdivideChainEmbed_single_one,
      map_sum, affChainMap_single, FreeGroup.cpAutA_of_one, schreierChain_of,
      Finsupp.smul_single', mul_one, subdivideLiftAPerm_apply, subdivideChainCollapse_single_one]
    trans ∑ i : ZMod m, if i = -1 then Finsupp.single (τ a, 1) r else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left (by rw [ZMod.val_zero, add_zero]; exact ZMod.val_lt i :
          i.val + ZMod.val (0 : ZMod m) < m), add_zero]
    · simp

/-- Exact chain-level identity for `subdivideLiftBPerm`:
$\kappa_m \circ \Phi_{b, \tilde\tau_B} \circ \iota_m = \Phi_{b, \tau}$ on $C_1(O; R)$. -/
theorem subdivideChainCollapse_comp_affChainMap_subdivideLiftBPerm_comp_embed
    (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*) [CommRing R] (τ : Equiv.Perm Sq) :
    (O.subdivideChainCollapse m R).comp
        (((O.subdivide m).affChainMap R FreeGroup.cpAutB (O.subdivideLiftBPerm m τ)).comp
          (O.subdivideChainEmbed m R)) =
      O.affChainMap R FreeGroup.cpAutB τ := by
  have hm_pos := Nat.pos_of_ne_zero (NeZero.ne m)
  refine Finsupp.lhom_ext' fun ⟨a, d⟩ ↦ LinearMap.ext fun r ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · simp [Finsupp.lsingle_apply, FreeGroup.cpAutB_of_zero]
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, subdivideChainEmbed_single_one,
      map_sum, affChainMap_single, FreeGroup.cpAutB_of_one, schreierChain_mul,
      schreierChain_inv, schreierChain_of, map_inv, freeMonodromyHom_of_zero,
      subdivideLiftBPerm_apply, subdivide_σa_inv_apply, smul_add, smul_neg,
      Finsupp.smul_single', mul_one, map_add, map_neg, subdivideChainCollapse_single_one,
      subdivideChainCollapse_single_zero]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    trans (∑ i : ZMod m, if i = -1 then Finsupp.single (O.σa⁻¹ (τ a), 1) r else 0) +
        -∑ i : ZMod m, if i = 0 then Finsupp.single (O.σa⁻¹ (τ a), 0) r else 0
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = -1
        · subst hi; by_cases hm1 : m = 1
          · subst hm1; simp [Subsingleton.elim (-1 : ZMod 1) 0]
          · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun h1 ↦ by
              have hv := congrArg ZMod.val (by linear_combination h1 : (1 : ZMod m) = 0)
              rw [ZMod.val_one'' hm1, ZMod.val_zero] at hv; omega),
              ite_eq_right (by rw [zmod_val_neg_one, ZMod.val_zero]; omega)]
        · rw [ite_eq_right hi, ite_eq_right hi]
      · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = 0
        · subst hi; simp
        · rw [ite_eq_right (fun h ↦ hi (neg_eq_zero.mp (by linear_combination h))), ite_eq_right hi]
    · simp

private lemma subdivideHomologyEquiv_affHomologyRep_of_chain [Finite Sq] (O : Origami Sq)
    (hO : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K]
    (φ : FreeGroup.specialAutTwo) (τ : Equiv.Perm Sq) (hτ : O.IsAffineIntertwining φ.1 τ)
    (τ' : Equiv.Perm (Sq × ZMod m × ZMod m)) (hτ' : (O.subdivide m).IsAffineIntertwining φ.1 τ')
    (hchain : (O.subdivideChainCollapse m K).comp
      (((O.subdivide m).affChainMap K φ.1 τ').comp (O.subdivideChainEmbed m K)) =
      O.affChainMap K φ.1 τ) (α : O.Homology1 K) :
    O.subdivideHomologyEquiv hO m K (O.affHomologyRep K (O.affMk ⟨(φ, τ), hτ⟩) α) =
      (O.subdivide m).affHomologyRep K ((O.subdivide m).affMk ⟨(φ, τ'), hτ'⟩)
        (O.subdivideHomologyEquiv hO m K α) := by
  apply (O.subdivideHomologyEquiv hO m K).symm.injective; rw [LinearEquiv.symm_apply_apply]
  obtain ⟨z, rfl⟩ := O.surjective_homologyMk K α
  simp only [subdivideHomologyEquiv_apply, subdivideHomologyEquiv_symm_apply,
    subdivideHomologyEmbed_homologyMk, affHomologyRep_affMk_homologyMk,
    subdivideHomologyCollapse_homologyMk]
  congr 1; ext1; exact (LinearMap.congr_fun hchain z.1).symm

/-- Homology intertwining for `subdivideLiftAPerm` along `O.subdivideHomologyEquiv hO m K`. -/
theorem subdivideHomologyEquiv_affHomologyRep_subdivideLiftAPerm [Finite Sq] (O : Origami Sq)
    (hO : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K]
    {τ : Equiv.Perm Sq} (hA : O.IsAffineIntertwining FreeGroup.cpAutA τ) (α : O.Homology1 K) :
    O.subdivideHomologyEquiv hO m K
        (O.affHomologyRep K (O.affMk ⟨(FreeGroup.cpGenA, τ), hA⟩) α) =
      (O.subdivide m).affHomologyRep K
        ((O.subdivide m).affMk ⟨(FreeGroup.cpGenA, O.subdivideLiftAPerm m τ),
          O.isAffineIntertwining_subdivideLiftAPerm m hA⟩)
        (O.subdivideHomologyEquiv hO m K α) :=
  O.subdivideHomologyEquiv_affHomologyRep_of_chain hO m K FreeGroup.cpGenA τ hA _
    (O.isAffineIntertwining_subdivideLiftAPerm m hA)
    (O.subdivideChainCollapse_comp_affChainMap_subdivideLiftAPerm_comp_embed m K τ) α

/-- Homology intertwining for `subdivideLiftBPerm` along `O.subdivideHomologyEquiv hO m K`. -/
theorem subdivideHomologyEquiv_affHomologyRep_subdivideLiftBPerm [Finite Sq] (O : Origami Sq)
    (hO : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K]
    {τ : Equiv.Perm Sq} (hB : O.IsAffineIntertwining FreeGroup.cpAutB τ) (α : O.Homology1 K) :
    O.subdivideHomologyEquiv hO m K
        (O.affHomologyRep K (O.affMk ⟨(FreeGroup.cpGenB, τ), hB⟩) α) =
      (O.subdivide m).affHomologyRep K
        ((O.subdivide m).affMk ⟨(FreeGroup.cpGenB, O.subdivideLiftBPerm m τ),
          O.isAffineIntertwining_subdivideLiftBPerm m hB⟩)
        (O.subdivideHomologyEquiv hO m K α) :=
  O.subdivideHomologyEquiv_affHomologyRep_of_chain hO m K FreeGroup.cpGenB τ hB _
    (O.isAffineIntertwining_subdivideLiftBPerm m hB)
    (O.subdivideChainCollapse_comp_affChainMap_subdivideLiftBPerm_comp_embed m K τ) α

/-- **Subdivision affine descent back to $O$**: if $O$ is connected and finite, lifts `cpAutA`
and `cpAutB`, and every deck automorphism of `subdivideProj Sq m` lies in
`(O.subdivideAutHom m).range`, then every $g' \in \mathrm{Aff}(O^{(m)})$ descending to a
corner-fixing $h \in \mathrm{Aff}(T_m)$ corresponds to $g \in \mathrm{Aff}(O)$ with matching
derivative, vertex action, and homology action. -/
theorem exists_aff_of_subdivide_aff_of_lifts_cpGenAB [Finite Sq] (O : Origami Sq)
    (hO : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K]
    {τA τB : Equiv.Perm Sq} (hA : O.IsAffineIntertwining FreeGroup.cpAutA τA)
    (hB : O.IsAffineIntertwining FreeGroup.cpAutB τB)
    (hdeck : ∀ δ : (O.subdivide m).autSubgroup,
      δ ∈ (O.subdivide m).deckSubgroup (subdivideProj Sq m) →
      δ ∈ (O.subdivideAutHom m).range)
    {g' : (O.subdivide m).Aff} {h : (torus m).Aff}
    (hd : AffDescendsAlong (O.subdivide m) (torus m) (subdivideProj Sq m) g' h)
    (h0 : (torus m).affVertexHom h ((torusVertexCornerEquiv m).symm 0) =
      (torusVertexCornerEquiv m).symm 0) :
    ∃ g : O.Aff, O.affDerivative g = (O.subdivide m).affDerivative g' ∧
      (∀ v : O.Vertices, (O.subdivide m).affVertexHom g' (O.subdivideVertexEmbed m v) =
        O.subdivideVertexEmbed m (O.affVertexHom g v)) ∧
      (∀ α : O.Homology1 K, O.subdivideHomologyEquiv hO m K (O.affHomologyRep K g α) =
        (O.subdivide m).affHomologyRep K g' (O.subdivideHomologyEquiv hO m K α)) := by
  have hAm := O.isAffineIntertwining_subdivideLiftAPerm m hA
  have hBm := O.isAffineIntertwining_subdivideLiftBPerm m hB
  set fAm : (O.subdivide m).Aff :=
    (O.subdivide m).affMk ⟨(FreeGroup.cpGenA, O.subdivideLiftAPerm m τA), hAm⟩
  set fBm : (O.subdivide m).Aff :=
    (O.subdivide m).affMk ⟨(FreeGroup.cpGenB, O.subdivideLiftBPerm m τB), hBm⟩
  have hconn_m : (O.subdivide m).IsConnected := (O.isConnected_subdivide_iff m).mpr hO
  obtain ⟨-, hdecomp⟩ := (O.subdivide m).aff_eq_autToAff_mul_closure_of_lifts_cpGenAB hAm hBm
  obtain ⟨u', w', hw', rfl⟩ := hdecomp g'
  have hclos : ∀ w ∈ Subgroup.closure ({fAm, fBm} : Set (O.subdivide m).Aff),
      ∃ g : O.Aff, O.affDerivative g = (O.subdivide m).affDerivative w ∧
        (∀ v : O.Vertices, (O.subdivide m).affVertexHom w (O.subdivideVertexEmbed m v) =
          O.subdivideVertexEmbed m (O.affVertexHom g v)) ∧
        (∀ α : O.Homology1 K, O.subdivideHomologyEquiv hO m K (O.affHomologyRep K g α) =
          (O.subdivide m).affHomologyRep K w (O.subdivideHomologyEquiv hO m K α)) := fun w hw ↦ by
    refine Subgroup.closure_induction ?_ ⟨1, by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩ ?_ ?_ hw
    · rintro x (rfl | rfl)
      · exact ⟨_, rfl, O.affVertexHom_subdivideLiftAPerm m hA,
          O.subdivideHomologyEquiv_affHomologyRep_subdivideLiftAPerm hO m K hA⟩
      · exact ⟨_, rfl, O.affVertexHom_subdivideLiftBPerm m hB,
          O.subdivideHomologyEquiv_affHomologyRep_subdivideLiftBPerm hO m K hB⟩
    · rintro _ _ _ _ ⟨g₁, hd₁, hv₁, hh₁⟩ ⟨g₂, hd₂, hv₂, hh₂⟩
      exact ⟨g₁ * g₂, by simp [hd₁, hd₂],
        fun v ↦ by simp [Equiv.Perm.mul_apply, hv₁, hv₂],
        fun α ↦ by simp [mul_apply_eq_comp, hh₁, hh₂]⟩
    · rintro w _ ⟨g, hdw, hvw, hhw⟩
      refine ⟨g⁻¹, by simp [hdw], fun v ↦ ((O.subdivide m).affVertexHom w).injective ?_,
        fun α ↦ ((O.subdivide m).affHomologyRep K w).injective ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
          hvw, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      · rw [(O.subdivide m).affHomologyRep_apply_inv K w, ← hhw, O.affHomologyRep_apply_inv K g]
  obtain ⟨g₀, hdg₀, hvg₀, hhg₀⟩ := hclos w' hw'
  obtain ⟨h_w', hd_w', -⟩ :=
    existsUnique_affDescendsAlong_torus hconn_m m (O.isCovering_subdivideProj m) w'
  obtain ⟨h_u', hd_u', -⟩ := existsUnique_affDescendsAlong_torus hconn_m m
    (O.isCovering_subdivideProj m) ((O.subdivide m).autToAff u')
  obtain ⟨a₀⟩ := hO.nonempty
  have hproj : ∀ v : O.Vertices, (O.isCovering_subdivideProj m).vertexMap
      (O.subdivideVertexEmbed m v) = (torusVertexCornerEquiv m).symm 0 := fun v ↦ by
    obtain ⟨a, rfl⟩ := O.vertexMk_surjective v
    simp [O.subdivideVertexEmbed_vertexMk, (O.isCovering_subdivideProj m).vertexMap_vertexMk,
      subdivideProj_apply, torusVertexCornerEquiv_symm_apply]
  have hw'_corner : (torus m).affVertexHom h_w' ((torusVertexCornerEquiv m).symm 0) =
      (torusVertexCornerEquiv m).symm 0 := by
    have hp := hd_w'.vertexMap_affVertexHom (O.isCovering_subdivideProj m)
      (O.subdivideVertexEmbed m (O.vertexMk a₀))
    rw [hvg₀, hproj, hproj] at hp; exact hp.symm
  have hh_eq : h_u' * h_w' = h := (hd_u'.mul hd_w').unique_of_surjective
    (O.isCovering_subdivideProj m) (@IsCovering.surjective _ _ hconn_m.nonempty _ _ _
      (O.isCovering_subdivideProj m) (isConnected_torus m)) hd
  have hu'_vert : (torus m).affVertexHom h_u' = 1 :=
    torus_affVertexHom_eq_of_mem_Gamma_of_fix_zero m h_u'
      (by have hm := congrArg (fun x ↦ (torus m).affVertexHom x
            ((torusVertexCornerEquiv m).symm 0)) hh_eq
          rwa [map_mul, Equiv.Perm.mul_apply, hw'_corner, h0] at hm)
      (by rw [← hd_u'.affDerivative_eq, affDerivative_autToAff]; exact Subgroup.one_mem _)
  obtain ⟨u, hu⟩ := hdeck u' fun ⟨a, i, j⟩ ↦ vertexMk_torus_injective m <| by
    have hv := hd_u'.vertexMap_affVertexHom (O.isCovering_subdivideProj m)
      ((O.subdivide m).vertexMk (a, i, j))
    simpa [hu'_vert, (O.isCovering_subdivideProj m).vertexMap_vertexMk] using hv
  refine ⟨O.autToAff u * g₀, by simp [hdg₀],
    fun v ↦ by simp [← hu, Equiv.Perm.mul_apply, hvg₀, O.affVertexHom_autToAff_subdivideAutHom m u],
    fun α ↦ ?_⟩
  rw [← hu, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hhg₀]
  apply (O.subdivideHomologyEquiv hO m K).symm.injective
  simp [O.subdivideHomologyCollapse_affHomologyRep_subdivideAutHom m K u]

end SubdivisionAffineLifting

/-! ### 4. $\mathrm{SL}(2, \mathbb{R})$-Orbit Quotient Hodge Bundle and Kontsevich–Zorich Flow -/

section HodgeOrbitBundle

variable {Sq : Type*}

/-- Canonical inclusion homomorphism $\mathrm{SL}_2(\mathbb{Z}) \to^* \mathrm{SL}_2(\mathbb{R})$. -/
def slTwoIntToReal :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

lemma slTwoIntToReal_def : slTwoIntToReal = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) := rfl

@[simp, grind =] lemma slTwoIntToReal_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (i j : Fin 2) : (slTwoIntToReal A : Matrix (Fin 2) (Fin 2) ℝ) i j = (A i j : ℝ) := rfl

/-- Teichmüller geodesic flow matrix $g_t = \mathrm{diag}(e^t, e^{-t}) \in
\mathrm{SL}_2(\mathbb{R})$. -/
noncomputable def teichmullerFlowMatrix (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![Real.exp t, 0], ![0, Real.exp (-t)]],
    by simp [Matrix.det_fin_two_of, ← Real.exp_add]⟩

lemma teichmullerFlowMatrix_def (t : ℝ) : (teichmullerFlowMatrix t : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of ![![Real.exp t, 0], ![0, Real.exp (-t)]] := rfl

@[simp, grind =] lemma teichmullerFlowMatrix_zero : teichmullerFlowMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [teichmullerFlowMatrix_def]

@[simp, grind =] lemma teichmullerFlowMatrix_add (t s : ℝ) :
    teichmullerFlowMatrix (t + s) = teichmullerFlowMatrix t * teichmullerFlowMatrix s := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [teichmullerFlowMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, mul_comm]

/-- Right Veech-subgroup coset equivalence relation on $\mathrm{SL}_2(\mathbb{R})$. -/
def hodgeOrbitBaseRel (O : Origami Sq) (A₁ A₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Prop :=
  ∃ f : O.Aff, A₂ = A₁ * (slTwoIntToReal (O.affDerivative f))⁻¹

lemma hodgeOrbitBaseRel_def (O : Origami Sq) (A₁ A₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    hodgeOrbitBaseRel O A₁ A₂ =
      (∃ f : O.Aff, A₂ = A₁ * (slTwoIntToReal (O.affDerivative f))⁻¹) := rfl

/-- Setoid on $\mathrm{SL}_2(\mathbb{R})$ defining $\mathrm{SL}_2(\mathbb{R}) / \mathrm{SL}(O)$. -/
def hodgeOrbitBaseSetoid (O : Origami Sq) : Setoid (Matrix.SpecialLinearGroup (Fin 2) ℝ) where
  r := hodgeOrbitBaseRel O
  iseqv := ⟨fun _ ↦ ⟨1, by simp⟩,
    fun ⟨f, hf⟩ ↦ ⟨f⁻¹, by simp [hf]⟩,
    fun ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ ↦ ⟨f₂ * f₁, by simp [h₂, h₁, mul_assoc]⟩⟩

/-- The $\mathrm{SL}_2(\mathbb{R})$-orbit base $\mathrm{SL}_2(\mathbb{R}) / \mathrm{SL}(O)$. -/
def HodgeOrbitBase (O : Origami Sq) : Type _ := Quotient (hodgeOrbitBaseSetoid O)

/-- Quotient projection $\mathrm{SL}_2(\mathbb{R}) \to \mathrm{HodgeOrbitBase}\; O$. -/
def hodgeOrbitBaseMk (O : Origami Sq) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    HodgeOrbitBase O := Quotient.mk (hodgeOrbitBaseSetoid O) A

@[simp, grind =] lemma hodgeOrbitBaseMk_eq_iff (O : Origami Sq)
    (A₁ A₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    hodgeOrbitBaseMk O A₁ = hodgeOrbitBaseMk O A₂ ↔
      ∃ f : O.Aff, A₂ = A₁ * (slTwoIntToReal (O.affDerivative f))⁻¹ := Quotient.eq

/-- Left $\mathrm{SL}_2(\mathbb{R})$-action on `HodgeOrbitBase O`. -/
instance hodgeOrbitBaseMulAction (O : Origami Sq) :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℝ) (HodgeOrbitBase O) where
  smul B x := Quotient.liftOn x (fun A ↦ hodgeOrbitBaseMk O (B * A)) fun _ _ ⟨f, hf⟩ ↦
    (hodgeOrbitBaseMk_eq_iff O _ _).mpr ⟨f, by rw [hf, mul_assoc]⟩
  one_smul x := Quotient.inductionOn x fun A ↦ congrArg (hodgeOrbitBaseMk O) (one_mul A)
  mul_smul B₁ B₂ x := Quotient.inductionOn x fun A ↦
    congrArg (hodgeOrbitBaseMk O) (mul_assoc B₁ B₂ A)

@[simp, grind =] lemma smul_hodgeOrbitBaseMk (O : Origami Sq)
    (B A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    B • hodgeOrbitBaseMk O A = hodgeOrbitBaseMk O (B * A) := rfl

/-- Total-space `O.Aff` quotient relation on
$\mathrm{SL}_2(\mathbb{R}) \times H_1(O; \mathbb{R})$. -/
def hodgeOrbitRel (O : Origami Sq)
    (p₁ p₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ × O.Homology1 ℝ) : Prop :=
  ∃ f : O.Aff, p₂.1 = p₁.1 * (slTwoIntToReal (O.affDerivative f))⁻¹ ∧
    p₂.2 = O.affHomologyRep ℝ f p₁.2

lemma hodgeOrbitRel_def (O : Origami Sq)
    (p₁ p₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ × O.Homology1 ℝ) :
    hodgeOrbitRel O p₁ p₂ = (∃ f : O.Aff, p₂.1 = p₁.1 * (slTwoIntToReal (O.affDerivative f))⁻¹ ∧
      p₂.2 = O.affHomologyRep ℝ f p₁.2) := rfl

/-- Setoid defining the quotient Hodge bundle over $\mathrm{SL}_2(\mathbb{R}) / \mathrm{SL}(O)$. -/
def hodgeOrbitSetoid (O : Origami Sq) :
    Setoid (Matrix.SpecialLinearGroup (Fin 2) ℝ × O.Homology1 ℝ) where
  r := hodgeOrbitRel O
  iseqv := ⟨fun _ ↦ ⟨1, by simp, by simp⟩,
    fun ⟨f, hA, hv⟩ ↦ ⟨f⁻¹, by simp [hA], by rw [hv, O.affHomologyRep_inv_apply]⟩,
    fun ⟨f₁, hA₁, hv₁⟩ ⟨f₂, hA₂, hv₂⟩ ↦ ⟨f₂ * f₁, by simp [hA₂, hA₁, mul_assoc],
      by rw [hv₂, hv₁, map_mul, mul_apply_eq_comp]⟩⟩

/-- Total space $(\mathrm{SL}_2(\mathbb{R}) \times H_1(O; \mathbb{R})) / \mathrm{Aff}(O)$. -/
def HodgeOrbitBundle (O : Origami Sq) : Type _ := Quotient (hodgeOrbitSetoid O)

/-- Quotient constructor $\mathrm{SL}_2(\mathbb{R}) \times H_1(O; \mathbb{R}) \to
\mathrm{HodgeOrbitBundle}\; O$. -/
def hodgeOrbitMk (O : Origami Sq) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v : O.Homology1 ℝ) : HodgeOrbitBundle O := Quotient.mk (hodgeOrbitSetoid O) (A, v)

@[simp, grind =] lemma hodgeOrbitMk_eq_iff (O : Origami Sq)
    (A₁ A₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v₁ v₂ : O.Homology1 ℝ) :
    hodgeOrbitMk O A₁ v₁ = hodgeOrbitMk O A₂ v₂ ↔
      ∃ f : O.Aff, A₂ = A₁ * (slTwoIntToReal (O.affDerivative f))⁻¹ ∧
        v₂ = O.affHomologyRep ℝ f v₁ := Quotient.eq

/-- Canonical bundle projection `HodgeOrbitBundle O → HodgeOrbitBase O`. -/
def hodgeOrbitProj (O : Origami Sq) (x : HodgeOrbitBundle O) : HodgeOrbitBase O :=
  Quotient.liftOn x (fun p ↦ hodgeOrbitBaseMk O p.1) fun _ _ ⟨f, hA, _⟩ ↦
    (hodgeOrbitBaseMk_eq_iff O _ _).mpr ⟨f, hA⟩

@[simp, grind =] lemma hodgeOrbitProj_mk (O : Origami Sq) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v : O.Homology1 ℝ) : hodgeOrbitProj O (hodgeOrbitMk O A v) = hodgeOrbitBaseMk O A := rfl

/-- Left $\mathrm{SL}_2(\mathbb{R})$-action on `HodgeOrbitBundle O`. -/
instance hodgeOrbitBundleMulAction (O : Origami Sq) :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℝ) (HodgeOrbitBundle O) where
  smul B x := Quotient.liftOn x (fun p ↦ hodgeOrbitMk O (B * p.1) p.2) fun _ _ ⟨f, hA, hv⟩ ↦
    (hodgeOrbitMk_eq_iff O _ _ _ _).mpr ⟨f, by rw [hA, mul_assoc], hv⟩
  one_smul x := Quotient.inductionOn x fun ⟨A, v⟩ ↦
    congrArg (fun M ↦ hodgeOrbitMk O M v) (one_mul A)
  mul_smul B₁ B₂ x := Quotient.inductionOn x fun ⟨A, v⟩ ↦
    congrArg (fun M ↦ hodgeOrbitMk O M v) (mul_assoc B₁ B₂ A)

@[simp, grind =] lemma smul_hodgeOrbitMk (O : Origami Sq)
    (B A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : O.Homology1 ℝ) :
    B • hodgeOrbitMk O A v = hodgeOrbitMk O (B * A) v := rfl

@[simp, grind =] lemma hodgeOrbitProj_smul (O : Origami Sq)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : HodgeOrbitBundle O) :
    hodgeOrbitProj O (B • x) = B • hodgeOrbitProj O x := Quotient.inductionOn x fun ⟨_, _⟩ ↦ rfl

/-- Kontsevich–Zorich geodesic flow `kzFlow O t x = teichmullerFlowMatrix t • x`. -/
noncomputable def kzFlow (O : Origami Sq) (t : ℝ) (x : HodgeOrbitBundle O) : HodgeOrbitBundle O :=
  teichmullerFlowMatrix t • x

lemma kzFlow_def (O : Origami Sq) (t : ℝ) (x : HodgeOrbitBundle O) :
    kzFlow O t x = teichmullerFlowMatrix t • x := rfl

@[simp, grind =] lemma kzFlow_add (O : Origami Sq) (t s : ℝ) (x : HodgeOrbitBundle O) :
    kzFlow O (t + s) x = kzFlow O t (kzFlow O s x) := by
  rw [kzFlow_def, kzFlow_def, kzFlow_def, teichmullerFlowMatrix_add, mul_smul]

@[simp, grind =] lemma kzFlow_zero (O : Origami Sq) (x : HodgeOrbitBundle O) :
    kzFlow O 0 x = x := by rw [kzFlow_def, teichmullerFlowMatrix_zero, one_smul]

/-- Subset of `HodgeOrbitBundle O` cut out by an `O.Aff`-invariant subspace
$E \le H_1(O; \mathbb{R})$. -/
def hodgeOrbitSubbundle (O : Origami Sq) (E : Submodule ℝ (O.Homology1 ℝ)) :
    Set (HodgeOrbitBundle O) :=
  {x | ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∃ v ∈ E, x = hodgeOrbitMk O A v}

lemma hodgeOrbitSubbundle_def (O : Origami Sq) (E : Submodule ℝ (O.Homology1 ℝ)) :
    hodgeOrbitSubbundle O E =
      {x | ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∃ v ∈ E, x = hodgeOrbitMk O A v} := rfl

/-- Saturation criterion: when $E$ is `O.Aff`-invariant,
`hodgeOrbitMk O A v ∈ hodgeOrbitSubbundle O E ↔ v ∈ E`. -/
@[grind =] theorem mem_hodgeOrbitSubbundle_mk_iff (O : Origami Sq) {E : Submodule ℝ (O.Homology1 ℝ)}
    (hE : ∀ f : O.Aff, E.map (O.affHomologyRep ℝ f).toLinearMap = E)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : O.Homology1 ℝ) :
    hodgeOrbitMk O A v ∈ hodgeOrbitSubbundle O E ↔ v ∈ E := by
  refine ⟨fun ⟨A', v', hv', hEq⟩ ↦ ?_, fun hv ↦ ⟨A, v, hv, rfl⟩⟩
  obtain ⟨f, -, rfl⟩ := (hodgeOrbitMk_eq_iff O A' A v' v).mp hEq.symm
  rw [← hE f]; exact ⟨v', hv', rfl⟩

/-- $\mathrm{SL}_2(\mathbb{R})$-invariance of `hodgeOrbitSubbundle O E`. -/
theorem smul_mem_hodgeOrbitSubbundle (O : Origami Sq) (E : Submodule ℝ (O.Homology1 ℝ))
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) {x : HodgeOrbitBundle O}
    (hx : x ∈ hodgeOrbitSubbundle O E) : B • x ∈ hodgeOrbitSubbundle O E :=
  let ⟨A, v, hv, h⟩ := hx; h ▸ ⟨B * A, v, hv, rfl⟩

/-- Kontsevich–Zorich flow invariance of `hodgeOrbitSubbundle O E`. -/
theorem kzFlow_mem_hodgeOrbitSubbundle (O : Origami Sq) (E : Submodule ℝ (O.Homology1 ℝ))
    (t : ℝ) {x : HodgeOrbitBundle O} (hx : x ∈ hodgeOrbitSubbundle O E) :
    kzFlow O t x ∈ hodgeOrbitSubbundle O E := smul_mem_hodgeOrbitSubbundle O E _ hx

/-- Constant-fiber lift of $E \le H_1(O; \mathbb{R})$ over $\mathrm{SL}_2(\mathbb{R})$ as an
equivariant fiber family (`Bundle.IsEquivariantFiberFamily`). -/
theorem isEquivariantFiberFamily_hodgeOrbitConst (O : Origami Sq)
    (E : Submodule ℝ (O.Homology1 ℝ)) :
    let _ : DistribMulAction (Matrix.SpecialLinearGroup (Fin 2) ℝ) (O.Homology1 ℝ) :=
      { smul := fun _ v ↦ v, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
        smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
    Bundle.IsEquivariantFiberFamily (Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (Function.const (Matrix.SpecialLinearGroup (Fin 2) ℝ) E) := fun _ _ _ hv ↦ hv

/-- Whitney-sum relation on $\mathrm{SL}_2(\mathbb{R}) \times H_1(O; \mathbb{R}) \times
H_1(O; \mathbb{R})$. -/
def hodgeOrbitPairRel (O : Origami Sq)
    (p₁ p₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ × O.Homology1 ℝ × O.Homology1 ℝ) : Prop :=
  ∃ f : O.Aff, p₂.1 = p₁.1 * (slTwoIntToReal (O.affDerivative f))⁻¹ ∧
    p₂.2.1 = O.affHomologyRep ℝ f p₁.2.1 ∧ p₂.2.2 = O.affHomologyRep ℝ f p₁.2.2

lemma hodgeOrbitPairRel_def (O : Origami Sq)
    (p₁ p₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ × O.Homology1 ℝ × O.Homology1 ℝ) :
    hodgeOrbitPairRel O p₁ p₂ =
      (∃ f : O.Aff, p₂.1 = p₁.1 * (slTwoIntToReal (O.affDerivative f))⁻¹ ∧
        p₂.2.1 = O.affHomologyRep ℝ f p₁.2.1 ∧ p₂.2.2 = O.affHomologyRep ℝ f p₁.2.2) := rfl

/-- Setoid for the Whitney-sum quotient bundle `HodgeOrbitPairBundle O`. -/
def hodgeOrbitPairSetoid (O : Origami Sq) :
    Setoid (Matrix.SpecialLinearGroup (Fin 2) ℝ × O.Homology1 ℝ × O.Homology1 ℝ) where
  r := hodgeOrbitPairRel O
  iseqv := ⟨fun _ ↦ ⟨1, by simp, by simp, by simp⟩,
    fun ⟨f, hA, hv₁, hv₂⟩ ↦ ⟨f⁻¹, by simp [hA],
      by rw [hv₁, O.affHomologyRep_inv_apply], by rw [hv₂, O.affHomologyRep_inv_apply]⟩,
    fun ⟨f₁, hA₁, hv₁, hw₁⟩ ⟨f₂, hA₂, hv₂, hw₂⟩ ↦ ⟨f₂ * f₁, by simp [hA₂, hA₁, mul_assoc],
      by rw [hv₂, hv₁, map_mul, mul_apply_eq_comp], by rw [hw₂, hw₁, map_mul, mul_apply_eq_comp]⟩⟩

/-- Whitney-sum quotient bundle parametrizing same-fiber pairs in `HodgeOrbitBundle O`. -/
def HodgeOrbitPairBundle (O : Origami Sq) : Type _ := Quotient (hodgeOrbitPairSetoid O)

/-- Quotient constructor for `HodgeOrbitPairBundle O`. -/
def hodgeOrbitPairMk (O : Origami Sq) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v₁ v₂ : O.Homology1 ℝ) : HodgeOrbitPairBundle O :=
  Quotient.mk (hodgeOrbitPairSetoid O) (A, v₁, v₂)

/-- Left $\mathrm{SL}_2(\mathbb{R})$-action on `HodgeOrbitPairBundle O`. -/
instance hodgeOrbitPairBundleMulAction (O : Origami Sq) :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℝ) (HodgeOrbitPairBundle O) where
  smul B x := Quotient.liftOn x (fun p ↦ hodgeOrbitPairMk O (B * p.1) p.2.1 p.2.2)
    fun _ _ ⟨f, hA, hv₁, hv₂⟩ ↦ Quotient.sound ⟨f, by rw [hA, mul_assoc], hv₁, hv₂⟩
  one_smul x := Quotient.inductionOn x fun ⟨A, v₁, v₂⟩ ↦
    congrArg (fun M ↦ hodgeOrbitPairMk O M v₁ v₂) (one_mul A)
  mul_smul B₁ B₂ x := Quotient.inductionOn x fun ⟨A, v₁, v₂⟩ ↦
    congrArg (fun M ↦ hodgeOrbitPairMk O M v₁ v₂) (mul_assoc B₁ B₂ A)

/-- Well-defined fiberwise symplectic form on `HodgeOrbitPairBundle O`, descending from
`O.intersectionForm ℝ` by `intersectionForm_affHomologyRep`. -/
noncomputable def hodgeOrbitSymplecticForm (O : Origami Sq) (x : HodgeOrbitPairBundle O) : ℝ :=
  Quotient.liftOn x (fun p ↦ O.intersectionForm ℝ p.2.1 p.2.2) fun _ _ ⟨f, _, hv₁, hv₂⟩ ↦ by
    rw [hv₁, hv₂, O.intersectionForm_affHomologyRep ℝ f]

@[simp, grind =] lemma hodgeOrbitSymplecticForm_mk (O : Origami Sq)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v₁ v₂ : O.Homology1 ℝ) :
    hodgeOrbitSymplecticForm O (hodgeOrbitPairMk O A v₁ v₂) = O.intersectionForm ℝ v₁ v₂ := rfl

/-- $\mathrm{SL}_2(\mathbb{R})$-invariance of `hodgeOrbitSymplecticForm O`. -/
@[simp, grind =] theorem hodgeOrbitSymplecticForm_smul (O : Origami Sq)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : HodgeOrbitPairBundle O) :
    hodgeOrbitSymplecticForm O (B • x) = hodgeOrbitSymplecticForm O x :=
  Quotient.inductionOn x fun ⟨_, _, _⟩ ↦ rfl

/-- If $E \le H_1(O; \mathbb{R})$ is $\omega_O$-isotropic, then `hodgeOrbitSubbundle O E` is
fiberwise isotropic for `hodgeOrbitSymplecticForm O`. -/
theorem hodgeOrbitSymplecticForm_eq_zero_of_isotropic (O : Origami Sq)
    {E : Submodule ℝ (O.Homology1 ℝ)}
    (hiso : ∀ x ∈ E, ∀ y ∈ E, O.intersectionForm ℝ x y = 0)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) {v₁ v₂ : O.Homology1 ℝ}
    (hv₁ : v₁ ∈ E) (hv₂ : v₂ ∈ E) :
    hodgeOrbitSymplecticForm O (hodgeOrbitPairMk O A v₁ v₂) = 0 := hiso v₁ hv₁ v₂ hv₂

/-- **$\mathrm{SL}(2, \mathbb{R})$-invariant isotropic Hodge subbundles**: wraps
`IsCovering.exists_affInvariant_isotropic_subspace` over $\mathbb{R}$ to produce a rank-$r$
`O_X.Aff`-invariant isotropic subspace $E \le p^*(H_1^{(0)}(O_M; \mathbb{R}))$ whose quotient
bundle `hodgeOrbitSubbundle O_X E` is $\mathrm{SL}_2(\mathbb{R})$-invariant, KZ-flow-invariant,
and fiberwise isotropic. -/
theorem IsCovering.exists_sl2R_invariant_isotropic_hodgeSubbundle
    {Sq_X Sq_M : Type*} [Finite Sq_X] [Fintype Sq_M] [Nonempty Sq_X]
    {O_X : Origami Sq_X} {O_M : Origami Sq_M} {p : Sq_X → Sq_M}
    (hp : IsCovering O_X O_M p) (hM : O_M.IsConnected) (Γ : Subgroup O_M.Aff)
    (hdesc : ∀ f : O_X.Aff, ∃ g ∈ Γ, AffDescendsAlong O_X O_M p f g)
    (hact : ∀ g ∈ Γ,
      (∀ β ∈ O_M.zeroHolonomySubmodule ℝ, O_M.affHomologyRep ℝ g β = β) ∨
        (∀ β ∈ O_M.zeroHolonomySubmodule ℝ, O_M.affHomologyRep ℝ g β = -β))
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ O_M.genus - 1) :
    ∃ E : Submodule ℝ (O_X.Homology1 ℝ),
      E ≠ ⊥ ∧ E ≤ hp.liftedZeroHolonomySubmodule ℝ ∧ Module.finrank ℝ E = r ∧
      (∀ f : O_X.Aff, E.map (O_X.affHomologyRep ℝ f).toLinearMap = E) ∧
      (∀ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) {x : HodgeOrbitBundle O_X},
        x ∈ hodgeOrbitSubbundle O_X E → B • x ∈ hodgeOrbitSubbundle O_X E) ∧
      (∀ (t : ℝ) {x : HodgeOrbitBundle O_X},
        x ∈ hodgeOrbitSubbundle O_X E → kzFlow O_X t x ∈ hodgeOrbitSubbundle O_X E) ∧
      (∀ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) {v₁ v₂ : O_X.Homology1 ℝ},
        v₁ ∈ E → v₂ ∈ E →
          hodgeOrbitSymplecticForm O_X (hodgeOrbitPairMk O_X A v₁ v₂) = 0) := by
  obtain ⟨E, hne, hle, hdim, hinv, hiso, -⟩ :=
    hp.exists_affInvariant_isotropic_subspace hM ℝ Γ hdesc hact hr₁ hr₂
  exact ⟨E, hne, hle, hdim, hinv, fun B _ hx ↦ smul_mem_hodgeOrbitSubbundle O_X E B hx,
    fun t _ hx ↦ kzFlow_mem_hodgeOrbitSubbundle O_X E t hx,
    fun A _ _ hv₁ hv₂ ↦ hodgeOrbitSymplecticForm_eq_zero_of_isotropic O_X hiso A hv₁ hv₂⟩

/-! ### 5. Non-Vacuity Witnesses -/

/-- Positive and negative ramification-data witness on a nontrivial double slit cover of `torus 2`:
ramification data over `(0, 0)` differs from the unramified `{1, 1}` over `(0, 1)`. -/
theorem exists_nontrivial_ramificationData_witness :
    ∃ (Sq₁ Sq₂ : Type) (_ : Fintype Sq₁) (_ : Fintype Sq₂),
      Nontrivial Sq₁ ∧ Nontrivial Sq₂ ∧
      ∃ (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂) (hp : IsCovering O₁ O₂ p)
        (v₁ v₂ : O₂.Vertices), hp.ramificationData v₁ ≠ hp.ramificationData v₂ ∧
          hp.ramificationData v₂ = Multiset.replicate 2 1 := by
  let α₁ : ZMod 2 × ZMod 2 → Equiv.Perm (Fin 2) := fun p ↦ if p = (0, 0) then Equiv.swap 0 1 else 1
  let β₁ : ZMod 2 × ZMod 2 → Equiv.Perm (Fin 2) := Function.const _ 1
  let hp := (torus 2).isCovering_slitProj α₁ β₁
  have hram1 : hp.ramificationData ((torus 2).vertexMk (0, 1)) = Multiset.replicate 2 1 := by
    simpa using (torus 2).ramificationData_slitProj_of_vertexHolonomy_eq_one α₁ β₁
      (by rw [vertexHolonomy_torus]; ext k; fin_cases k <;> decide)
  refine ⟨(ZMod 2 × ZMod 2) × Fin 2, ZMod 2 × ZMod 2, inferInstance, inferInstance,
    inferInstance, inferInstance, (torus 2).slitCover α₁ β₁, torus 2,
    slitProj (ZMod 2 × ZMod 2) (Fin 2), hp,
    (torus 2).vertexMk (0, 0), (torus 2).vertexMk (0, 1), ?_, hram1⟩
  intro hEq; rw [hram1] at hEq
  have hmem : 2 ∈ hp.ramificationData ((torus 2).vertexMk (0, 0)) := by
    classical
    let _ : Fintype ((torus 2).slitCover α₁ β₁).Vertices := Fintype.ofFinite _
    rw [hp.ramificationData_def, Multiset.mem_map]
    refine ⟨((torus 2).slitCover α₁ β₁).vertexMk ((0, 0), 0), by simp, ?_⟩
    rw [(torus 2).vertexBranchingIndex_slitProj_vertexMk α₁ β₁ (0, 0) 0,
      show (torus 2).vertexHolonomy α₁ β₁ (0, 0) = Equiv.swap 0 1 from by
        rw [vertexHolonomy_torus]; ext k; fin_cases k <;> decide]
    have hdvd : Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 0 ∣ 2 := by
      rw [← Int.natCast_dvd_natCast, (Equiv.swap (0 : Fin 2) 1).minimalPeriod_dvd_iff_zpow_eq]
      decide
    have hpos : 0 < Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 0 := by
      rw [← Equiv.Perm.orbitMinPeriod_mkOrbitQuotient]
      exact (Equiv.swap (0 : Fin 2) 1).orbitMinPeriod_pos_of_finite _
    have hne1 : Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 0 ≠ 1 := fun h1 ↦ by
      have hm := (Equiv.swap (0 : Fin 2) 1).pow_minimalPeriod 0
      rw [h1, pow_one] at hm; exact absurd hm (by decide)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  rw [hEq, Multiset.mem_replicate] at hmem; exact absurd hmem.2 (by decide)

/-- Active non-vacuity witness for `hodgeOrbitSymplecticForm` and `kzFlow` on `torus 2`. -/
theorem exists_nontrivial_hodgeOrbitSymplectic_witness :
    ∃ (v₁ v₂ : (torus 2).Homology1 ℝ) (t : ℝ),
      hodgeOrbitSymplecticForm (torus 2) (hodgeOrbitPairMk (torus 2) 1 v₁ v₂) ≠ 0 ∧
      hodgeOrbitSymplecticForm (torus 2)
          (teichmullerFlowMatrix t • hodgeOrbitPairMk (torus 2) 1 v₁ v₂) =
        hodgeOrbitSymplecticForm (torus 2) (hodgeOrbitPairMk (torus 2) 1 v₁ v₂) := by
  let hp := isCovering_unitProjection (torus 2)
  let e₀ : (torus 2).Homology1 ℝ := hp.homologyPullback ℝ ((homology1TrivialEquiv ℝ).symm ![1, 0])
  let e₁ : (torus 2).Homology1 ℝ := hp.homologyPullback ℝ ((homology1TrivialEquiv ℝ).symm ![0, 1])
  refine ⟨e₀, e₁, 1, ?_, hodgeOrbitSymplecticForm_smul (torus 2) (teichmullerFlowMatrix 1)
    (hodgeOrbitPairMk (torus 2) 1 e₀ e₁)⟩
  rw [hodgeOrbitSymplecticForm_mk,
    hp.intersectionForm_pullback_pullback isConnected_trivial () ℝ, intersectionForm_trivial,
    show Fintype.card {s : ZMod 2 × ZMod 2 // unitProjection _ s = ()} = 4 by decide,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; norm_num

end HodgeOrbitBundle

end Origami

end Dynamics
