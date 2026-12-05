module

public import PaperLib.GroupTheory.AsymptoticRigidity.FreeCayleyGeometry
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.Discrete

/-!
# Local Alternating Tree Automorphism Group (`TreeLocalGroup`)

Foundations (under standard Lean axioms) for the universal Burger--Mozes group `AltTreeGroup X` (the
parity-preserving
automorphisms of `freeCayleyTree X` whose local permutations under the legal edge-coloring
`freeCayleyColor X` all lie in `alternatingGroup (X × Bool)`).

## Main declarations

- `Group.BurgerMozes.AltTreeGroup`: parity-preserving alternating local-action tree automorphism
  group with its pointwise-convergence locally compact second-countable Hausdorff group topology.
- `Group.BurgerMozes.AltTreeGroup.ballStab`: compact open `r`-ball stabilizer neighborhood basis.
- `Group.BurgerMozes.AltTreeGroup.ofLocalPerms`, `Group.BurgerMozes.AltTreeGroup.branchShift`,
  `Group.BurgerMozes.AltTreeGroup.rootShift`, `Group.BurgerMozes.AltTreeGroup.evenTrans`,
  `Group.BurgerMozes.AltTreeGroup.conjLeftTrans`: explicit local-permutation constructors and
  vertex-transitive normalizer automorphisms.
- `Group.BurgerMozes.AltTreeGroup.branchStab` and Higman's double-commutator identity.
-/

@[expose] public section

open SimpleGraph Topology Filter
open scoped commutatorElement

namespace Group.BurgerMozes

/-! ### 1. The Local Alternating Tree Automorphism Group `AltTreeGroup X` -/

section AltTreeGroupCore

/-- The universal Burger--Mozes group `U(A_{2|X|})⁺` on `freeCayleyTree X`: parity-preserving tree
automorphisms whose local permutation at every vertex under `freeCayleyColor X` lies in
`alternatingGroup (X × Bool)`. -/
structure AltTreeGroup (X : Type*) [Fintype X] [DecidableEq X] where
  /-- Underlying automorphism of `freeCayleyTree X`. -/
  toIso : freeCayleyTree X ≃g freeCayleyTree X
  /-- Preserves vertex parity (equivalently acts without edge inversions and preserves the
  bipartition). -/
  preserves_parity : ∀ u : FreeGroup X, freeGroupParity X (toIso u) = freeGroupParity X u
  /-- Local permutation at every vertex belongs to `alternatingGroup (X × Bool)`. -/
  localPerm_mem : ∀ u : FreeGroup X,
    localPerm (freeCayleyColor X) toIso u ∈ alternatingGroup (X × Bool)

namespace AltTreeGroup

private lemma localPerm_iso_inv {X : Type*}
    (g : freeCayleyTree X ≃g freeCayleyTree X) (u : FreeGroup X) :
    localPerm (freeCayleyColor X) g⁻¹ u = (localPerm (freeCayleyColor X) g (g⁻¹ u))⁻¹ := by
  have h := localPerm_mul (freeCayleyColor X) g g⁻¹ u
  rw [mul_inv_cancel, localPerm_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

section AltTreeGroupBasic

variable {X : Type*} [Fintype X] [DecidableEq X]

instance : CoeFun (AltTreeGroup X) (fun _ ↦ FreeGroup X → FreeGroup X) where
  coe g := g.toIso

@[ext] lemma ext {g₁ g₂ : AltTreeGroup X} (h : ∀ u, g₁ u = g₂ u) : g₁ = g₂ := by
  cases g₁
  cases g₂
  congr 1
  exact RelIso.ext h

lemma toIso_injective : Function.Injective (toIso (X := X)) := by
  intro g₁ g₂ h
  exact ext fun u ↦ congrArg (fun f : freeCayleyTree X ≃g freeCayleyTree X ↦ f u) h

instance : Group (AltTreeGroup X) where
  one :=
    { toIso := 1
      preserves_parity := fun _ ↦ rfl
      localPerm_mem := fun u ↦ by rw [localPerm_one]; exact one_mem _ }
  mul g₁ g₂ :=
    { toIso := g₁.toIso * g₂.toIso
      preserves_parity := fun u ↦ (g₁.preserves_parity (g₂ u)).trans (g₂.preserves_parity u)
      localPerm_mem := fun u ↦ by
        rw [localPerm_mul]
        exact mul_mem (g₁.localPerm_mem (g₂ u)) (g₂.localPerm_mem u) }
  inv g :=
    { toIso := g.toIso⁻¹
      preserves_parity := fun u ↦ by
        have h := g.preserves_parity (g.toIso⁻¹ u)
        simpa using h.symm
      localPerm_mem := fun u ↦ by
        rw [localPerm_iso_inv]
        exact inv_mem (g.localPerm_mem _) }
  mul_assoc a b c := toIso_injective (mul_assoc a.toIso b.toIso c.toIso)
  one_mul a := toIso_injective (one_mul a.toIso)
  mul_one a := toIso_injective (mul_one a.toIso)
  inv_mul_cancel a := toIso_injective (inv_mul_cancel a.toIso)

@[simp] lemma toIso_one : (1 : AltTreeGroup X).toIso = 1 := rfl

@[simp] lemma toIso_mul (g₁ g₂ : AltTreeGroup X) :
    (g₁ * g₂).toIso = g₁.toIso * g₂.toIso := rfl

@[simp] lemma toIso_inv (g : AltTreeGroup X) : g⁻¹.toIso = g.toIso⁻¹ := rfl

@[simp] lemma one_apply (u : FreeGroup X) : (1 : AltTreeGroup X) u = u := rfl

@[simp] lemma mul_apply (g₁ g₂ : AltTreeGroup X) (u : FreeGroup X) :
    (g₁ * g₂) u = g₁ (g₂ u) := rfl

lemma inv_apply_apply (g : AltTreeGroup X) (u : FreeGroup X) : g⁻¹ (g u) = u :=
  g.toIso.symm_apply_apply u

lemma apply_inv_apply (g : AltTreeGroup X) (u : FreeGroup X) : g (g⁻¹ u) = u :=
  g.toIso.apply_symm_apply u

lemma map_adj (g : AltTreeGroup X) {u v : FreeGroup X} :
    (freeCayleyTree X).Adj (g u) (g v) ↔ (freeCayleyTree X).Adj u v :=
  g.toIso.map_rel_iff

lemma map_wordDist (g : AltTreeGroup X) (u v : FreeGroup X) :
    wordDist (g u) (g v) = wordDist u v :=
  wordDist_map g.toIso u v

/-- Local permutation of `g : AltTreeGroup X` at vertex `u`. -/
noncomputable def locPerm (g : AltTreeGroup X) (u : FreeGroup X) : Equiv.Perm (X × Bool) :=
  localPerm (freeCayleyColor X) g.toIso u

@[simp] lemma locPerm_one (u : FreeGroup X) : locPerm (1 : AltTreeGroup X) u = 1 :=
  localPerm_one _ u

lemma locPerm_mul (g₁ g₂ : AltTreeGroup X) (u : FreeGroup X) :
    locPerm (g₁ * g₂) u = locPerm g₁ (g₂ u) * locPerm g₂ u :=
  localPerm_mul _ g₁.toIso g₂.toIso u

lemma locPerm_inv (g : AltTreeGroup X) (u : FreeGroup X) :
    locPerm g⁻¹ u = (locPerm g (g⁻¹ u))⁻¹ :=
  localPerm_iso_inv g.toIso u

lemma locPerm_mem (g : AltTreeGroup X) (u : FreeGroup X) :
    locPerm g u ∈ alternatingGroup (X × Bool) :=
  g.localPerm_mem u

lemma freeCayleyColor_apply (g : AltTreeGroup X) {u w : FreeGroup X}
    (h : (freeCayleyTree X).Adj u w) :
    freeCayleyColor X (g u) ⟨g w, g.map_adj.mpr h⟩ =
      locPerm g u (freeCayleyColor X u ⟨w, h⟩) := by
  rw [locPerm, localPerm_apply]
  congr 1
  apply Subtype.ext
  change g w = g ((freeCayleyColor X u).symm (freeCayleyColor X u ⟨w, h⟩)).1
  rw [Equiv.symm_apply_apply]

lemma locPerm_compat (g : AltTreeGroup X) {u : FreeGroup X} (hu : u ≠ 1) :
    locPerm g u (parentColor u hu) = locPerm g (parent u) (parentColor u hu) := by
  have h1 := g.freeCayleyColor_apply (adj_parent hu)
  have h2 := g.freeCayleyColor_apply (adj_parent hu).symm
  rw [parentColor_def, ← h1, freeCayleyColor_symm_edge, h2,
    ← parentColor_eq_edgeColor_parent hu, parentColor_def]

/-- Uniqueness: an element of `AltTreeGroup X` is uniquely determined by `g 1` and its local
permutations `locPerm g u`. -/
lemma eq_of_one_and_locPerm {g₁ g₂ : AltTreeGroup X} (h1 : g₁ 1 = g₂ 1)
    (hloc : ∀ u, locPerm g₁ u = locPerm g₂ u) : g₁ = g₂ := by
  have hcol_eq : ∀ {a₁ a₂ : FreeGroup X} (_ : a₁ = a₂)
      {x₁ x₂ : FreeGroup X} (_ : x₁ = x₂)
      (ha1 : (freeCayleyTree X).Adj a₁ x₁) (ha2 : (freeCayleyTree X).Adj a₂ x₂),
      freeCayleyColor X a₁ ⟨x₁, ha1⟩ = freeCayleyColor X a₂ ⟨x₂, ha2⟩ := by
    rintro a _ rfl x _ rfl _ _; rfl
  ext u
  induction hn : FreeGroup.norm u generalizing u with
  | zero =>
    rw [FreeGroup.norm_eq_zero.mp hn, h1]
  | succ k ih =>
    have hu : u ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hn; omega
    have hnp := norm_parent_add_one hu
    have hpar : g₁ (parent u) = g₂ (parent u) := ih (parent u) (by omega)
    have hc1 := g₁.freeCayleyColor_apply (adj_parent hu).symm
    have hc2 := g₂.freeCayleyColor_apply (adj_parent hu).symm
    rw [hloc (parent u)] at hc1
    have hce :
        freeCayleyColor X (g₁ (parent u)) ⟨g₁ u, g₁.map_adj.mpr (adj_parent hu).symm⟩ =
        freeCayleyColor X (g₁ (parent u))
          ⟨g₂ u, by rw [hpar]; exact g₂.map_adj.mpr (adj_parent hu).symm⟩ :=
      (hc1.trans hc2.symm).trans (hcol_eq hpar.symm rfl _ _)
    exact congrArg Subtype.val ((freeCayleyColor X (g₁ (parent u))).injective hce)

/-- Homomorphism `AltTreeGroup X →* (freeCayleyTree X ≃g freeCayleyTree X)`. -/
def toIsoHom : AltTreeGroup X →* (freeCayleyTree X ≃g freeCayleyTree X) where
  toFun := toIso
  map_one' := rfl
  map_mul' _ _ := rfl

/-! ### 2. Pointwise-Convergence Locally Compact Topology and `ballStab` -/

/-- Pointwise-convergence topology on `AltTreeGroup X`, induced by evaluation into
`FreeGroup X → FreeGroup X` with the discrete topology on `FreeGroup X`. -/
instance : TopologicalSpace (AltTreeGroup X) :=
  @TopologicalSpace.induced (AltTreeGroup X) (FreeGroup X → FreeGroup X)
    (fun g u ↦ g u) (@Pi.topologicalSpace (FreeGroup X) (fun _ ↦ FreeGroup X) fun _ ↦ ⊥)

private lemma isInducing_eval :
    @Topology.IsInducing (AltTreeGroup X) (FreeGroup X → FreeGroup X) _
      (@Pi.topologicalSpace (FreeGroup X) (fun _ ↦ FreeGroup X) fun _ ↦ ⊥)
      (fun g u ↦ g u) :=
  @Topology.IsInducing.mk (AltTreeGroup X) (FreeGroup X → FreeGroup X) _
    (@Pi.topologicalSpace (FreeGroup X) (fun _ ↦ FreeGroup X) fun _ ↦ ⊥)
    (fun g u ↦ g u) rfl

end AltTreeGroupBasic

/-- The `r`-ball stabilizer `ballStab X r = {g | ∀ u ∈ ball X r, g u = u}`. -/
def ballStab (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) : Subgroup (AltTreeGroup X) where
  carrier := {g | ∀ u ∈ ball X r, g u = u}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb u hu := by rw [mul_apply, hb u hu, ha u hu]
  inv_mem' {a} ha u hu := by
    have := ha u hu
    calc a⁻¹ u = a⁻¹ (a u) := by rw [this]
      _ = u := a.inv_apply_apply u

section AltTreeGroupRest

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma mem_ballStab_iff {r : ℕ} {g : AltTreeGroup X} :
    g ∈ ballStab X r ↔ ∀ u ∈ ball X r, g u = u := Iff.rfl

lemma ballStab_antitone {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ballStab X r₂ ≤ ballStab X r₁ :=
  fun _ hg u hu ↦ hg u (mem_ball_iff.mpr ((mem_ball_iff.mp hu).trans h))

lemma mem_ballStab_zero_iff {g : AltTreeGroup X} : g ∈ ballStab X 0 ↔ g 1 = 1 := by
  simp [ballStab]

lemma isOpen_eval_eq (u v : FreeGroup X) : IsOpen {g : AltTreeGroup X | g u = v} := by
  let _ : TopologicalSpace (FreeGroup X) := ⊥
  have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
  have hpi : IsOpen {f : FreeGroup X → FreeGroup X | f u = v} :=
    show IsOpen ((fun f : FreeGroup X → FreeGroup X ↦ f u) ⁻¹' {v}) from
      (isOpen_discrete ({v} : Set (FreeGroup X))).preimage (continuous_apply u)
  exact isInducing_eval.continuous.isOpen_preimage _ hpi

lemma isClosed_eval_eq (u v : FreeGroup X) : IsClosed {g : AltTreeGroup X | g u = v} := by
  let _ : TopologicalSpace (FreeGroup X) := ⊥
  have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
  have hpi : IsClosed {f : FreeGroup X → FreeGroup X | f u = v} :=
    show IsClosed ((fun f : FreeGroup X → FreeGroup X ↦ f u) ⁻¹' {v}) from
      (isClosed_discrete ({v} : Set (FreeGroup X))).preimage (continuous_apply u)
  exact hpi.preimage isInducing_eval.continuous

lemma isOpen_ballStab (r : ℕ) : IsOpen (ballStab X r : Set (AltTreeGroup X)) := by
  have heq : (ballStab X r : Set (AltTreeGroup X)) =
      ⋂ u ∈ (ball X r : Set (FreeGroup X)), {g : AltTreeGroup X | g u = u} := by
    ext g; simp [mem_ballStab_iff]
  rw [heq]
  exact Set.Finite.isOpen_biInter (ball X r).finite_toSet fun u _ ↦ isOpen_eval_eq u u

lemma isClosed_ballStab (r : ℕ) : IsClosed (ballStab X r : Set (AltTreeGroup X)) := by
  have heq : (ballStab X r : Set (AltTreeGroup X)) =
      ⋂ u ∈ (ball X r : Set (FreeGroup X)), {g : AltTreeGroup X | g u = u} := by
    ext g; simp [mem_ballStab_iff]
  rw [heq]
  exact isClosed_biInter fun u _ ↦ isClosed_eval_eq u u

lemma mem_nhds_iff_exists_ball (g : AltTreeGroup X) (s : Set (AltTreeGroup X)) :
    s ∈ 𝓝 g ↔ ∃ r : ℕ, {h : AltTreeGroup X | ∀ u ∈ ball X r, h u = g u} ⊆ s := by
  let _ : TopologicalSpace (FreeGroup X) := ⊥
  have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
  rw [isInducing_eval.nhds_eq_comap, nhds_pi, Filter.mem_comap]
  constructor
  · rintro ⟨t, ht, hsub⟩
    rw [Filter.mem_pi'] at ht
    rcases ht with ⟨I, t_fun, ht_nhds, ht_sub⟩
    let r : ℕ := I.sup FreeGroup.norm
    refine ⟨r, fun h hh ↦ hsub (ht_sub fun u huI ↦ ?_)⟩
    have hur : u ∈ ball X r := mem_ball_iff.mpr (Finset.le_sup (f := FreeGroup.norm) huI)
    have hgu : g u ∈ t_fun u := mem_of_mem_nhds (ht_nhds u)
    simpa [hh u hur] using hgu
  · rintro ⟨r, hsub⟩
    refine ⟨Set.pi (ball X r : Set (FreeGroup X)) (fun u ↦ {g u}), ?_,
      fun h hh ↦ hsub fun u hu ↦ hh u hu⟩
    exact Filter.mem_pi'.mpr ⟨ball X r, fun u ↦ {g u}, fun u ↦ by simp, Set.Subset.rfl⟩

lemma mem_nhds_one_iff (s : Set (AltTreeGroup X)) :
    s ∈ 𝓝 (1 : AltTreeGroup X) ↔ ∃ r : ℕ, (ballStab X r : Set (AltTreeGroup X)) ⊆ s :=
  mem_nhds_iff_exists_ball 1 s

lemma mem_closure_iff_ball {S : Set (AltTreeGroup X)} {g : AltTreeGroup X} :
    g ∈ closure S ↔ ∀ r : ℕ, ∃ s ∈ S, ∀ u ∈ ball X r, s u = g u := by
  rw [mem_closure_iff_nhds]
  constructor
  · intro h r
    have hnb : {k : AltTreeGroup X | ∀ u ∈ ball X r, k u = g u} ∈ 𝓝 g :=
      (mem_nhds_iff_exists_ball g _).mpr ⟨r, Set.Subset.rfl⟩
    rcases h _ hnb with ⟨s, hs, hsS⟩
    exact ⟨s, hsS, hs⟩
  · intro h t ht
    rcases (mem_nhds_iff_exists_ball g t).mp ht with ⟨r, hr⟩
    rcases h r with ⟨s, hsS, hs⟩
    exact ⟨s, hr hs, hsS⟩

instance : T2Space (AltTreeGroup X) := by
  let _ : TopologicalSpace (FreeGroup X) := ⊥
  have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
  have hemb : Topology.IsEmbedding (fun g : AltTreeGroup X ↦ fun u ↦ g u) :=
    ⟨isInducing_eval, fun _ _ h ↦ ext fun u ↦ congrFun h u⟩
  exact hemb.t2Space

instance : IsTopologicalGroup (AltTreeGroup X) where
  continuous_mul := by
    let _ : TopologicalSpace (FreeGroup X) := ⊥
    have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
    rw [isInducing_eval.continuous_iff, continuous_pi_iff]
    intro u
    rw [continuous_iff_continuousAt]
    rintro ⟨g₁, g₂⟩
    have hnh : 𝓝 (g₁ (g₂ u)) = pure (g₁ (g₂ u)) := by rw [nhds_discrete]
    rw [ContinuousAt]
    change Tendsto (fun p : AltTreeGroup X × AltTreeGroup X ↦ p.1 (p.2 u))
      (𝓝 (g₁, g₂)) (𝓝 (g₁ (g₂ u)))
    rw [hnh, tendsto_pure]
    have h1 : {k : AltTreeGroup X | k (g₂ u) = g₁ (g₂ u)} ∈ 𝓝 g₁ :=
      (isOpen_eval_eq (g₂ u) (g₁ (g₂ u))).mem_nhds rfl
    have h2 : {k : AltTreeGroup X | k u = g₂ u} ∈ 𝓝 g₂ :=
      (isOpen_eval_eq u (g₂ u)).mem_nhds rfl
    have h12 :
        ({k : AltTreeGroup X | k (g₂ u) = g₁ (g₂ u)} ×ˢ
          {k : AltTreeGroup X | k u = g₂ u}) ∈ 𝓝 (g₁, g₂) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod h1 h2
    filter_upwards [h12] with ⟨a, b⟩ ⟨ha, hb⟩
    change a (b u) = g₁ (g₂ u)
    rw [hb, ha]
  continuous_inv := by
    let _ : TopologicalSpace (FreeGroup X) := ⊥
    have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
    rw [isInducing_eval.continuous_iff, continuous_pi_iff]
    intro u
    rw [continuous_iff_continuousAt]
    intro g
    have hnh : 𝓝 (g⁻¹ u) = pure (g⁻¹ u) := by rw [nhds_discrete]
    rw [ContinuousAt]
    change Tendsto (fun k : AltTreeGroup X ↦ k⁻¹ u) (𝓝 g) (𝓝 (g⁻¹ u))
    rw [hnh, tendsto_pure]
    have h1 : {k : AltTreeGroup X | k (g⁻¹ u) = u} ∈ 𝓝 g :=
      (isOpen_eval_eq (g⁻¹ u) u).mem_nhds (g.apply_inv_apply u)
    filter_upwards [h1] with k hk
    calc k⁻¹ u = k⁻¹ (k (g⁻¹ u)) := by rw [hk]
      _ = g⁻¹ u := k.inv_apply_apply _

instance : SecondCountableTopology (AltTreeGroup X) := by
  let _ : TopologicalSpace (FreeGroup X) := ⊥
  have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
  have _ : Countable (FreeGroup X) :=
    Function.Injective.countable FreeGroup.toWord_injective
  have _ : SecondCountableTopology (FreeGroup X) :=
    DiscreteTopology.secondCountableTopology_of_countable
  exact isInducing_eval.secondCountableTopology

lemma isCompact_ballStab_zero : IsCompact (ballStab X 0 : Set (AltTreeGroup X)) := by
  let _ : TopologicalSpace (FreeGroup X) := ⊥
  have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
  let F : FreeGroup X → Type _ := fun u ↦ {w : FreeGroup X // w ∈ sphere X (FreeGroup.norm u)}
  have _ : ∀ u, Fintype (F u) := fun u ↦ Finset.fintypeCoeSort _
  have _ : CompactSpace (∀ u : FreeGroup X, F u) := Pi.compactSpace
  let ι : (ballStab X 0) → (∀ u : FreeGroup X, F u) := fun g u ↦
    ⟨g.1 u, mem_sphere_iff.mpr (by
      rw [← wordDist_one_left, ← mem_ballStab_zero_iff.mp g.2, g.1.map_wordDist,
        wordDist_one_left])⟩
  have hind : Topology.IsInducing ι := by
    have hind1 : Topology.IsInducing (fun g : ballStab X 0 ↦ fun u ↦ (ι g u).1) :=
      isInducing_eval.comp Topology.IsInducing.subtypeVal
    have hind2 : Topology.IsInducing (fun f : (∀ u, F u) ↦ fun u ↦ (f u).1) :=
      Topology.IsInducing.piMap fun _ ↦ Topology.IsInducing.subtypeVal
    exact Topology.IsInducing.of_comp
      (continuous_pi fun u ↦ Continuous.subtype_mk
        ((continuous_apply u).comp (isInducing_eval.continuous.comp continuous_subtype_val)) _)
      hind2.continuous hind1
  have hclosed_range : IsClosed (Set.range ι) := by
    rw [isClosed_iff_clusterPt]
    intro f hcl
    have hfin_ev : ∀ S : Finset (FreeGroup X),
        ∃ g : ballStab X 0, ∀ u ∈ S, g.1 u = (f u).1 := by
      intro S
      have hU_open : IsOpen {p : ∀ v, F v | ∀ u ∈ S, p u = f u} := by
        have heq : {p : ∀ v, F v | ∀ u ∈ S, p u = f u} =
            ⋂ u ∈ (S : Set (FreeGroup X)), {p : ∀ v, F v | p u = f u} := by
          ext p; simp
        rw [heq]
        exact S.finite_toSet.isOpen_biInter fun u _ ↦
          (isOpen_discrete ({f u} : Set (F u))).preimage (continuous_apply u)
      have hU_mem : {p : ∀ v, F v | ∀ u ∈ S, p u = f u} ∈ 𝓝 f :=
        hU_open.mem_nhds fun _ _ ↦ rfl
      rcases (clusterPt_principal_iff.mp hcl _ hU_mem) with ⟨_, hmem, ⟨g, rfl⟩⟩
      exact ⟨g, fun u hu ↦ congrArg Subtype.val (hmem u hu)⟩
    have hf_adj : ∀ u v,
        (freeCayleyTree X).Adj (f u).1 (f v).1 ↔ (freeCayleyTree X).Adj u v := by
      intro u v
      rcases hfin_ev {u, v} with ⟨g, hg⟩
      rw [← hg u (by simp), ← hg v (by simp)]
      exact g.1.map_adj
    have hf_inj : Function.Injective (fun u ↦ (f u).1) := by
      intro u v huv
      dsimp only at huv
      rcases hfin_ev {u, v} with ⟨g, hg⟩
      have : g.1 u = g.1 v := by rw [hg u (by simp), hg v (by simp), huv]
      exact g.1.toIso.injective this
    have hf_surj : Function.Surjective (fun u ↦ (f u).1) := by
      intro v
      let S := sphere X (FreeGroup.norm v)
      have hcard : (S.image fun u ↦ (f u).1).card = S.card :=
        Finset.card_image_of_injective S hf_inj
      have hsub : S.image (fun u ↦ (f u).1) ⊆ S := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        have hnu : FreeGroup.norm u = FreeGroup.norm v := mem_sphere_iff.mp hu
        exact mem_sphere_iff.mpr (hnu ▸ mem_sphere_iff.mp (f u).2)
      have heq : S.image (fun u ↦ (f u).1) = S := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hvS : v ∈ S := mem_sphere_iff.mpr rfl
      rw [← heq] at hvS
      rcases Finset.mem_image.mp hvS with ⟨u, _, hu⟩
      exact ⟨u, hu⟩
    let iso : freeCayleyTree X ≃g freeCayleyTree X :=
      { toEquiv := Equiv.ofBijective (fun u ↦ (f u).1) ⟨hf_inj, hf_surj⟩
        map_rel_iff' := @hf_adj }
    have hf_par : ∀ u, freeGroupParity X (iso u) = freeGroupParity X u := by
      intro u
      rcases hfin_ev {u} with ⟨g, hg⟩
      change freeGroupParity X (f u).1 = _
      rw [← hg u (by simp)]
      exact g.1.preserves_parity u
    have hf_loc : ∀ u, localPerm (freeCayleyColor X) iso u ∈ alternatingGroup (X × Bool) := by
      intro u
      let S : Finset (FreeGroup X) :=
        insert u (Finset.univ.image fun l : X × Bool ↦ u * signedGen l)
      rcases hfin_ev S with ⟨g, hg⟩
      have hloc_eq : localPerm (freeCayleyColor X) iso u = locPerm g.1 u := by
        apply Equiv.ext; intro l
        rw [localPerm_apply, locPerm, localPerm_apply]
        have hu_eq : iso u = g.1 u := (hg u (Finset.mem_insert_self u _)).symm
        let w : FreeGroup X := ((freeCayleyColor X u).symm l).1
        have hw_mem : w ∈ S := by
          rcases (freeCayleyTree_adj_iff u w).mp ((freeCayleyColor X u).symm l).2 with ⟨m, hm⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm.symm⟩)
        have hw_eq : iso w = g.1 w := (hg w hw_mem).symm
        have hcol_eq : ∀ {a₁ a₂ : FreeGroup X} (_ : a₁ = a₂)
            {x₁ x₂ : FreeGroup X} (_ : x₁ = x₂)
            (h1 : (freeCayleyTree X).Adj a₁ x₁) (h2 : (freeCayleyTree X).Adj a₂ x₂),
            freeCayleyColor X a₁ ⟨x₁, h1⟩ = freeCayleyColor X a₂ ⟨x₂, h2⟩ := by
          rintro a _ rfl x _ rfl _ _; rfl
        exact hcol_eq hu_eq hw_eq _ _
      rw [hloc_eq]
      exact g.1.locPerm_mem u
    let g₀ : AltTreeGroup X := ⟨iso, hf_par, hf_loc⟩
    have hg₀_mem : g₀ ∈ ballStab X 0 := by
      rw [mem_ballStab_zero_iff]
      rcases hfin_ev {1} with ⟨g, hg⟩
      change (f 1).1 = 1
      rw [← hg 1 (by simp)]
      exact mem_ballStab_zero_iff.mp g.2
    exact ⟨⟨g₀, hg₀_mem⟩, funext fun u ↦ Subtype.ext rfl⟩
  have hcomp_range : IsCompact (Set.range ι) := hclosed_range.isCompact
  have hcomp_sub : CompactSpace (ballStab X 0) :=
    ⟨(hind.isCompact_iff).mpr (by simpa [Set.image_univ] using hcomp_range)⟩
  exact isCompact_iff_compactSpace.mpr hcomp_sub

lemma isCompact_ballStab (r : ℕ) : IsCompact (ballStab X r : Set (AltTreeGroup X)) :=
  isCompact_ballStab_zero.of_isClosed_subset (isClosed_ballStab r)
    (ballStab_antitone (Nat.zero_le r))

instance : LocallyCompactSpace (AltTreeGroup X) := by
  refine LocallyCompactSpace.of_hasBasis
    (p := fun (_ : AltTreeGroup X) (_ : ℕ) ↦ True)
    (s := fun g r ↦ (fun h ↦ g * h) '' (ballStab X r : Set (AltTreeGroup X)))
    (fun g ↦ ?_) (fun g r _ ↦ ?_)
  · exact ⟨fun s ↦ by
      constructor
      · intro hs
        have hs' : (fun h ↦ g * h) ⁻¹' s ∈ 𝓝 (1 : AltTreeGroup X) := by
          simpa using (continuous_const_mul g).continuousAt.preimage_mem_nhds (by simpa using hs)
        rcases (mem_nhds_one_iff _).mp hs' with ⟨r, hr⟩
        refine ⟨r, trivial, ?_⟩
        rintro _ ⟨h, hh, rfl⟩
        exact hr hh
      · rintro ⟨r, -, hr⟩
        have hopen : IsOpen ((fun h ↦ g * h) '' (ballStab X r : Set (AltTreeGroup X))) := by
          have : (fun h ↦ g * h) '' (ballStab X r : Set (AltTreeGroup X)) =
              (fun h ↦ g⁻¹ * h) ⁻¹' (ballStab X r : Set (AltTreeGroup X)) := by
            ext x; constructor
            · rintro ⟨h, hh, rfl⟩; simpa using hh
            · intro hx; exact ⟨g⁻¹ * x, hx, by simp⟩
          rw [this]
          exact (isOpen_ballStab r).preimage (continuous_const_mul g⁻¹)
        exact Filter.mem_of_superset (hopen.mem_nhds ⟨1, one_mem _, mul_one g⟩) hr⟩
  · exact (isCompact_ballStab r).image (continuous_const_mul g)

end AltTreeGroupRest

/-! ### 4. Local-Permutation Constructor `ofLocalPerms` and Basic Elements -/

section OfLocalPermsFun

variable {X : Type*} [DecidableEq X]

/-- Recursive vertex map determined by `v₀` at `1` and local permutations `σ`. -/
noncomputable def ofLocalPermsFun (v₀ : FreeGroup X)
    (σ : FreeGroup X → Equiv.Perm (X × Bool)) : FreeGroup X → FreeGroup X
  | u =>
    if hu : u = 1 then v₀
    else
      have : FreeGroup.norm (parent u) < FreeGroup.norm u := by
        have := norm_parent_add_one hu; omega
      ((freeCayleyColor X (ofLocalPermsFun v₀ σ (parent u))).symm
        (σ (parent u) (parentColor u hu))).1
termination_by u => FreeGroup.norm u

lemma ofLocalPermsFun_one (v₀ : FreeGroup X) (σ : FreeGroup X → Equiv.Perm (X × Bool)) :
    ofLocalPermsFun v₀ σ 1 = v₀ := by
  rw [ofLocalPermsFun]; simp

lemma ofLocalPermsFun_ne_one (v₀ : FreeGroup X) (σ : FreeGroup X → Equiv.Perm (X × Bool))
    {u : FreeGroup X} (hu : u ≠ 1) :
    ofLocalPermsFun v₀ σ u =
      ((freeCayleyColor X (ofLocalPermsFun v₀ σ (parent u))).symm
        (σ (parent u) (parentColor u hu))).1 := by
  rw [ofLocalPermsFun]; simp only [hu, ↓reduceDIte]

private lemma ofLocalPermsFun_adj_parent (v₀ : FreeGroup X)
    (σ : FreeGroup X → Equiv.Perm (X × Bool)) {u : FreeGroup X} (hu : u ≠ 1) :
    (freeCayleyTree X).Adj (ofLocalPermsFun v₀ σ (parent u)) (ofLocalPermsFun v₀ σ u) := by
  rw [ofLocalPermsFun_ne_one v₀ σ hu]
  exact ((freeCayleyColor X (ofLocalPermsFun v₀ σ (parent u))).symm _).2

private lemma ofLocalPermsFun_col_parent (v₀ : FreeGroup X)
    (σ : FreeGroup X → Equiv.Perm (X × Bool)) {u : FreeGroup X} (hu : u ≠ 1) :
    freeCayleyColor X (ofLocalPermsFun v₀ σ (parent u))
      ⟨ofLocalPermsFun v₀ σ u, ofLocalPermsFun_adj_parent v₀ σ hu⟩ =
      σ (parent u) (parentColor u hu) := by
  have heq : (⟨ofLocalPermsFun v₀ σ u, ofLocalPermsFun_adj_parent v₀ σ hu⟩ :
      (freeCayleyTree X).neighborSet (ofLocalPermsFun v₀ σ (parent u))) =
      (freeCayleyColor X (ofLocalPermsFun v₀ σ (parent u))).symm
        (σ (parent u) (parentColor u hu)) :=
    Subtype.ext (ofLocalPermsFun_ne_one v₀ σ hu)
  rw [heq, Equiv.apply_symm_apply]

private lemma ofLocalPermsFun_adj (v₀ : FreeGroup X) (σ : FreeGroup X → Equiv.Perm (X × Bool))
    {u w : FreeGroup X} (hadj : (freeCayleyTree X).Adj u w) :
    (freeCayleyTree X).Adj (ofLocalPermsFun v₀ σ u) (ofLocalPermsFun v₀ σ w) := by
  rcases wordDist_adj_diff_one hadj 1 with h | h
  · rw [wordDist_one_right, wordDist_one_right] at h
    have hw : w ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at h; omega
    have hpu : u = parent w := parent_unique hadj.symm (by omega)
    rw [hpu]; exact ofLocalPermsFun_adj_parent v₀ σ hw
  · rw [wordDist_one_right, wordDist_one_right] at h
    have hu : u ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at h; omega
    have hpw : w = parent u := parent_unique hadj (by omega)
    rw [hpw]; exact (ofLocalPermsFun_adj_parent v₀ σ hu).symm

private lemma ofLocalPermsFun_col (v₀ : FreeGroup X) (σ : FreeGroup X → Equiv.Perm (X × Bool))
    (hcompat : ∀ u (hu : u ≠ 1), σ u (parentColor u hu) = σ (parent u) (parentColor u hu))
    {u w : FreeGroup X} (hadj : (freeCayleyTree X).Adj u w) :
    freeCayleyColor X (ofLocalPermsFun v₀ σ u)
      ⟨ofLocalPermsFun v₀ σ w, ofLocalPermsFun_adj v₀ σ hadj⟩ =
      σ u (freeCayleyColor X u ⟨w, hadj⟩) := by
  rcases wordDist_adj_diff_one hadj 1 with h | h
  · rw [wordDist_one_right, wordDist_one_right] at h
    have hw : w ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at h; omega
    have hpu : u = parent w := parent_unique hadj.symm (by omega)
    subst hpu
    rw [ofLocalPermsFun_col_parent v₀ σ hw, parentColor_eq_edgeColor_parent hw]
  · rw [wordDist_one_right, wordDist_one_right] at h
    have hu : u ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at h; omega
    have hpw : w = parent u := parent_unique hadj (by omega)
    subst hpw
    rw [freeCayleyColor_symm_edge, ofLocalPermsFun_col_parent v₀ σ hu, ← hcompat u hu,
      parentColor_def]

lemma ofLocalPermsFun_dist (v₀ : FreeGroup X)
    (σ : FreeGroup X → Equiv.Perm (X × Bool))
    (hcompat : ∀ u (hu : u ≠ 1), σ u (parentColor u hu) = σ (parent u) (parentColor u hu))
    (n : ℕ) (u v : FreeGroup X) (hdist : wordDist u v = n) :
    wordDist (ofLocalPermsFun v₀ σ u) (ofLocalPermsFun v₀ σ v) = n := by
  induction n using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    match n with
    | 0 =>
      rw [wordDist_eq_zero.mp hdist, wordDist_self]
    | 1 =>
      exact wordDist_eq_one_iff_adj.mpr
        (ofLocalPermsFun_adj v₀ σ (wordDist_eq_one_iff_adj.mp hdist))
    | k + 2 =>
      have huv : u ≠ v := fun h ↦ by rw [h, wordDist_self] at hdist; omega
      obtain ⟨v₁, hvv₁, hv₁d⟩ := exists_neighbor_dist_sub_one huv
      have huv₁ : u ≠ v₁ := by rintro rfl; rw [wordDist_self] at hv₁d; omega
      obtain ⟨v₂, hv₁v₂, hv₂d⟩ := exists_neighbor_dist_sub_one huv₁
      have hv_ne : v ≠ v₂ := by rintro rfl; omega
      have hfv_ne : ofLocalPermsFun v₀ σ v ≠ ofLocalPermsFun v₀ σ v₂ := by
        intro hfeq
        have hc1 := ofLocalPermsFun_col v₀ σ hcompat hvv₁.symm
        have hc2 := ofLocalPermsFun_col v₀ σ hcompat hv₁v₂
        have hsub : (⟨ofLocalPermsFun v₀ σ v, ofLocalPermsFun_adj v₀ σ hvv₁.symm⟩ :
            (freeCayleyTree X).neighborSet (ofLocalPermsFun v₀ σ v₁)) =
            ⟨ofLocalPermsFun v₀ σ v₂, ofLocalPermsFun_adj v₀ σ hv₁v₂⟩ :=
          Subtype.ext hfeq
        rw [hsub, hc2] at hc1
        have hce : freeCayleyColor X v₁ ⟨v, hvv₁.symm⟩ =
            freeCayleyColor X v₁ ⟨v₂, hv₁v₂⟩ :=
          (σ v₁).injective hc1.symm
        exact hv_ne (congrArg Subtype.val ((freeCayleyColor X v₁).injective hce))
      have hd1 := ih (k + 1) (by omega) u v₁ (by omega)
      have hd2 := ih k (by omega) u v₂ (by omega)
      rcases wordDist_adj_diff_one (ofLocalPermsFun_adj v₀ σ hvv₁.symm)
          (ofLocalPermsFun v₀ σ u) with hup | hdn
      · rw [wordDist_comm (ofLocalPermsFun v₀ σ v) (ofLocalPermsFun v₀ σ u),
          wordDist_comm (ofLocalPermsFun v₀ σ v₁) (ofLocalPermsFun v₀ σ u)] at hup
        omega
      · exfalso
        rw [wordDist_comm (ofLocalPermsFun v₀ σ v) (ofLocalPermsFun v₀ σ u),
          wordDist_comm (ofLocalPermsFun v₀ σ v₁) (ofLocalPermsFun v₀ σ u)] at hdn
        have hb1 : inBranch (ofLocalPermsFun v₀ σ v₁) (ofLocalPermsFun v₀ σ v)
            (ofLocalPermsFun v₀ σ u) := by
          rw [inBranch_iff, wordDist_comm (ofLocalPermsFun v₀ σ v) (ofLocalPermsFun v₀ σ u),
            wordDist_comm (ofLocalPermsFun v₀ σ v₁) (ofLocalPermsFun v₀ σ u)]
          omega
        have hb2 : inBranch (ofLocalPermsFun v₀ σ v₁) (ofLocalPermsFun v₀ σ v₂)
            (ofLocalPermsFun v₀ σ u) := by
          rw [inBranch_iff,
            wordDist_comm (ofLocalPermsFun v₀ σ v₂) (ofLocalPermsFun v₀ σ u),
            wordDist_comm (ofLocalPermsFun v₀ σ v₁) (ofLocalPermsFun v₀ σ u)]
          omega
        exact inBranch_disjoint (ofLocalPermsFun_adj v₀ σ hvv₁.symm)
          (ofLocalPermsFun_adj v₀ σ hv₁v₂) hfv_ne ⟨hb1, hb2⟩

lemma ofLocalPermsFun_bijective (v₀ : FreeGroup X)
    (σ : FreeGroup X → Equiv.Perm (X × Bool))
    (hcompat : ∀ u (hu : u ≠ 1), σ u (parentColor u hu) = σ (parent u) (parentColor u hu)) :
    Function.Bijective (ofLocalPermsFun v₀ σ) := by
  refine ⟨fun u v h ↦ wordDist_eq_zero.mp
    ((ofLocalPermsFun_dist v₀ σ hcompat _ u v rfl).symm.trans (by rw [h, wordDist_self])), ?_⟩
  intro y
  induction hn : wordDist v₀ y generalizing y with
  | zero =>
    exact ⟨1, by rw [ofLocalPermsFun_one, (wordDist_eq_zero.mp hn).symm]⟩
  | succ k ih =>
    have hne : v₀ ≠ y := fun h ↦ by rw [h, wordDist_self] at hn; omega
    obtain ⟨y', hyy', hy'd⟩ := exists_neighbor_dist_sub_one hne
    obtain ⟨u', hu'⟩ := ih y' (by omega)
    have hadj' : (freeCayleyTree X).Adj (ofLocalPermsFun v₀ σ u') y := by
      rw [hu']; exact hyy'.symm
    let c : X × Bool :=
      (σ u')⁻¹ (freeCayleyColor X (ofLocalPermsFun v₀ σ u') ⟨y, hadj'⟩)
    let u : FreeGroup X := ((freeCayleyColor X u').symm c).1
    have hu_adj : (freeCayleyTree X).Adj u' u := ((freeCayleyColor X u').symm c).2
    refine ⟨u, ?_⟩
    have hce : freeCayleyColor X (ofLocalPermsFun v₀ σ u')
        ⟨ofLocalPermsFun v₀ σ u, ofLocalPermsFun_adj v₀ σ hu_adj⟩ =
        freeCayleyColor X (ofLocalPermsFun v₀ σ u') ⟨y, hadj'⟩ := by
      rw [ofLocalPermsFun_col v₀ σ hcompat hu_adj]
      have h1 : freeCayleyColor X u' ⟨u, hu_adj⟩ = c :=
        (freeCayleyColor X u').apply_symm_apply c
      rw [h1]
      exact (σ u').apply_symm_apply _
    exact congrArg Subtype.val ((freeCayleyColor X (ofLocalPermsFun v₀ σ u')).injective hce)

end OfLocalPermsFun

private lemma freeGroupParity_inv_eq {X : Type*} (v : FreeGroup X) :
    freeGroupParity X v⁻¹ = freeGroupParity X v := by
  rw [map_inv]
  have hneg : ∀ t : ZMod 2, -t = t := by decide
  change Multiplicative.ofAdd (- Multiplicative.toAdd (freeGroupParity X v)) =
    Multiplicative.ofAdd (Multiplicative.toAdd (freeGroupParity X v))
  rw [hneg]

lemma commutator_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Equiv.Perm α} (ha : a ∈ alternatingGroup α) (hb : b ∈ alternatingGroup α) :
    ⁅a, b⁆ ∈ alternatingGroup α :=
  mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

section AltTreeGroupConstructors

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Construct an element of `AltTreeGroup X` from an even root image `v₀` and a compatible family
of alternating local permutations `σ`. -/
noncomputable def ofLocalPerms (v₀ : FreeGroup X) (hv₀ : freeGroupParity X v₀ = 1)
    (σ : FreeGroup X → Equiv.Perm (X × Bool))
    (hσ : ∀ u, σ u ∈ alternatingGroup (X × Bool))
    (hcompat : ∀ u (hu : u ≠ 1), σ u (parentColor u hu) = σ (parent u) (parentColor u hu)) :
    AltTreeGroup X where
  toIso :=
    { toEquiv := Equiv.ofBijective (ofLocalPermsFun v₀ σ)
        (ofLocalPermsFun_bijective v₀ σ hcompat)
      map_rel_iff' := fun {u v} ↦ by
        rw [← wordDist_eq_one_iff_adj, ← wordDist_eq_one_iff_adj]
        exact ⟨fun h ↦ (ofLocalPermsFun_dist v₀ σ hcompat _ u v rfl).symm.trans h,
          fun h ↦ (ofLocalPermsFun_dist v₀ σ hcompat _ u v rfl).trans h⟩ }
  preserves_parity u := by
    have hpar_eq :
        freeGroupParity X (v₀⁻¹ * ofLocalPermsFun v₀ σ u) = freeGroupParity X u := by
      rw [freeGroupParity_eq_pow_norm, freeGroupParity_eq_pow_norm]
      have h0 := ofLocalPermsFun_dist v₀ σ hcompat (wordDist 1 u) 1 u rfl
      rw [ofLocalPermsFun_one, wordDist_one_left] at h0
      exact congrArg _ h0
    rw [map_mul, map_inv, hv₀, inv_one, one_mul] at hpar_eq
    exact hpar_eq
  localPerm_mem u := by
    have hloc : localPerm (freeCayleyColor X)
        { toEquiv := Equiv.ofBijective (ofLocalPermsFun v₀ σ)
            (ofLocalPermsFun_bijective v₀ σ hcompat)
          map_rel_iff' := fun {a b} ↦ by
            rw [← wordDist_eq_one_iff_adj, ← wordDist_eq_one_iff_adj]
            exact ⟨fun h ↦ (ofLocalPermsFun_dist v₀ σ hcompat _ a b rfl).symm.trans h,
              fun h ↦ (ofLocalPermsFun_dist v₀ σ hcompat _ a b rfl).trans h⟩ } u = σ u := by
      apply Equiv.ext; intro l
      rw [localPerm_apply]
      change freeCayleyColor X (ofLocalPermsFun v₀ σ u)
        ⟨ofLocalPermsFun v₀ σ ((freeCayleyColor X u).symm l).1, _⟩ = σ u l
      rw [ofLocalPermsFun_col v₀ σ hcompat ((freeCayleyColor X u).symm l).2,
        Equiv.apply_symm_apply]
    rw [hloc]
    exact hσ u

lemma ofLocalPerms_apply (v₀ : FreeGroup X) (hv₀ : freeGroupParity X v₀ = 1)
    (σ : FreeGroup X → Equiv.Perm (X × Bool))
    (hσ : ∀ u, σ u ∈ alternatingGroup (X × Bool))
    (hcompat : ∀ u (hu : u ≠ 1), σ u (parentColor u hu) = σ (parent u) (parentColor u hu))
    (u : FreeGroup X) :
    ofLocalPerms v₀ hv₀ σ hσ hcompat u = ofLocalPermsFun v₀ σ u := rfl

lemma ofLocalPerms_one (v₀ : FreeGroup X) (hv₀ : freeGroupParity X v₀ = 1)
    (σ : FreeGroup X → Equiv.Perm (X × Bool))
    (hσ : ∀ u, σ u ∈ alternatingGroup (X × Bool))
    (hcompat : ∀ u (hu : u ≠ 1), σ u (parentColor u hu) = σ (parent u) (parentColor u hu)) :
    ofLocalPerms v₀ hv₀ σ hσ hcompat 1 = v₀ :=
  ofLocalPermsFun_one v₀ σ

lemma locPerm_ofLocalPerms (v₀ : FreeGroup X) (hv₀ : freeGroupParity X v₀ = 1)
    (σ : FreeGroup X → Equiv.Perm (X × Bool))
    (hσ : ∀ u, σ u ∈ alternatingGroup (X × Bool))
    (hcompat : ∀ u (hu : u ≠ 1), σ u (parentColor u hu) = σ (parent u) (parentColor u hu))
    (u : FreeGroup X) :
    locPerm (ofLocalPerms v₀ hv₀ σ hσ hcompat) u = σ u := by
  apply Equiv.ext; intro l
  rw [locPerm, localPerm_apply]
  change freeCayleyColor X (ofLocalPermsFun v₀ σ u)
    ⟨ofLocalPermsFun v₀ σ ((freeCayleyColor X u).symm l).1, _⟩ = σ u l
  rw [ofLocalPermsFun_col v₀ σ hcompat ((freeCayleyColor X u).symm l).2,
    Equiv.apply_symm_apply]

/-- Global color permutation fixing `1` with constant local permutation `τ` everywhere. -/
noncomputable def rootShift (τ : Equiv.Perm (X × Bool))
    (hτ : τ ∈ alternatingGroup (X × Bool)) : AltTreeGroup X :=
  ofLocalPerms 1 (map_one _) (fun _ ↦ τ) (fun _ ↦ hτ) (fun _ _ ↦ rfl)

@[simp] lemma rootShift_one (τ : Equiv.Perm (X × Bool))
    (hτ : τ ∈ alternatingGroup (X × Bool)) :
    rootShift τ hτ 1 = 1 :=
  ofLocalPerms_one _ _ _ _ _

@[simp] lemma locPerm_rootShift (τ : Equiv.Perm (X × Bool))
    (hτ : τ ∈ alternatingGroup (X × Bool)) (u : FreeGroup X) :
    locPerm (rootShift τ hτ) u = τ :=
  locPerm_ofLocalPerms _ _ _ _ _ u

/-- Even left translation `u ↦ v * u` as an element of `AltTreeGroup X`. -/
def evenTrans (v : FreeGroup X) (hv : freeGroupParity X v = 1) : AltTreeGroup X where
  toIso := leftTrans v
  preserves_parity u := by simp [map_mul, hv]
  localPerm_mem u := by
    rw [localPerm_freeCayleyColor_leftTrans]
    simp only [hv, ↓reduceIte]
    exact one_mem _

@[simp] lemma evenTrans_apply (v : FreeGroup X) (hv : freeGroupParity X v = 1) (u : FreeGroup X) :
    evenTrans v hv u = v * u := rfl

/-- Constant-subtree permutation supported strictly inside the branch `T(parent u, u)` at `u ≠ 1`,
for any even permutation `τ` fixing `parentColor u hu`. -/
noncomputable def branchShift (u : FreeGroup X) (hu : u ≠ 1) (τ : Equiv.Perm (X × Bool))
    (hτ : τ ∈ alternatingGroup (X × Bool)) (hfix : τ (parentColor u hu) = parentColor u hu) :
    AltTreeGroup X :=
  ofLocalPerms 1 (map_one _)
    (fun x ↦ @ite _ (inBranch (parent u) u x) (Classical.propDecidable _) τ 1)
    (fun x ↦ by split_ifs; exacts [hτ, one_mem _])
    (fun x hx ↦ by
      by_cases hxu : x = u
      · subst hxu
        have hb1 : inBranch (parent x) x x := inBranch_self (adj_parent hx).symm
        have hb2 : ¬ inBranch (parent x) x (parent x) := not_inBranch_base
        simp only [hb1, hb2, ↓reduceIte, Equiv.Perm.one_apply]
        exact hfix
      · have hiff := inBranch_parent_step hu hx hxu
        by_cases hb : inBranch (parent u) u x
        · simp only [hb, hiff.mp hb, ↓reduceIte]
        · simp only [hb, mt hiff.mpr hb, ↓reduceIte])

lemma branchShift_one {u : FreeGroup X} (hu : u ≠ 1) {τ : Equiv.Perm (X × Bool)}
    (hτ : τ ∈ alternatingGroup (X × Bool)) (hfix : τ (parentColor u hu) = parentColor u hu) :
    branchShift u hu τ hτ hfix 1 = 1 :=
  ofLocalPerms_one _ _ _ _ _

lemma locPerm_branchShift {u : FreeGroup X} (hu : u ≠ 1) {τ : Equiv.Perm (X × Bool)}
    (hτ : τ ∈ alternatingGroup (X × Bool)) (hfix : τ (parentColor u hu) = parentColor u hu)
    (x : FreeGroup X) :
    locPerm (branchShift u hu τ hτ hfix) x =
      @ite _ (inBranch (parent u) u x) (Classical.propDecidable _) τ 1 :=
  locPerm_ofLocalPerms _ _ _ _ _ x

lemma branchShift_apply_of_not_inBranch {u : FreeGroup X} (hu : u ≠ 1)
    {τ : Equiv.Perm (X × Bool)} (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u hu) = parentColor u hu)
    {x : FreeGroup X} (hnot : ¬ inBranch (parent u) u x) :
    branchShift u hu τ hτ hfix x = x := by
  have hcol_eq : ∀ {a₁ a₂ : FreeGroup X} (_ : a₁ = a₂)
      {y₁ y₂ : FreeGroup X} (_ : y₁ = y₂)
      (h1 : (freeCayleyTree X).Adj a₁ y₁) (h2 : (freeCayleyTree X).Adj a₂ y₂),
      freeCayleyColor X a₁ ⟨y₁, h1⟩ = freeCayleyColor X a₂ ⟨y₂, h2⟩ := by
    rintro a _ rfl y _ rfl _ _; rfl
  let g := branchShift u hu τ hτ hfix
  induction hn : FreeGroup.norm x generalizing x with
  | zero =>
    rw [FreeGroup.norm_eq_zero.mp hn]
    exact branchShift_one hu hτ hfix
  | succ k ih =>
    have hx : x ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hn; omega
    have hxu : x ≠ u := by rintro rfl; exact hnot (inBranch_self (adj_parent hx).symm)
    have hpx_not : ¬ inBranch (parent u) u (parent x) :=
      mt (inBranch_parent_step hu hx hxu).mpr hnot
    have hnp := norm_parent_add_one hx
    have hpar : g (parent x) = parent x := ih hpx_not (by omega)
    have hloc : locPerm g (parent x) = 1 := by
      rw [locPerm_branchShift]; simp only [hpx_not, ↓reduceIte]
    have hcol := g.freeCayleyColor_apply (adj_parent hx).symm
    rw [hloc, Equiv.Perm.one_apply] at hcol
    have hce : freeCayleyColor X (g (parent x)) ⟨g x, g.map_adj.mpr (adj_parent hx).symm⟩ =
        freeCayleyColor X (g (parent x)) ⟨x, by rw [hpar]; exact (adj_parent hx).symm⟩ :=
      hcol.trans (hcol_eq hpar.symm rfl _ _)
    exact congrArg Subtype.val ((freeCayleyColor X (g (parent x))).injective hce)

lemma branchShift_apply_self {u : FreeGroup X} (hu : u ≠ 1) {τ : Equiv.Perm (X × Bool)}
    (hτ : τ ∈ alternatingGroup (X × Bool)) (hfix : τ (parentColor u hu) = parentColor u hu) :
    branchShift u hu τ hτ hfix u = u := by
  have hcol_eq : ∀ {a₁ a₂ : FreeGroup X} (_ : a₁ = a₂)
      {y₁ y₂ : FreeGroup X} (_ : y₁ = y₂)
      (h1 : (freeCayleyTree X).Adj a₁ y₁) (h2 : (freeCayleyTree X).Adj a₂ y₂),
      freeCayleyColor X a₁ ⟨y₁, h1⟩ = freeCayleyColor X a₂ ⟨y₂, h2⟩ := by
    rintro a _ rfl y _ rfl _ _; rfl
  let g := branchShift u hu τ hτ hfix
  have hpar : g (parent u) = parent u :=
    branchShift_apply_of_not_inBranch hu hτ hfix not_inBranch_base
  have hloc : locPerm g (parent u) = 1 := by
    rw [locPerm_branchShift]; simp only [not_inBranch_base, ↓reduceIte]
  have hcol := g.freeCayleyColor_apply (adj_parent hu).symm
  rw [hloc, Equiv.Perm.one_apply] at hcol
  have hce : freeCayleyColor X (g (parent u)) ⟨g u, g.map_adj.mpr (adj_parent hu).symm⟩ =
      freeCayleyColor X (g (parent u)) ⟨u, by rw [hpar]; exact (adj_parent hu).symm⟩ :=
    hcol.trans (hcol_eq hpar.symm rfl _ _)
  exact congrArg Subtype.val ((freeCayleyColor X (g (parent u))).injective hce)

lemma branchShift_mem_ballStab {u : FreeGroup X} (hu : u ≠ 1) {τ : Equiv.Perm (X × Bool)}
    (hτ : τ ∈ alternatingGroup (X × Bool)) (hfix : τ (parentColor u hu) = parentColor u hu) :
    branchShift u hu τ hτ hfix ∈ ballStab X (FreeGroup.norm u) := by
  intro x hx
  have hle : FreeGroup.norm x ≤ FreeGroup.norm u := mem_ball_iff.mp hx
  by_cases hb : inBranch (parent u) u x
  · have hge := inBranch_parent_imp_norm_ge hu hb
    have hxu : x = u := (inBranch_parent_eq_iff hu (by omega)).mp hb
    subst hxu
    exact branchShift_apply_self hu hτ hfix
  · exact branchShift_apply_of_not_inBranch hu hτ hfix hb

lemma branchShift_preserves_inBranch {u : FreeGroup X} (hu : u ≠ 1) {τ : Equiv.Perm (X × Bool)}
    (hτ : τ ∈ alternatingGroup (X × Bool)) (hfix : τ (parentColor u hu) = parentColor u hu)
    (x : FreeGroup X) :
    inBranch (parent u) u (branchShift u hu τ hτ hfix x) ↔ inBranch (parent u) u x := by
  let g := branchShift u hu τ hτ hfix
  have hp : g (parent u) = parent u :=
    branchShift_apply_of_not_inBranch hu hτ hfix not_inBranch_base
  have hself : g u = u := branchShift_apply_self hu hτ hfix
  simpa [hp, hself] using inBranch_map g.toIso (parent u) u x

lemma branchShift_mul {u : FreeGroup X} (hu : u ≠ 1) {τ₁ τ₂ : Equiv.Perm (X × Bool)}
    (hτ₁ : τ₁ ∈ alternatingGroup (X × Bool))
    (hfix₁ : τ₁ (parentColor u hu) = parentColor u hu)
    (hτ₂ : τ₂ ∈ alternatingGroup (X × Bool))
    (hfix₂ : τ₂ (parentColor u hu) = parentColor u hu) :
    branchShift u hu (τ₁ * τ₂) (mul_mem hτ₁ hτ₂) (by simp [hfix₁, hfix₂]) =
      branchShift u hu τ₁ hτ₁ hfix₁ * branchShift u hu τ₂ hτ₂ hfix₂ := by
  apply eq_of_one_and_locPerm
  · rw [branchShift_one, mul_apply, branchShift_one, branchShift_one]
  · intro x
    rw [locPerm_mul, locPerm_branchShift, locPerm_branchShift, locPerm_branchShift,
      branchShift_preserves_inBranch]
    split_ifs <;> simp

lemma branchShift_inv {u : FreeGroup X} (hu : u ≠ 1) {τ : Equiv.Perm (X × Bool)}
    (hτ : τ ∈ alternatingGroup (X × Bool)) (hfix : τ (parentColor u hu) = parentColor u hu) :
    branchShift u hu τ⁻¹ (inv_mem hτ)
        (by simpa using congrArg (fun x ↦ τ⁻¹ x) hfix.symm) =
      (branchShift u hu τ hτ hfix)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← branchShift_mul]
  apply eq_of_one_and_locPerm
  · rw [branchShift_one, one_apply]
  · intro x; rw [locPerm_branchShift, locPerm_one, inv_mul_cancel]; split_ifs <;> rfl

lemma branchShift_commutator {u : FreeGroup X} (hu : u ≠ 1) {τ₁ τ₂ : Equiv.Perm (X × Bool)}
    (hτ₁ : τ₁ ∈ alternatingGroup (X × Bool))
    (hfix₁ : τ₁ (parentColor u hu) = parentColor u hu)
    (hτ₂ : τ₂ ∈ alternatingGroup (X × Bool))
    (hfix₂ : τ₂ (parentColor u hu) = parentColor u hu) :
    branchShift u hu ⁅τ₁, τ₂⁆ (commutator_mem_alternatingGroup hτ₁ hτ₂)
      (by
        change (τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹) (parentColor u hu) = parentColor u hu
        have h1 : τ₁⁻¹ (parentColor u hu) = parentColor u hu := by
          simpa using congrArg (fun x ↦ τ₁⁻¹ x) hfix₁.symm
        have h2 : τ₂⁻¹ (parentColor u hu) = parentColor u hu := by
          simpa using congrArg (fun x ↦ τ₂⁻¹ x) hfix₂.symm
        simp [Equiv.Perm.mul_apply, h1, h2, hfix₁, hfix₂]) =
      ⁅branchShift u hu τ₁ hτ₁ hfix₁, branchShift u hu τ₂ hτ₂ hfix₂⁆ := by
  let g₁ := branchShift u hu τ₁ hτ₁ hfix₁
  let g₂ := branchShift u hu τ₂ hτ₂ hfix₂
  have hg₁_inv : g₁⁻¹ = branchShift u hu τ₁⁻¹ (inv_mem hτ₁)
      (by simpa using congrArg (fun x ↦ τ₁⁻¹ x) hfix₁.symm) :=
    (branchShift_inv hu hτ₁ hfix₁).symm
  have hg₂_inv : g₂⁻¹ = branchShift u hu τ₂⁻¹ (inv_mem hτ₂)
      (by simpa using congrArg (fun x ↦ τ₂⁻¹ x) hfix₂.symm) :=
    (branchShift_inv hu hτ₂ hfix₂).symm
  have hg1 : g₁ 1 = 1 := branchShift_one hu hτ₁ hfix₁
  have hg2 : g₂ 1 = 1 := branchShift_one hu hτ₂ hfix₂
  apply eq_of_one_and_locPerm
  · change branchShift u hu ⁅τ₁, τ₂⁆ _ _ 1 = (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) 1
    rw [branchShift_one, mul_apply, mul_apply, mul_apply, hg₂_inv, hg₁_inv,
      branchShift_one, branchShift_one, hg2, hg1]
  · intro x
    change locPerm (branchShift u hu ⁅τ₁, τ₂⁆ _ _) x =
      locPerm (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) x
    rw [locPerm_branchShift, locPerm_mul, locPerm_mul, locPerm_mul,
      hg₁_inv, hg₂_inv, locPerm_branchShift, locPerm_branchShift, locPerm_branchShift,
      locPerm_branchShift, branchShift_preserves_inBranch, branchShift_preserves_inBranch,
      branchShift_preserves_inBranch]
    by_cases hb : inBranch (parent u) u x
    · simp only [hb, ↓reduceIte]; rfl
    · simp only [hb, ↓reduceIte, mul_one]

/-! ### 5. Vertex-Transitive Conjugation by `leftTrans v` and Branch Stabilizers -/

/-- Conjugation by left translation `leftTrans v` (`v : FreeGroup X`, arbitrary parity!) as a
continuous group automorphism of `AltTreeGroup X`. -/
def conjLeftTrans (v : FreeGroup X) : AltTreeGroup X ≃* AltTreeGroup X where
  toFun g :=
    { toIso := leftTrans v * g.toIso * leftTrans v⁻¹
      preserves_parity := fun u ↦ by
        change freeGroupParity X (v * g (v⁻¹ * u)) = freeGroupParity X u
        rw [map_mul, g.preserves_parity, map_mul, map_inv]
        group
      localPerm_mem := fun u ↦ by
        rw [localPerm_mul, localPerm_mul, localPerm_freeCayleyColor_leftTrans,
          localPerm_freeCayleyColor_leftTrans, freeGroupParity_inv_eq]
        split_ifs
        · simpa [locPerm] using g.locPerm_mem (v⁻¹ * u)
        · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul]
          have hs : Equiv.Perm.sign (locPerm g (v⁻¹ * u)) = 1 :=
            (Equiv.Perm.mem_alternatingGroup).mp (g.locPerm_mem (v⁻¹ * u))
          change Equiv.Perm.sign (invLetterPerm X) * Equiv.Perm.sign (locPerm g (v⁻¹ * u)) *
            Equiv.Perm.sign (invLetterPerm X) = 1
          rw [hs, mul_one]
          exact Int.units_mul_self _ }
  invFun g :=
    { toIso := leftTrans v⁻¹ * g.toIso * leftTrans v
      preserves_parity := fun u ↦ by
        change freeGroupParity X (v⁻¹ * g (v * u)) = freeGroupParity X u
        rw [map_mul, g.preserves_parity, map_mul, map_inv]
        group
      localPerm_mem := fun u ↦ by
        rw [localPerm_mul, localPerm_mul, localPerm_freeCayleyColor_leftTrans,
          localPerm_freeCayleyColor_leftTrans, freeGroupParity_inv_eq]
        split_ifs
        · simpa [locPerm] using g.locPerm_mem (v * u)
        · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul]
          have hs : Equiv.Perm.sign (locPerm g (v * u)) = 1 :=
            (Equiv.Perm.mem_alternatingGroup).mp (g.locPerm_mem (v * u))
          change Equiv.Perm.sign (invLetterPerm X) * Equiv.Perm.sign (locPerm g (v * u)) *
            Equiv.Perm.sign (invLetterPerm X) = 1
          rw [hs, mul_one]
          exact Int.units_mul_self _ }
  left_inv g := by
    ext u
    change v⁻¹ * (v * g (v⁻¹ * (v * u))) = g u
    simp
  right_inv g := by
    ext u
    change v * (v⁻¹ * g (v * (v⁻¹ * u))) = g u
    simp
  map_mul' g₁ g₂ := by
    ext u
    change v * (g₁ (g₂ (v⁻¹ * u))) = v * g₁ (v⁻¹ * (v * g₂ (v⁻¹ * u)))
    simp

@[simp] lemma conjLeftTrans_apply (v : FreeGroup X) (g : AltTreeGroup X) (u : FreeGroup X) :
    conjLeftTrans v g u = v * g (v⁻¹ * u) := rfl

lemma conjLeftTrans_symm_eq (v : FreeGroup X) :
    (conjLeftTrans v).symm = conjLeftTrans v⁻¹ := by
  ext g u
  change v⁻¹ * g (v * u) = v⁻¹ * g (v⁻¹⁻¹ * u)
  rw [inv_inv]

lemma continuous_conjLeftTrans (v : FreeGroup X) : Continuous (conjLeftTrans v) := by
  let _ : TopologicalSpace (FreeGroup X) := ⊥
  have _ : DiscreteTopology (FreeGroup X) := discreteTopology_bot _
  rw [isInducing_eval.continuous_iff, continuous_pi_iff]
  intro u
  have h1 : Continuous (fun g : AltTreeGroup X ↦ g (v⁻¹ * u)) :=
    (continuous_apply (v⁻¹ * u)).comp isInducing_eval.continuous
  exact (continuous_of_discreteTopology (f := fun x : FreeGroup X ↦ v * x)).comp h1

lemma locPerm_conjLeftTrans (v : FreeGroup X) (g : AltTreeGroup X) (u : FreeGroup X) :
    locPerm (conjLeftTrans v g) u =
      @ite _ (freeGroupParity X v = 1) (Classical.propDecidable _)
        (locPerm g (v⁻¹ * u))
        (invLetterPerm X * locPerm g (v⁻¹ * u) * invLetterPerm X) := by
  change localPerm (freeCayleyColor X) (leftTrans v * g.toIso * leftTrans v⁻¹) u = _
  rw [localPerm_mul, localPerm_mul, localPerm_freeCayleyColor_leftTrans,
    localPerm_freeCayleyColor_leftTrans, freeGroupParity_inv_eq]
  split_ifs <;> simp [locPerm]

/-- Rigid branch stabilizer `B(u, w)`: elements of `AltTreeGroup X` acting trivially outside the
branch `T(u, w)`. -/
def branchStab (u w : FreeGroup X) : Subgroup (AltTreeGroup X) where
  carrier := {g | ∀ x, ¬ inBranch u w x → g x = x}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x hx := by rw [mul_apply, hb x hx, ha x hx]
  inv_mem' {a} ha x hx := by
    calc a⁻¹ x = a⁻¹ (a x) := by rw [ha x hx]
      _ = x := a.inv_apply_apply x

lemma mem_branchStab_iff {u w : FreeGroup X} {g : AltTreeGroup X} :
    g ∈ branchStab u w ↔ ∀ x, ¬ inBranch u w x → g x = x := Iff.rfl

lemma branchShift_mem_branchStab {u : FreeGroup X} (hu : u ≠ 1) {τ : Equiv.Perm (X × Bool)}
    (hτ : τ ∈ alternatingGroup (X × Bool)) (hfix : τ (parentColor u hu) = parentColor u hu) :
    branchShift u hu τ hτ hfix ∈ branchStab (parent u) u :=
  fun _ hnot ↦ branchShift_apply_of_not_inBranch hu hτ hfix hnot

/-- **Higman's double-commutator identity**: if `g` maps the branch `T(u, w)` disjointly off itself,
then for all `a, b ∈ branchStab u w`, `⁅⁅a, g⁆, b⁆ = ⁅a, b⁆`. -/
lemma higman_double_commutator {u w : FreeGroup X} {g : AltTreeGroup X}
    (hdisj : ∀ x, inBranch u w x → ¬ inBranch u w (g x))
    {a b : AltTreeGroup X} (ha : a ∈ branchStab u w) (hb : b ∈ branchStab u w) :
    ⁅⁅a, g⁆, b⁆ = ⁅a, b⁆ := by
  let a' : AltTreeGroup X := g * a⁻¹ * g⁻¹
  have ha'_fix : ∀ x, inBranch u w x → a' x = x := by
    intro x hx
    have hnot : ¬ inBranch u w (g⁻¹ x) := by
      intro hc
      exact hdisj (g⁻¹ x) hc (by simpa using hx)
    have hinv : a⁻¹ ∈ branchStab u w := inv_mem ha
    change g (a⁻¹ (g⁻¹ x)) = x
    rw [hinv (g⁻¹ x) hnot, g.apply_inv_apply]
  have hcomm : Commute a' b := by
    ext x
    by_cases hx : inBranch u w x
    · have hbx : inBranch u w (b x) := by
        by_contra hnot
        have h1 : b⁻¹ (b x) = b x := (inv_mem hb) (b x) hnot
        rw [b.inv_apply_apply] at h1
        exact hnot (h1 ▸ hx)
      rw [mul_apply a' b, mul_apply b a', ha'_fix (b x) hbx, ha'_fix x hx]
    · have ha'x : ¬ inBranch u w (a' x) := by
        intro hc
        have h1 : a'⁻¹ (a' x) = a' x := by
          have ha'_inv : a'⁻¹ = g * a * g⁻¹ := by simp [a', mul_assoc]
          have hnot : ¬ inBranch u w (g⁻¹ (a' x)) := by
            intro h2; exact hdisj _ h2 (by simpa using hc)
          rw [ha'_inv]
          change g (a (g⁻¹ (a' x))) = a' x
          rw [ha _ hnot, g.apply_inv_apply]
        rw [a'.inv_apply_apply] at h1
        exact hx (h1 ▸ hc)
      rw [mul_apply a' b, mul_apply b a', hb x hx, hb (a' x) ha'x]
  have hc : ⁅a, g⁆ = a * a' := by
    change a * g * a⁻¹ * g⁻¹ = a * (g * a⁻¹ * g⁻¹)
    group
  rw [hc]
  change (a * a') * b * (a * a')⁻¹ * b⁻¹ = a * b * a⁻¹ * b⁻¹
  calc (a * a') * b * (a * a')⁻¹ * b⁻¹
      = a * (a' * b) * (a'⁻¹ * a⁻¹) * b⁻¹ := by group
    _ = a * (b * a') * (a'⁻¹ * a⁻¹) * b⁻¹ := by rw [hcomm.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by group

end AltTreeGroupConstructors

end AltTreeGroup

end AltTreeGroupCore

end Group.BurgerMozes
