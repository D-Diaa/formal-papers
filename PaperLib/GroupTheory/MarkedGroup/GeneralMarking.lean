module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.Basic

/-!
# Spaces of Groups Marked by an Arbitrary Group

For any group $G$, the space $\mathfrak{G}(G)$ of *groups marked by $G$* parametrizes quotients
of $G$ by its normal subgroups, topologized via the indicator embedding into the Cantor space
$G \to \mathrm{Bool}$. This generalizes the classical Champetier–Guirardel space of $n$-marked
groups (the special case $G = F_n$) to arbitrary marking groups $G$.

## Main declarations

- `Group.MarkedBy`: the space of normal subgroups of a group $G$, with quotient abbreviation
  `Group.MarkedBy.Quotient` and constructor `Group.MarkedBy.ofHom` from a group homomorphism.
- `Group.MarkedBy.kerIndicator`: indicator map into $G \to \mathrm{Bool}$, proved to be a closed
  embedding (`Group.MarkedBy.isClosedEmbedding_kerIndicator`), equipping `Group.MarkedBy G` with
  compact, Hausdorff, totally disconnected topology (`instCompactSpace`, `instT2Space`,
  `instTotallyDisconnectedSpace`) and pointwise convergence characterization
  `Group.MarkedBy.tendsto_nhds_iff`.
- `Group.MarkedBy.Covers`: the covering partial order $M_1.\mathrm{ker} \le M_2.\mathrm{ker}$,
  proved closed in the product topology (`Group.MarkedBy.isClosed_covers`).
- `Group.MarkedBy.basicNbhd`: clopen cylinder neighborhoods $\mathfrak{V}_U(M)$ indexed by finite
  subsets $U \subseteq G$, forming a neighborhood basis (`Group.MarkedBy.isBasis_basicNbhd`).
- `Group.MarkedBy.pullbackMarking`: marker-change pullback along $\pi : G \to G'$, proved continuous
  (`Group.MarkedBy.continuous_pullbackMarking`), a closed embedding for surjective $\pi$
  (`Group.MarkedBy.isClosedEmbedding_pullbackMarking_of_surjective`), and having open range when
  $\ker \pi$ is the normal closure of a finite set
  (`Group.MarkedBy.isOpen_range_pullbackMarking_of_finite_normalClosure`).
- `Group.MarkedBy.stableKernel`: the eventual normal subgroup of a sequence of normal subgroups,
  matching the kernel of a convergent sequence (`Group.MarkedBy.ker_eq_stableKernel_of_tendsto`).
- `Group.MarkedBy.IsFiltration`, `Group.LimitGroupsOver`: antitone filtrations of marked groups and
  their closed limit-group loci (`Group.isClosed_limitGroupsOver`,
  `Group.mem_limitGroupsOver_of_tendsto`).

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u v w

open Filter Topology

namespace Group

/-- A group marked by a group $G$, recorded by the kernel of a surjective marking homomorphism
$G \twoheadrightarrow G / N$, i.e., a normal subgroup $N \trianglelefteq G$. -/
@[ext]
structure MarkedBy (G : Type u) [Group G] where
  /-- The kernel of the marking, a normal subgroup of $G$. -/
  ker : Subgroup G
  [normal : ker.Normal]

namespace MarkedBy

attribute [instance] normal

section Basic

variable {G : Type u} [Group G]

/-- The quotient group represented by a marked group $M \in \mathfrak{G}(G)$. -/
abbrev Quotient (M : MarkedBy G) : Type u :=
  G ⧸ M.ker

/-- The trivial-kernel marking of $G$ (representing the identity marking $G \to G$). -/
instance instBot : Bot (MarkedBy G) where
  bot := ⟨⊥⟩

/-- The full-kernel marking of $G$ (representing the trivial quotient $G \to 1$). -/
instance instTop : Top (MarkedBy G) where
  top := ⟨⊤⟩

/-- Definitional kernel of `⊥ : MarkedBy G`. -/
@[simp]
theorem ker_bot : (⊥ : MarkedBy G).ker = ⊥ := by rfl

/-- Definitional kernel of `⊤ : MarkedBy G`. -/
@[simp]
theorem ker_top : (⊤ : MarkedBy G).ker = ⊤ := by rfl

/-- The marked group induced by a homomorphism $\varphi : G \to H$, with kernel $\ker \varphi$. -/
def ofHom {H : Type*} [Group H] (φ : G →* H) : MarkedBy G :=
  ⟨φ.ker⟩

/-- Definitional unfolding of `Group.MarkedBy.ofHom`. -/
theorem ofHom_def {H : Type*} [Group H] (φ : G →* H) :
    ofHom φ = ⟨φ.ker⟩ := by rfl

/-- The kernel of `Group.MarkedBy.ofHom φ` is `φ.ker`. -/
@[simp]
theorem ofHom_ker {H : Type*} [Group H] (φ : G →* H) :
    (ofHom φ).ker = φ.ker := by rfl

/-- Membership in the kernel of `Group.MarkedBy.ofHom φ`. -/
theorem mem_ofHom_ker_iff {H : Type*} [Group H] {φ : G →* H} {g : G} :
    g ∈ (ofHom φ).ker ↔ φ g = 1 :=
  MonoidHom.mem_ker

/-- The indicator function of the kernel of a marked group, a point of the Cantor space
$G \to \mathrm{Bool}$. -/
noncomputable def kerIndicator (M : MarkedBy G) (g : G) : Bool := by
  classical exact decide (g ∈ M.ker)

/-- Definitional unfolding of `Group.MarkedBy.kerIndicator`. -/
theorem kerIndicator_def (M : MarkedBy G) :
    M.kerIndicator = fun g ↦ @decide (g ∈ M.ker) (Classical.propDecidable _) := by rfl

/-- `kerIndicator M g = true` iff `g ∈ M.ker`. -/
@[simp]
theorem kerIndicator_eq_true {M : MarkedBy G} {g : G} :
    M.kerIndicator g = true ↔ g ∈ M.ker := by
  classical
  simp [kerIndicator]

/-- Equality of indicator values is equivalence of kernel memberships. -/
theorem kerIndicator_eq_kerIndicator_iff {G' : Type*} [Group G']
    {M : MarkedBy G} {M' : MarkedBy G'} {g : G} {g' : G'} :
    M.kerIndicator g = M'.kerIndicator g' ↔ (g ∈ M.ker ↔ g' ∈ M'.ker) := by
  classical
  simp only [kerIndicator, decide_eq_decide]

/-- The indicator map `Group.MarkedBy.kerIndicator` is injective. -/
theorem kerIndicator_injective : Function.Injective (kerIndicator (G := G)) := by
  intro M M' h
  ext g
  rw [← kerIndicator_eq_true, h, kerIndicator_eq_true]

/-- The Cantor topology on $\mathfrak{G}(G)$, induced from the product topology on
$G \to \mathrm{Bool}$. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (MarkedBy G) :=
  TopologicalSpace.induced kerIndicator inferInstance

/-- The indicator map `Group.MarkedBy.kerIndicator` is a topological embedding. -/
theorem isEmbedding_kerIndicator : Topology.IsEmbedding (kerIndicator (G := G)) :=
  ⟨⟨rfl⟩, kerIndicator_injective⟩

/-- Evaluation of `Group.MarkedBy.kerIndicator` at a fixed element $g \in G$ is continuous. -/
theorem continuous_kerIndicator_apply (g : G) :
    Continuous fun M : MarkedBy G ↦ M.kerIndicator g :=
  (continuous_apply g).comp isEmbedding_kerIndicator.continuous

/-- The image of $\mathfrak{G}(G)$ in $G \to \mathrm{Bool}$ is closed: each subgroup and
normality axiom constrains only finitely many coordinates. -/
theorem isClosed_range_kerIndicator : IsClosed (Set.range (kerIndicator (G := G))) := by
  have hclosed (a b c : G) (P : Bool → Bool → Bool → Prop) :
      IsClosed {f : G → Bool | P (f a) (f b) (f c)} :=
    (isClosed_discrete {t : Bool × Bool × Bool | P t.1 t.2.1 t.2.2}).preimage
      (f := fun f : G → Bool ↦ (f a, f b, f c)) (by fun_prop)
  have hrange : Set.range (kerIndicator (G := G)) =
      {f | f 1 = true} ∩ (⋂ a, ⋂ b, {f | f a = true → f b = true → f (a * b⁻¹) = true}) ∩
        ⋂ a, ⋂ b, {f | f a = true → f (b * a * b⁻¹) = true} := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M, rfl⟩
      simp only [kerIndicator_eq_true]
      exact ⟨⟨M.ker.one_mem, fun a b ha hb ↦ M.ker.mul_mem ha (M.ker.inv_mem hb)⟩,
        fun a b ha ↦ M.normal.conj_mem a ha b⟩
    · rintro ⟨⟨h1, hmul⟩, hconj⟩
      let K : Subgroup G := Subgroup.ofDiv {g | f g = true} ⟨1, h1⟩
        fun a ha b hb ↦ by simpa [div_eq_mul_inv] using hmul a b ha hb
      have hmemK (g : G) : g ∈ K ↔ f g = true := Iff.rfl
      have hK : K.Normal := ⟨fun a ha b ↦ (hmemK _).2 (hconj a b ((hmemK a).1 ha))⟩
      refine ⟨⟨K⟩, funext fun g ↦ ?_⟩
      rw [Bool.eq_iff_iff, kerIndicator_eq_true]
      exact hmemK g
  rw [hrange]
  exact ((hclosed 1 1 1 fun _ _ z ↦ z = true).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      hclosed a b (a * b⁻¹) fun x y z ↦ x = true → y = true → z = true)).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      hclosed a a (b * a * b⁻¹) fun x _ z ↦ x = true → z = true)

/-- The indicator map `Group.MarkedBy.kerIndicator` is a closed embedding into
$G \to \mathrm{Bool}$. -/
theorem isClosedEmbedding_kerIndicator : Topology.IsClosedEmbedding (kerIndicator (G := G)) :=
  ⟨isEmbedding_kerIndicator, isClosed_range_kerIndicator⟩

/-- The space $\mathfrak{G}(G)$ of groups marked by $G$ is compact. -/
instance instCompactSpace : CompactSpace (MarkedBy G) :=
  isClosedEmbedding_kerIndicator.compactSpace

/-- The space $\mathfrak{G}(G)$ of groups marked by $G$ is Hausdorff. -/
instance instT2Space : T2Space (MarkedBy G) :=
  isEmbedding_kerIndicator.t2Space

/-- The space $\mathfrak{G}(G)$ of groups marked by $G$ is totally disconnected. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (MarkedBy G) :=
  isEmbedding_kerIndicator.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The set of marked groups whose kernel contains a fixed element $g \in G$ is clopen. -/
theorem isClopen_setOf_mem_ker (g : G) : IsClopen {M : MarkedBy G | g ∈ M.ker} := by
  convert (isClopen_discrete {true}).preimage (continuous_kerIndicator_apply g) using 1
  ext M
  simp

/-- Convergence in $\mathfrak{G}(G)$ is pointwise eventual agreement of kernel memberships. -/
theorem tendsto_nhds_iff {α : Type*} {f : α → MarkedBy G} {l : Filter α} {M : MarkedBy G} :
    Tendsto f l (𝓝 M) ↔ ∀ g : G, ∀ᶠ a in l, (g ∈ (f a).ker ↔ g ∈ M.ker) := by
  rw [isEmbedding_kerIndicator.tendsto_nhds_iff, tendsto_pi_nhds]
  refine forall_congr' fun g ↦ ?_
  rw [nhds_discrete, tendsto_pure]
  simp only [Function.comp_apply, kerIndicator_eq_kerIndicator_iff]

/-! ### Covering Relation -/

/-- A marked group $M_1$ *covers* $M_2$ if $M_1.\mathrm{ker} \le M_2.\mathrm{ker}$, so that the
canonical projection induces a surjective morphism of marked quotients
$G / M_1.\mathrm{ker} \twoheadrightarrow G / M_2.\mathrm{ker}$. -/
def Covers (M₁ M₂ : MarkedBy G) : Prop :=
  M₁.ker ≤ M₂.ker

/-- Definitional unfolding of `Group.MarkedBy.Covers`. -/
theorem covers_def (M₁ M₂ : MarkedBy G) :
    M₁.Covers M₂ = (M₁.ker ≤ M₂.ker) := by rfl

/-- Characterization of `Group.MarkedBy.Covers`. -/
@[simp]
theorem covers_iff {M₁ M₂ : MarkedBy G} :
    M₁.Covers M₂ ↔ M₁.ker ≤ M₂.ker := Iff.rfl

/-- Reflexivity of `Group.MarkedBy.Covers`. -/
theorem covers_refl (M : MarkedBy G) : M.Covers M :=
  le_rfl

/-- Transitivity of `Group.MarkedBy.Covers`. -/
theorem covers_trans {M₁ M₂ M₃ : MarkedBy G} (h₁₂ : M₁.Covers M₂) (h₂₃ : M₂.Covers M₃) :
    M₁.Covers M₃ :=
  h₁₂.trans h₂₃

/-- Antisymmetry of `Group.MarkedBy.Covers`. -/
theorem covers_antisymm {M₁ M₂ : MarkedBy G} (h₁₂ : M₁.Covers M₂) (h₂₁ : M₂.Covers M₁) :
    M₁ = M₂ := by
  ext g
  exact ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩

/-- The trivial-kernel marking `⊥` covers every marked group. -/
theorem covers_bot_left (M : MarkedBy G) : (⊥ : MarkedBy G).Covers M :=
  bot_le

/-- Every marked group covers the full-kernel marking `⊤`. -/
theorem covers_top_right (M : MarkedBy G) : M.Covers ⊤ :=
  le_top

/-- The covering relation is closed in $\mathfrak{G}(G) \times \mathfrak{G}(G)$. -/
theorem isClosed_covers : IsClosed {p : MarkedBy G × MarkedBy G | p.1.Covers p.2} := by
  have heq : {p : MarkedBy G × MarkedBy G | p.1.Covers p.2} =
      ⋂ g : G, {p : MarkedBy G × MarkedBy G |
        p.1.kerIndicator g = true → p.2.kerIndicator g = true} := by
    ext ⟨M₁, M₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, covers_iff, kerIndicator_eq_true]
    rfl
  rw [heq]
  refine isClosed_iInter fun g ↦ ?_
  have hcont : Continuous fun p : MarkedBy G × MarkedBy G ↦
      (p.1.kerIndicator g, p.2.kerIndicator g) :=
    ((continuous_kerIndicator_apply g).comp continuous_fst).prodMk
      ((continuous_kerIndicator_apply g).comp continuous_snd)
  exact (isClosed_discrete {q : Bool × Bool | q.1 = true → q.2 = true}).preimage hcont

/-! ### Basic Clopen Neighborhoods -/

/-- Basic cylinder neighborhood $\mathfrak{V}_U(M)$ of $M \in \mathfrak{G}(G)$ determined by a
finite subset $U \subseteq G$. -/
def basicNbhd (M : MarkedBy G) (U : Finset G) : Set (MarkedBy G) :=
  {M' : MarkedBy G | ∀ g ∈ U, g ∈ M'.ker ↔ g ∈ M.ker}

/-- Definitional unfolding of `Group.MarkedBy.basicNbhd`. -/
theorem basicNbhd_def (M : MarkedBy G) (U : Finset G) :
    M.basicNbhd U = {M' : MarkedBy G | ∀ g ∈ U, g ∈ M'.ker ↔ g ∈ M.ker} := by rfl

/-- Membership in `Group.MarkedBy.basicNbhd`. -/
@[simp]
theorem mem_basicNbhd_iff {M M' : MarkedBy G} {U : Finset G} :
    M' ∈ M.basicNbhd U ↔ ∀ g ∈ U, g ∈ M'.ker ↔ g ∈ M.ker := Iff.rfl

/-- Every marked group belongs to each of its basic neighborhoods. -/
theorem mem_basicNbhd_self (M : MarkedBy G) (U : Finset G) : M ∈ M.basicNbhd U := by
  simp

/-- Each basic neighborhood $\mathfrak{V}_U(M)$ is clopen in $\mathfrak{G}(G)$. -/
theorem isClopen_basicNbhd (M : MarkedBy G) (U : Finset G) : IsClopen (M.basicNbhd U) := by
  have heq : M.basicNbhd U =
      ⋂ g ∈ (U : Set G), {M' : MarkedBy G | M'.kerIndicator g = M.kerIndicator g} := by
    ext M'
    simp only [mem_basicNbhd_iff, Finset.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq,
      kerIndicator_eq_kerIndicator_iff]
  rw [heq]
  refine U.finite_toSet.isClopen_biInter fun g _ ↦ ?_
  exact (isClopen_discrete {M.kerIndicator g}).preimage (continuous_kerIndicator_apply g)

/-- The basic clopen neighborhoods $\mathfrak{V}_U(M)$ form a neighborhood basis at $M$. -/
theorem isBasis_basicNbhd (M : MarkedBy G) :
    (𝓝 M).HasBasis (fun _ : Finset G ↦ True) M.basicNbhd := by
  rw [Filter.hasBasis_iff]
  intro s
  constructor
  · intro hs
    rw [isEmbedding_kerIndicator.nhds_eq_comap, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, u, hu, hIu⟩ := ht
    refine ⟨hI.toFinset, trivial, ?_⟩
    intro M' hM'
    apply hts
    apply hIu
    intro g hg
    have hg' : g ∈ hI.toFinset := hI.mem_toFinset.mpr hg
    have hEq : M'.kerIndicator g = M.kerIndicator g :=
      kerIndicator_eq_kerIndicator_iff.mpr (hM' g hg')
    rw [hEq]
    exact mem_of_mem_nhds (hu g)
  · rintro ⟨U, -, hUs⟩
    exact Filter.mem_of_superset
      ((isClopen_basicNbhd M U).isOpen.mem_nhds (mem_basicNbhd_self M U)) hUs

end Basic

/-! ### Marker Change -/

section PullbackMarking

variable {G : Type u} {G' : Type v} {G'' : Type w} [Group G] [Group G'] [Group G'']

/-- Pull back a marked group along a homomorphism $\pi : G \to G'$: the kernel of $\pi_*(M)$ is
$\pi^{-1}(M.\mathrm{ker})$. -/
def pullbackMarking (π : G →* G') (M : MarkedBy G') : MarkedBy G :=
  ⟨M.ker.comap π⟩

/-- Definitional unfolding of `Group.MarkedBy.pullbackMarking`. -/
theorem pullbackMarking_def (π : G →* G') (M : MarkedBy G') :
    pullbackMarking π M = ⟨M.ker.comap π⟩ := by rfl

/-- The kernel of `Group.MarkedBy.pullbackMarking π M` is `M.ker.comap π`. -/
@[simp]
theorem pullbackMarking_ker (π : G →* G') (M : MarkedBy G') :
    (pullbackMarking π M).ker = M.ker.comap π := by rfl

/-- Membership in the kernel of `Group.MarkedBy.pullbackMarking π M`. -/
theorem mem_pullbackMarking_ker_iff {π : G →* G'} {M : MarkedBy G'} {g : G} :
    g ∈ (pullbackMarking π M).ker ↔ π g ∈ M.ker :=
  Subgroup.mem_comap

/-- Pulling back along the identity homomorphism is the identity. -/
@[simp]
theorem pullbackMarking_id (M : MarkedBy G) : pullbackMarking (MonoidHom.id G) M = M := by
  ext g
  simp

/-- Functoriality of `Group.MarkedBy.pullbackMarking`. -/
theorem pullbackMarking_comp (π : G →* G') (ψ : G' →* G'') (M : MarkedBy G'') :
    pullbackMarking π (pullbackMarking ψ M) = pullbackMarking (ψ.comp π) M := by
  ext g
  simp

/-- Marker change `Group.MarkedBy.pullbackMarking π` is continuous. -/
theorem continuous_pullbackMarking (π : G →* G') : Continuous (pullbackMarking π) := by
  refine continuous_induced_rng.2 (continuous_pi fun g ↦ ?_)
  convert continuous_kerIndicator_apply (π g) using 2 with M
  exact kerIndicator_eq_kerIndicator_iff.2 mem_pullbackMarking_ker_iff

/-- Pulling back along a surjective homomorphism $\pi : G \twoheadrightarrow G'$ is injective. -/
theorem pullbackMarking_injective_of_surjective {π : G →* G'} (hπ : Function.Surjective π) :
    Function.Injective (pullbackMarking π) := by
  intro M₁ M₂ h
  ext y
  obtain ⟨x, rfl⟩ := hπ y
  have hx := congrArg (fun M : MarkedBy G ↦ x ∈ M.ker) h
  simpa only [mem_pullbackMarking_ker_iff, eq_iff_iff] using hx

/-- Pulling back along a surjective homomorphism is a closed embedding
$\mathfrak{G}(G') \hookrightarrow \mathfrak{G}(G)$. -/
theorem isClosedEmbedding_pullbackMarking_of_surjective {π : G →* G'}
    (hπ : Function.Surjective π) :
    Topology.IsClosedEmbedding (pullbackMarking π) :=
  (continuous_pullbackMarking π).isClosedEmbedding (pullbackMarking_injective_of_surjective hπ)

/-- For a surjective homomorphism $\pi : G \twoheadrightarrow G'$, the image of
`Group.MarkedBy.pullbackMarking π` consists precisely of marked groups whose kernel contains
$\ker \pi$. -/
theorem range_pullbackMarking_of_surjective {π : G →* G'} (hπ : Function.Surjective π) :
    Set.range (pullbackMarking π) = {M : MarkedBy G | π.ker ≤ M.ker} := by
  ext M
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M', rfl⟩ g hg
    rw [mem_pullbackMarking_ker_iff, MonoidHom.mem_ker.mp hg]
    exact M'.ker.one_mem
  · intro hker
    have hnorm : (M.ker.map π).Normal := Subgroup.Normal.map M.normal π hπ
    refine ⟨⟨M.ker.map π⟩, ?_⟩
    ext g
    simp only [mem_pullbackMarking_ker_iff, Subgroup.mem_map]
    constructor
    · rintro ⟨m, hm, hmg⟩
      have hdiff : g * m⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hmg, mul_inv_cancel]
      have hmul := M.ker.mul_mem (hker hdiff) hm
      simpa [mul_assoc] using hmul
    · intro hg
      exact ⟨g, hg, rfl⟩

/-- If $\pi : G \twoheadrightarrow G'$ is surjective and $\ker \pi$ is the normal closure of a
finite subset $W \subseteq G$, then the image of `Group.MarkedBy.pullbackMarking π` is open in
$\mathfrak{G}(G)$. -/
theorem isOpen_range_pullbackMarking_of_finite_normalClosure {π : G →* G'}
    (hπ : Function.Surjective π) {W : Set G} (hW : W.Finite)
    (hker : π.ker = Subgroup.normalClosure W) :
    IsOpen (Set.range (pullbackMarking π)) := by
  rw [range_pullbackMarking_of_surjective hπ]
  have heq : {M : MarkedBy G | π.ker ≤ M.ker} = ⋂ w ∈ W, {M : MarkedBy G | w ∈ M.ker} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, hker]
    exact ⟨fun h w hw ↦ h (Subgroup.subset_normalClosure hw),
      fun h ↦ Subgroup.normalClosure_le_normal h⟩
  rw [heq]
  exact hW.isOpen_biInter fun w _ ↦ (isClopen_setOf_mem_ker w).isOpen

end PullbackMarking

/-! ### Stable Kernel -/

section StableKernel

variable {G : Type u} [Group G]

/-- The stable kernel of a sequence of subgroups $N : \mathbb{N} \to \mathrm{Subgroup}(G)$,
consisting of all $g \in G$ lying in $N_k$ for all sufficiently large $k$. -/
def stableKernel (N : ℕ → Subgroup G) : Subgroup G where
  carrier := {g : G | ∀ᶠ k in atTop, g ∈ N k}
  mul_mem' ha hb := (ha.and hb).mono fun k hk ↦ (N k).mul_mem hk.1 hk.2
  one_mem' := Eventually.of_forall fun k ↦ (N k).one_mem
  inv_mem' ha := ha.mono fun k hk ↦ (N k).inv_mem hk

/-- Definitional unfolding of the carrier of `Group.MarkedBy.stableKernel`. -/
theorem stableKernel_def (N : ℕ → Subgroup G) :
    (stableKernel N : Set G) = {g : G | ∀ᶠ k in atTop, g ∈ N k} := by rfl

/-- Membership in `Group.MarkedBy.stableKernel`. -/
@[simp]
theorem mem_stableKernel_iff {N : ℕ → Subgroup G} {g : G} :
    g ∈ stableKernel N ↔ ∀ᶠ k in atTop, g ∈ N k := Iff.rfl

/-- The stable kernel of a sequence of normal subgroups is normal. -/
instance normal_stableKernel (N : ℕ → Subgroup G) [∀ k, (N k).Normal] :
    (stableKernel N).Normal where
  conj_mem a ha b := ha.mono fun k hk ↦ (inferInstance : (N k).Normal).conj_mem a hk b

/-- If a sequence $f : \mathbb{N} \to \mathfrak{G}(G)$ converges to $M$, then $M.\mathrm{ker}$
equals the stable kernel of $k \mapsto (f k).\mathrm{ker}$. -/
theorem ker_eq_stableKernel_of_tendsto {f : ℕ → MarkedBy G} {M : MarkedBy G}
    (hf : Tendsto f atTop (𝓝 M)) :
    M.ker = stableKernel (fun k ↦ (f k).ker) := by
  ext g
  rw [mem_stableKernel_iff]
  have hev := (tendsto_nhds_iff.mp hf) g
  constructor
  · intro hg
    exact hev.mono fun k hk ↦ hk.mpr hg
  · intro hg
    obtain ⟨k, hk1, hk2⟩ := (hev.and hg).exists
    exact hk1.mp hk2

end StableKernel

end MarkedBy

/-! ### Filtrations and Limit Groups -/

section Filtration

variable {G : Type u} [Group G]

/-- A filtration of marked groups over $G$ is an antitone sequence
$\mathcal{F} : \mathbb{N} \to \mathrm{Set}(\mathfrak{G}(G))$. -/
def MarkedBy.IsFiltration (ℱ : ℕ → Set (MarkedBy G)) : Prop :=
  Antitone ℱ

/-- Definitional unfolding of `Group.MarkedBy.IsFiltration`. -/
theorem MarkedBy.isFiltration_def (ℱ : ℕ → Set (MarkedBy G)) :
    MarkedBy.IsFiltration ℱ = Antitone ℱ := by rfl

/-- Characterization of `Group.MarkedBy.IsFiltration`. -/
@[simp]
theorem MarkedBy.isFiltration_iff {ℱ : ℕ → Set (MarkedBy G)} :
    MarkedBy.IsFiltration ℱ ↔ Antitone ℱ := Iff.rfl

/-- The set of limit groups over a sequence
$\mathcal{F} : \mathbb{N} \to \mathrm{Set}(\mathfrak{G}(G))$, defined as the intersection
$\bigcap_{k \in \mathbb{N}} \overline{\mathcal{F}_k}$. -/
noncomputable def LimitGroupsOver (ℱ : ℕ → Set (MarkedBy G)) : Set (MarkedBy G) :=
  ⋂ k : ℕ, closure (ℱ k)

/-- Definitional unfolding of `Group.LimitGroupsOver`. -/
theorem limitGroupsOver_def (ℱ : ℕ → Set (MarkedBy G)) :
    LimitGroupsOver ℱ = ⋂ k : ℕ, closure (ℱ k) := by rfl

/-- Membership in `Group.LimitGroupsOver`. -/
@[simp]
theorem mem_limitGroupsOver_iff {ℱ : ℕ → Set (MarkedBy G)} {M : MarkedBy G} :
    M ∈ LimitGroupsOver ℱ ↔ ∀ k : ℕ, M ∈ closure (ℱ k) :=
  Set.mem_iInter

/-- The set of limit groups over any sequence $\mathcal{F}$ is closed in $\mathfrak{G}(G)$. -/
theorem isClosed_limitGroupsOver (ℱ : ℕ → Set (MarkedBy G)) :
    IsClosed (LimitGroupsOver ℱ) :=
  isClosed_iInter fun _ ↦ isClosed_closure

/-- If $\mathcal{F}$ is a filtration and $f_k \in \mathcal{F}_k$ converges to $M$, then
$M \in \mathrm{LimitGroupsOver}(\mathcal{F})$. -/
theorem mem_limitGroupsOver_of_tendsto {ℱ : ℕ → Set (MarkedBy G)} (hℱ : MarkedBy.IsFiltration ℱ)
    {f : ℕ → MarkedBy G} {M : MarkedBy G} (hf : ∀ k, f k ∈ ℱ k)
    (htend : Tendsto f atTop (𝓝 M)) :
    M ∈ LimitGroupsOver ℱ := by
  rw [mem_limitGroupsOver_iff]
  intro k
  refine mem_closure_of_tendsto htend ?_
  rw [eventually_atTop]
  exact ⟨k, fun n hn ↦ hℱ hn (hf n)⟩

end Filtration

/-! ### Concrete Witnesses on `Multiplicative ℤ` -/

section Witnesses

/-- In $\mathfrak{G}(\mathbb{Z})$, the trivial-kernel marking `⊥` and full-kernel marking `⊤` are
distinct. -/
theorem bot_ne_top_markedBy_int : (⊥ : MarkedBy (Multiplicative ℤ)) ≠ ⊤ := by
  intro h
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ (⊥ : MarkedBy (Multiplicative ℤ)).ker := by
    rw [h]
    exact Subgroup.mem_top _
  rw [MarkedBy.ker_bot, Subgroup.mem_bot] at hmem
  have h1 : (1 : ℤ) = 0 := by simpa using congrArg Multiplicative.toAdd hmem
  exact one_ne_zero h1

/-- In $\mathfrak{G}(\mathbb{Z})$, `⊥` covers `⊤`. -/
theorem bot_covers_top_markedBy_int :
    (⊥ : MarkedBy (Multiplicative ℤ)).Covers ⊤ :=
  MarkedBy.covers_bot_left ⊤

/-- In $\mathfrak{G}(\mathbb{Z})$, `⊤` does not cover `⊥`. -/
theorem not_top_covers_bot_markedBy_int :
    ¬ (⊤ : MarkedBy (Multiplicative ℤ)).Covers ⊥ := by
  intro h
  exact bot_ne_top_markedBy_int (MarkedBy.covers_antisymm bot_covers_top_markedBy_int h)

end Witnesses

end Group
