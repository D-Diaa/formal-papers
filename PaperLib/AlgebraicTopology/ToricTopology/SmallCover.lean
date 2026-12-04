module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Manifold
public import PaperLib.AlgebraicTopology.ToricTopology.DualCharacteristicMap
public import PaperLib.AlgebraicTopology.ToricTopology.QuasitoricBasis
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.Instances.Int

/-!
# Davis--Januszkiewicz Small Covers, Real Loci of Quasitoric Manifolds, and Nerve Reconstruction

Given a topological space $X$ with a finite family of facets $F : \iota \to \mathrm{Set}\,X$ and a
mod-$2$ characteristic linear map $\lambda : (\mathbb{Z}/2\mathbb{Z})^\iota \to
(\mathbb{Z}/2\mathbb{Z})^\kappa$, this module constructs the Davis--Januszkiewicz small-cover
quotient `TopologicalSpace.SmallCoverManifold F lam`, establishes its continuous
$(\mathbb{Z}^\times)^\kappa$-action, compactness, Hausdorffness under closed facets, orbit
homeomorphism with $X$, and exact stabilizer subgroups, defines the conjugation involution
`TopologicalSpace.quasitoricConj` on `QuasitoricManifold F Λ` and identifies its fixed-point locus
weakly equivariantly with `SmallCoverManifold F Λ.modTwoReduction` under unimodular splitting and
closed facets, reconstructs the facet nerve `P.geomNerve` of any compact simple $H$-polytope up to
isomorphism from the $(\mathbb{Z}^\times)^n$-equivariant topology of its small cover, and deduces
the quasitoric realizability obstruction for small covers homeomorphic to conjugation-fixed loci of
quasitoric manifolds.

## Main declarations

- `TopologicalSpace.faceSignSubgroup`, `TopologicalSpace.smallCoverSetoid`,
  `TopologicalSpace.SmallCoverManifold`, `TopologicalSpace.smallCoverMk`,
  `TopologicalSpace.smallCoverOrbitProj`, `TopologicalSpace.instMulActionSmallCoverManifold`,
  `TopologicalSpace.instContinuousSMulSmallCoverManifold`,
  `TopologicalSpace.instCompactSpaceSmallCoverManifold`,
  `TopologicalSpace.t2Space_smallCoverManifold`, `TopologicalSpace.smallCoverOrbitHomeomorph`,
  `TopologicalSpace.stabilizer_smallCoverMk`: Davis--Januszkiewicz small-cover quotient, action,
  orbit space, and stabilizer formula.
- `TopologicalSpace.quasitoricConj`, `TopologicalSpace.quasitoricConj_smul`,
  `TopologicalSpace.instMulActionIntUnitsFixedPointsQuasitoricConj`,
  `TopologicalSpace.instContinuousSMulIntUnitsFixedPointsQuasitoricConj`,
  `TopologicalSpace.quasitoricConjFixedWeakEquivariantHomeomorph`,
  `TopologicalSpace.polytopeQuasitoricConjFixedWeakEquivariantHomeomorph`: torus conjugation on
  `QuasitoricManifold` and weakly equivariant homeomorphism between its fixed-point locus and
  `SmallCoverManifold F Λ.modTwoReduction`.
- `TopologicalSpace.eq_and_exists_geomNerve_equiv_of_smallCoverWeakEquivariantHomeomorph`,
  `TopologicalSpace.exists_unimodularlySplit_of_weakEquivariantHomeomorph_quasitoricConjFixed`:
  orbit-strata nerve reconstruction for compact simple $H$-polytopes and quasitoric realizability
  obstruction, together with concrete `Nontrivial` witnesses.
-/

@[expose] public section

namespace TopologicalSpace

/-! ### 1. Face Sign Subgroups and Davis--Januszkiewicz `SmallCoverManifold` -/

section FaceSignSubgroup
variable {ι κ : Type*}

/-- `LinearMap.intUnitsHom` is continuous over any `[Fintype ι]`. -/
@[fun_prop] theorem continuous_intUnitsHom [Finite ι]
    (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    Continuous lam.intUnitsHom :=
  continuous_of_discreteTopology

/-- Face sign subgroup $G_S(\lambda) = \widetilde{\Theta}_\lambda((\mathbb{Z}^\times)^S) \le
(\mathbb{Z}^\times)^\kappa$ associated to a facet index subset $S \subseteq \iota$ and mod-$2$
characteristic linear map $\lambda$. -/
def faceSignSubgroup (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (S : Set ι) :
    Subgroup (κ → ℤˣ) :=
  (Subgroup.piCoord (fun _ : ι ↦ ℤˣ) S).map lam.intUnitsHom

lemma faceSignSubgroup_def (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (S : Set ι) :
    faceSignSubgroup lam S = (Subgroup.piCoord (fun _ : ι ↦ ℤˣ) S).map lam.intUnitsHom := rfl

@[simp, grind =] lemma mem_faceSignSubgroup_iff
    {lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)} {S : Set ι} {ε : κ → ℤˣ} :
    ε ∈ faceSignSubgroup lam S ↔
      ∃ δ ∈ Subgroup.piCoord (fun _ : ι ↦ ℤˣ) S, lam.intUnitsHom δ = ε :=
  Subgroup.mem_map

/-- Monotonicity of `TopologicalSpace.faceSignSubgroup` in $S \subseteq T$. -/
theorem faceSignSubgroup_mono (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    {S T : Set ι} (hST : S ⊆ T) :
    faceSignSubgroup lam S ≤ faceSignSubgroup lam T :=
  Subgroup.map_mono (Subgroup.piCoord_mono hST)

/-- On the empty facet set, `faceSignSubgroup lam ∅` is `⊥`. -/
@[simp] theorem faceSignSubgroup_empty (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    faceSignSubgroup lam ∅ = ⊥ := by
  rw [faceSignSubgroup_def, Subgroup.piCoord_empty, Subgroup.map_bot]

/-- Every face sign subgroup `faceSignSubgroup lam S` is finite, hence compact in `(κ → ℤˣ)`. -/
theorem isCompact_faceSignSubgroup [Finite ι] (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (S : Set ι) : IsCompact (faceSignSubgroup lam S : Set (κ → ℤˣ)) := by
  rw [faceSignSubgroup_def, Subgroup.coe_map]
  exact ((Set.toFinite (Subgroup.piCoord (fun _ : ι ↦ ℤˣ) S : Set (ι → ℤˣ))).image _).isCompact

/-- Every face sign subgroup `faceSignSubgroup lam S` is closed in `(κ → ℤˣ)`. -/
theorem isClosed_faceSignSubgroup [Finite ι] (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (S : Set ι) : IsClosed (faceSignSubgroup lam S : Set (κ → ℤˣ)) :=
  (isCompact_faceSignSubgroup lam S).isClosed

end FaceSignSubgroup

section SmallCoverQuotient
variable {X ι κ : Type*}

/-- Davis--Januszkiewicz equivalence relation on $X \times (\mathbb{Z}^\times)^\kappa$:
$(x, \varepsilon) \sim (y, \delta)$ iff $x = y$ and
$\varepsilon \delta^{-1} \in G_{\mathrm{active}(x)}(\lambda)$. -/
def smallCoverSetoid (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    Setoid (X × (κ → ℤˣ)) where
  r p q := p.1 = q.1 ∧ p.2 * q.2⁻¹ ∈ faceSignSubgroup lam (activeFacetSet F p.1)
  iseqv :=
    { refl := fun p ↦ ⟨rfl, by simp⟩
      symm := fun {p q} ⟨hx, hε⟩ ↦ ⟨hx.symm, by
        rw [← hx]
        have hinv : (p.2 * q.2⁻¹)⁻¹ = q.2 * p.2⁻¹ := by simp [mul_inv_rev]
        exact hinv ▸ (faceSignSubgroup lam (activeFacetSet F p.1)).inv_mem hε⟩
      trans := fun {p q r} ⟨hx, h₁⟩ ⟨hy, h₂⟩ ↦ ⟨hx.trans hy, by
        rw [← hx] at h₂
        have hmul : (p.2 * q.2⁻¹) * (q.2 * r.2⁻¹) = p.2 * r.2⁻¹ := by group
        exact hmul ▸ (faceSignSubgroup lam (activeFacetSet F p.1)).mul_mem h₁ h₂⟩ }

lemma smallCoverSetoid_def (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (p q : X × (κ → ℤˣ)) :
    (smallCoverSetoid F lam).r p q =
      (p.1 = q.1 ∧ p.2 * q.2⁻¹ ∈ faceSignSubgroup lam (activeFacetSet F p.1)) := rfl

@[simp] lemma smallCoverSetoid_iff {F : ι → Set X} {lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)}
    {p q : X × (κ → ℤˣ)} :
    (smallCoverSetoid F lam).r p q ↔
      p.1 = q.1 ∧ p.2 * q.2⁻¹ ∈ faceSignSubgroup lam (activeFacetSet F p.1) := Iff.rfl

/-- Davis--Januszkiewicz small-cover space $M_{\mathbb{R}}(F, \lambda) =
(X \times (\mathbb{Z}^\times)^\kappa) / {\sim}$. -/
def SmallCoverManifold (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) : Type _ :=
  Quotient (smallCoverSetoid F lam)

lemma smallCoverManifold_def (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    SmallCoverManifold F lam = Quotient (smallCoverSetoid F lam) := rfl

/-- Quotient topology on `TopologicalSpace.SmallCoverManifold F lam`. -/
instance instTopologicalSpaceSmallCoverManifold [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    TopologicalSpace (SmallCoverManifold F lam) :=
  inferInstanceAs (TopologicalSpace (Quotient (smallCoverSetoid F lam)))

/-- Canonical quotient map $X \times (\mathbb{Z}^\times)^\kappa \to M_{\mathbb{R}}(F, \lambda)$. -/
def smallCoverMk (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (x : X) (ε : κ → ℤˣ) : SmallCoverManifold F lam :=
  Quotient.mk (smallCoverSetoid F lam) (x, ε)

lemma smallCoverMk_def (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (x : X) (ε : κ → ℤˣ) :
    smallCoverMk F lam x ε = Quotient.mk (smallCoverSetoid F lam) (x, ε) := rfl

/-- Equality criterion for points in `TopologicalSpace.SmallCoverManifold F lam`. -/
@[simp, grind =] theorem smallCoverMk_eq_iff {F : ι → Set X}
    {lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)} {x y : X} {ε δ : κ → ℤˣ} :
    smallCoverMk F lam x ε = smallCoverMk F lam y δ ↔
      x = y ∧ ε * δ⁻¹ ∈ faceSignSubgroup lam (activeFacetSet F x) :=
  Quotient.eq (r := smallCoverSetoid F lam)

/-- Surjectivity of `smallCoverMk F lam`. -/
theorem smallCoverMk_surjective (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    Function.Surjective (fun p : X × (κ → ℤˣ) ↦ smallCoverMk F lam p.1 p.2) :=
  Quotient.mk_surjective

/-- Induction principle on `SmallCoverManifold F lam` via representatives `(x, ε)`. -/
@[elab_as_elim] theorem smallCoverManifold_inductionOn {F : ι → Set X}
    {lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)} {motive : SmallCoverManifold F lam → Prop}
    (p : SmallCoverManifold F lam)
    (h : ∀ (x : X) (ε : κ → ℤˣ), motive (smallCoverMk F lam x ε)) : motive p :=
  Quotient.inductionOn' p fun ⟨x, ε⟩ ↦ h x ε

/-- `fun p ↦ smallCoverMk F lam p.1 p.2` is a quotient map. -/
theorem isQuotientMap_smallCoverMk [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    Topology.IsQuotientMap (fun p : X × (κ → ℤˣ) ↦ smallCoverMk F lam p.1 p.2) :=
  isQuotientMap_quotient_mk'

/-- Continuity of `fun p ↦ smallCoverMk F lam p.1 p.2`. -/
@[fun_prop] theorem continuous_smallCoverMk [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    Continuous (fun p : X × (κ → ℤˣ) ↦ smallCoverMk F lam p.1 p.2) :=
  (isQuotientMap_smallCoverMk F lam).continuous

/-- Orbit projection $\pi_{\mathbb{R}} : M_{\mathbb{R}}(F, \lambda) \to X$ sending `[x, ε]` to
`x`. -/
def smallCoverOrbitProj (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    SmallCoverManifold F lam → X :=
  Quotient.lift Prod.fst fun _ _ h ↦ h.1

lemma smallCoverOrbitProj_def (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    smallCoverOrbitProj F lam =
      Quotient.lift Prod.fst (fun _ _ (h : (smallCoverSetoid F lam).r _ _) ↦ h.1) := rfl

@[simp, grind =] lemma smallCoverOrbitProj_mk (F : ι → Set X)
    (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (x : X) (ε : κ → ℤˣ) :
    smallCoverOrbitProj F lam (smallCoverMk F lam x ε) = x := rfl

/-- `smallCoverOrbitProj F lam` is continuous. -/
@[fun_prop] theorem continuous_smallCoverOrbitProj [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    Continuous (smallCoverOrbitProj F lam) :=
  continuous_quot_lift _ continuous_fst

/-- `smallCoverOrbitProj F lam` is surjective. -/
theorem smallCoverOrbitProj_surjective (F : ι → Set X)
    (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    Function.Surjective (smallCoverOrbitProj F lam) :=
  fun x ↦ ⟨smallCoverMk F lam x 1, rfl⟩

/-- Left `(κ → ℤˣ)` scalar multiplication on `SmallCoverManifold F lam`. -/
instance instSMulSmallCoverManifold (F : ι → Set X)
    (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    SMul (κ → ℤˣ) (SmallCoverManifold F lam) where
  smul g := Quotient.lift (fun p : X × (κ → ℤˣ) ↦ smallCoverMk F lam p.1 (g * p.2))
    fun ⟨_, ε⟩ ⟨_, δ⟩ ⟨hxy, hεδ⟩ ↦ smallCoverMk_eq_iff.mpr ⟨hxy, by
      have hcomm : (g * ε) * (g * δ)⁻¹ = ε * δ⁻¹ := by
        rw [mul_inv_rev, mul_comm δ⁻¹, mul_comm g ε, mul_assoc, mul_inv_cancel_left]
      rwa [hcomm]⟩

@[simp, grind =] lemma smul_smallCoverMk (F : ι → Set X)
    (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (g : κ → ℤˣ) (x : X) (ε : κ → ℤˣ) :
    g • smallCoverMk F lam x ε = smallCoverMk F lam x (g * ε) := rfl

/-- Associative unital action of `(κ → ℤˣ)` on `SmallCoverManifold F lam`. -/
instance instMulActionSmallCoverManifold (F : ι → Set X)
    (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    MulAction (κ → ℤˣ) (SmallCoverManifold F lam) where
  one_smul p := by induction p using smallCoverManifold_inductionOn with | h _ _ => simp
  mul_smul g h p := by
    induction p using smallCoverManifold_inductionOn with | h _ _ => simp [mul_assoc]

/-- `smallCoverOrbitProj F lam` is invariant under `(κ → ℤˣ)`. -/
@[simp, grind =] theorem smallCoverOrbitProj_smul (F : ι → Set X)
    (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (g : κ → ℤˣ) (p : SmallCoverManifold F lam) :
    smallCoverOrbitProj F lam (g • p) = smallCoverOrbitProj F lam p := by
  induction p using smallCoverManifold_inductionOn with | h _ _ => rfl

/-- Jointly continuous `(κ → ℤˣ)`-action on `SmallCoverManifold F lam`. -/
instance instContinuousSMulSmallCoverManifold [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    ContinuousSMul (κ → ℤˣ) (SmallCoverManifold F lam) where
  continuous_smul := by
    refine (isQuotientMap_smallCoverMk F lam).continuous_lift_prod_right ?_
    have hcomp : (fun p : (κ → ℤˣ) × (X × (κ → ℤˣ)) ↦
        p.1 • smallCoverMk F lam p.2.1 p.2.2) =
        (fun q : X × (κ → ℤˣ) ↦ smallCoverMk F lam q.1 q.2) ∘
          fun p : (κ → ℤˣ) × (X × (κ → ℤˣ)) ↦ (p.2.1, p.1 * p.2.2) := funext fun _ ↦ rfl
    rw [hcomp]
    exact (continuous_smallCoverMk F lam).comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.mul (continuous_snd.comp continuous_snd)))

/-- Over a compact base space `X`, `SmallCoverManifold F lam` is compact. -/
instance instCompactSpaceSmallCoverManifold [TopologicalSpace X] [CompactSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    CompactSpace (SmallCoverManifold F lam) :=
  inferInstanceAs (CompactSpace (Quotient (smallCoverSetoid F lam)))

/-- Closedness of the Davis--Januszkiewicz small-cover equivalence relation over Hausdorff `X` with
closed facets. -/
theorem isClosed_smallCoverSetoid [TopologicalSpace X] [T2Space X] [Finite ι]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    IsClosed {p : (X × (κ → ℤˣ)) × (X × (κ → ℤˣ)) | (smallCoverSetoid F lam).r p.1 p.2} := by
  classical
  cases nonempty_fintype ι
  have hunion : {p : (X × (κ → ℤˣ)) × (X × (κ → ℤˣ)) | (smallCoverSetoid F lam).r p.1 p.2} =
      ⋃ S : Finset ι, {p : (X × (κ → ℤˣ)) × (X × (κ → ℤˣ)) |
        p.1.1 = p.2.1 ∧ (∀ i ∈ S, p.1.1 ∈ F i) ∧
          p.1.2 * p.2.2⁻¹ ∈ faceSignSubgroup lam (S : Set ι)} := by
    ext ⟨⟨x, ε⟩, ⟨y, δ⟩⟩
    simp only [Set.mem_ofPred_eq, smallCoverSetoid_iff, Set.mem_iUnion]
    refine ⟨fun ⟨hxy, hεδ⟩ ↦ ⟨(activeFacetSet F x).toFinite.toFinset, hxy,
        fun i hi ↦ ((activeFacetSet F x).toFinite.mem_toFinset).mp hi,
        by rwa [Set.Finite.coe_toFinset]⟩,
      fun ⟨S, hxy, hS, hεδ⟩ ↦ ⟨hxy, faceSignSubgroup_mono lam (fun i hi ↦ hS i hi) hεδ⟩⟩
  rw [hunion]
  refine isClosed_iUnion_of_finite fun S ↦ ?_
  have hsplit : {p : (X × (κ → ℤˣ)) × (X × (κ → ℤˣ)) |
      p.1.1 = p.2.1 ∧ (∀ i ∈ S, p.1.1 ∈ F i) ∧
        p.1.2 * p.2.2⁻¹ ∈ faceSignSubgroup lam (S : Set ι)} =
      {p | p.1.1 = p.2.1} ∩ (⋂ i ∈ S, {p | p.1.1 ∈ F i}) ∩
        {p | p.1.2 * p.2.2⁻¹ ∈ faceSignSubgroup lam (S : Set ι)} := by ext p; simp [and_assoc]
  rw [hsplit]
  exact ((isClosed_eq (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).inter
    (isClosed_biInter fun i _ ↦ (hF i).preimage (continuous_fst.comp continuous_fst))).inter
    ((isClosed_faceSignSubgroup lam (S : Set ι)).preimage
      ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd).inv))

/-- Over a compact Hausdorff base space `X` with closed facets, `SmallCoverManifold F lam` is
Hausdorff (`T2Space`). -/
theorem t2Space_smallCoverManifold [TopologicalSpace X] [CompactSpace X] [T2Space X] [Finite ι]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    T2Space (SmallCoverManifold F lam) := by
  let s := smallCoverSetoid F lam
  have hs := isClosed_smallCoverSetoid hF lam
  have hclosed_mk : IsClosedMap (Quotient.mk s) := fun C hC ↦ by
    rw [← (isQuotientMap_quotient_mk' (s := s)).isClosed_preimage]
    change IsClosed (Quotient.mk s ⁻¹' (Quotient.mk s '' C))
    have hpre : Quotient.mk s ⁻¹' (Quotient.mk s '' C) =
        Prod.snd '' ({p : (X × (κ → ℤˣ)) × (X × (κ → ℤˣ)) | s p.1 p.2} ∩ (C ×ˢ Set.univ)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_image, Quotient.eq,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨(x, y), ⟨hxy, hx⟩, rfl⟩,
        fun ⟨⟨x, _⟩, ⟨hxy, hx⟩, hy⟩ ↦ ⟨x, hx, hy ▸ hxy⟩⟩
    rw [hpre]
    exact ((hs.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed
  refine ⟨fun a b hab ↦ ?_⟩
  induction a using Quotient.inductionOn' with | h x => ?_
  induction b using Quotient.inductionOn' with | h y => ?_
  have hA : IsClosed {z | s x z} := hs.preimage (continuous_const.prodMk continuous_id)
  have hB : IsClosed {z | s y z} := hs.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hA.isCompact
    hB.isCompact (Set.disjoint_left.mpr fun z hxz hyz ↦
      hab (Quotient.sound (s.trans hxz (s.symm hyz))))
  refine ⟨(Quotient.mk s '' Uᶜ)ᶜ, (Quotient.mk s '' Vᶜ)ᶜ,
    (hclosed_mk Uᶜ hU.isClosed_compl).isOpen_compl, (hclosed_mk Vᶜ hV.isClosed_compl).isOpen_compl,
    fun ⟨u, hu, hux⟩ ↦ hu (hAU (s.symm (Quotient.exact hux))),
    fun ⟨v, hv, hvy⟩ ↦ hv (hBV (s.symm (Quotient.exact hvy))),
    Set.disjoint_left.mpr fun c hcU hcV ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective c
  exact Set.disjoint_left.mp hUV (by_contra fun hz ↦ hcU ⟨z, hz, rfl⟩)
    (by_contra fun hz ↦ hcV ⟨z, hz, rfl⟩)

/-- Fibers of `smallCoverOrbitProj F lam` coincide with `(κ → ℤˣ)`-orbits. -/
theorem smallCoverOrbitProj_eq_iff_orbitRel {F : ι → Set X}
    {lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)} {p q : SmallCoverManifold F lam} :
    smallCoverOrbitProj F lam p = smallCoverOrbitProj F lam q ↔
      MulAction.orbitRel (κ → ℤˣ) (SmallCoverManifold F lam) p q := by
  induction p using smallCoverManifold_inductionOn with | h x ε => ?_
  induction q using smallCoverManifold_inductionOn with | h y δ => ?_
  rw [smallCoverOrbitProj_mk, smallCoverOrbitProj_mk, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  refine ⟨fun hxy ↦ ⟨ε * δ⁻¹, by subst hxy; simp [smul_smallCoverMk]⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  simpa [smallCoverOrbitProj_smul] using congrArg (smallCoverOrbitProj F lam) hg.symm

/-- Canonical orbit-space homeomorphism
$M_{\mathbb{R}}(F, \lambda) / (\mathbb{Z}^\times)^\kappa \simeq_{\mathrm{t}} X$. -/
def smallCoverOrbitHomeomorph [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    MulAction.orbitRel.Quotient (κ → ℤˣ) (SmallCoverManifold F lam) ≃ₜ X where
  toFun := Quotient.lift (smallCoverOrbitProj F lam) fun _ _ h ↦
    smallCoverOrbitProj_eq_iff_orbitRel.mpr h
  invFun x := Quotient.mk'' (smallCoverMk F lam x 1)
  left_inv := Quotient.ind fun p ↦ Quotient.sound <|
    smallCoverOrbitProj_eq_iff_orbitRel.mp
      (smallCoverOrbitProj_mk F lam (smallCoverOrbitProj F lam p) 1)
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ (continuous_smallCoverOrbitProj F lam)
  continuous_invFun := continuous_quot_mk.comp
    ((continuous_smallCoverMk F lam).comp (continuous_id.prodMk continuous_const))

lemma smallCoverOrbitHomeomorph_def [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    (smallCoverOrbitHomeomorph F lam : _ → X) =
      Quotient.lift (smallCoverOrbitProj F lam)
        (fun _ _ h ↦ smallCoverOrbitProj_eq_iff_orbitRel.mpr h) := rfl

@[simp, grind =] lemma smallCoverOrbitHomeomorph_mk [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (p : SmallCoverManifold F lam) :
    smallCoverOrbitHomeomorph F lam (Quotient.mk'' p) = smallCoverOrbitProj F lam p := rfl

@[simp, grind =] lemma smallCoverOrbitHomeomorph_symm_apply [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (x : X) :
    (smallCoverOrbitHomeomorph F lam).symm x = Quotient.mk'' (smallCoverMk F lam x 1) := rfl

/-- `smallCoverOrbitProj F lam` is a topological quotient map. -/
theorem isQuotientMap_smallCoverOrbitProj [TopologicalSpace X]
    (F : ι → Set X) (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    Topology.IsQuotientMap (smallCoverOrbitProj F lam) :=
  (smallCoverOrbitHomeomorph F lam).isQuotientMap.comp isQuotientMap_quot_mk

/-- Exact `(κ → ℤˣ)`-stabilizer formula on `SmallCoverManifold F lam`. -/
@[simp, grind =] theorem stabilizer_smallCoverMk (F : ι → Set X)
    (lam : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (x : X) (ε : κ → ℤˣ) :
    MulAction.stabilizer (κ → ℤˣ) (smallCoverMk F lam x ε) =
      faceSignSubgroup lam (activeFacetSet F x) := by
  ext g
  simp [MulAction.mem_stabilizer_iff, smul_smallCoverMk, smallCoverMk_eq_iff,
    mul_inv_cancel_right]

end SmallCoverQuotient

/-! ### 2. Conjugation on `QuasitoricManifold` and Fixed-Point Identification -/

section QuasitoricConjugation
variable {X ι κ : Type*} [TopologicalSpace X] [Fintype ι]

/-- Torus conjugation homeomorphism on `QuasitoricManifold F Λ` sending
`quasitoricMk F Λ x t ↦ quasitoricMk F Λ x t⁻¹`. -/
noncomputable def quasitoricConj (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    QuasitoricManifold F Λ ≃ₜ QuasitoricManifold F Λ where
  toFun := Quotient.lift (fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 p.2⁻¹)
    fun ⟨x, t⟩ ⟨_, s⟩ ⟨hxy, hts⟩ ↦ quasitoricMk_eq_iff.mpr ⟨hxy, by
      dsimp at hts ⊢
      have hinv : t⁻¹ * (s⁻¹)⁻¹ = (t * s⁻¹)⁻¹ := by rw [mul_inv_rev, mul_comm]
      rw [hinv]; exact (faceSubtorus Λ (activeFacetSet F x)).inv_mem hts⟩
  invFun := Quotient.lift (fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 p.2⁻¹)
    fun ⟨x, t⟩ ⟨_, s⟩ ⟨hxy, hts⟩ ↦ quasitoricMk_eq_iff.mpr ⟨hxy, by
      dsimp at hts ⊢
      have hinv : t⁻¹ * (s⁻¹)⁻¹ = (t * s⁻¹)⁻¹ := by rw [mul_inv_rev, mul_comm]
      rw [hinv]; exact (faceSubtorus Λ (activeFacetSet F x)).inv_mem hts⟩
  left_inv p := by
    induction p using quasitoricManifold_inductionOn with | h x t =>
      change quasitoricMk F Λ x (t⁻¹)⁻¹ = _; rw [inv_inv]
  right_inv p := by
    induction p using quasitoricManifold_inductionOn with | h x t =>
      change quasitoricMk F Λ x (t⁻¹)⁻¹ = _; rw [inv_inv]
  continuous_toFun := continuous_quot_lift _ ((continuous_quasitoricMk F Λ).comp
    (continuous_fst.prodMk continuous_snd.inv))
  continuous_invFun := continuous_quot_lift _ ((continuous_quasitoricMk F Λ).comp
    (continuous_fst.prodMk continuous_snd.inv))

@[simp, grind =] lemma quasitoricConj_mk (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (x : X) (t : κ → Circle) :
    quasitoricConj F Λ (quasitoricMk F Λ x t) = quasitoricMk F Λ x t⁻¹ := rfl

/-- `quasitoricConj F Λ` is self-inverse. -/
@[simp] theorem quasitoricConj_symm (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    (quasitoricConj F Λ).symm = quasitoricConj F Λ := rfl

/-- `quasitoricConj F Λ` is an involution. -/
theorem quasitoricConj_involutive (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Function.Involutive (quasitoricConj F Λ) :=
  (quasitoricConj F Λ).left_inv

@[simp] theorem quasitoricConj_apply_quasitoricConj (F : ι → Set X)
    (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (p : QuasitoricManifold F Λ) :
    quasitoricConj F Λ (quasitoricConj F Λ p) = p :=
  quasitoricConj_involutive F Λ p

/-- Anti-equivariance of `quasitoricConj F Λ` with respect to the `(κ → Circle)`-action. -/
@[simp, grind =] theorem quasitoricConj_smul (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (g : κ → Circle) (p : QuasitoricManifold F Λ) :
    quasitoricConj F Λ (g • p) = g⁻¹ • quasitoricConj F Λ p := by
  induction p using quasitoricManifold_inductionOn with | h x t =>
    simp [smul_quasitoricMk, mul_inv_rev, mul_comm]

/-- `quasitoricConj F Λ` preserves `quasitoricOrbitProj F Λ`. -/
@[simp, grind =] theorem quasitoricOrbitProj_quasitoricConj (F : ι → Set X)
    (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (p : QuasitoricManifold F Λ) :
    quasitoricOrbitProj F Λ (quasitoricConj F Λ p) = quasitoricOrbitProj F Λ p := by
  induction p using quasitoricManifold_inductionOn with | h _ _ => rfl

private lemma intUnitsToCircle_inv_eq_self (u : ℤˣ) :
    (intUnitsToCircle u)⁻¹ = intUnitsToCircle u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> ext <;> simp

/-- Action of `(κ → ℤˣ)` on `Function.fixedPoints (quasitoricConj F Λ)` restricted from the
2-torsion subgroup of `(κ → Circle)`. -/
noncomputable instance instSMulIntUnitsFixedPointsQuasitoricConj
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    SMul (κ → ℤˣ) (Function.fixedPoints (quasitoricConj F Λ)) where
  smul ε p := ⟨(fun j ↦ intUnitsToCircle (ε j)) • p.1, by
    have hp : quasitoricConj F Λ p.1 = p.1 := p.2
    change quasitoricConj F Λ ((fun j ↦ intUnitsToCircle (ε j)) • p.1) =
      (fun j ↦ intUnitsToCircle (ε j)) • p.1
    rw [quasitoricConj_smul, hp]
    exact congrArg (fun g : κ → Circle ↦ g • p.1)
      (funext fun j ↦ intUnitsToCircle_inv_eq_self (ε j))⟩

@[simp, grind =] lemma coe_smul_fixedPoints_quasitoricConj
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (ε : κ → ℤˣ)
    (p : Function.fixedPoints (quasitoricConj F Λ)) :
    ((ε • p : Function.fixedPoints (quasitoricConj F Λ)) : QuasitoricManifold F Λ) =
      (fun j ↦ intUnitsToCircle (ε j)) • p.1 := rfl

/-- Associative unital `(κ → ℤˣ)`-action on `Function.fixedPoints (quasitoricConj F Λ)`. -/
noncomputable instance instMulActionIntUnitsFixedPointsQuasitoricConj
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    MulAction (κ → ℤˣ) (Function.fixedPoints (quasitoricConj F Λ)) where
  one_smul p := Subtype.ext <| by
    rw [coe_smul_fixedPoints_quasitoricConj]
    have h1 : (fun j : κ ↦ intUnitsToCircle ((1 : κ → ℤˣ) j)) = 1 :=
      funext fun _ ↦ map_one intUnitsToCircle
    rw [h1, one_smul]
  mul_smul ε δ p := Subtype.ext <| by
    rw [coe_smul_fixedPoints_quasitoricConj, coe_smul_fixedPoints_quasitoricConj,
      coe_smul_fixedPoints_quasitoricConj, ← mul_smul]
    exact congrArg (fun g : κ → Circle ↦ g • p.1)
      (funext fun j ↦ map_mul intUnitsToCircle (ε j) (δ j))

/-- Jointly continuous `(κ → ℤˣ)`-action on `Function.fixedPoints (quasitoricConj F Λ)`. -/
instance instContinuousSMulIntUnitsFixedPointsQuasitoricConj
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    ContinuousSMul (κ → ℤˣ) (Function.fixedPoints (quasitoricConj F Λ)) where
  continuous_smul := Continuous.subtype_mk
    (((continuous_pi fun j ↦
        (continuous_of_discreteTopology (f := intUnitsToCircle)).comp (continuous_apply j)).comp
      continuous_fst).smul (continuous_subtype_val.comp continuous_snd)) _

end QuasitoricConjugation

section FixedPointsHomeomorph

private lemma intUnitsToCircle_zpow_eq_modTwo (u : ℤˣ) (m : ℤ) :
    (intUnitsToCircle u) ^ m = (intUnitsToCircle u) ^ ((Int.castRingHom (ZMod 2) m).val) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · have hsq : (intUnitsToCircle (-1 : ℤˣ)) ^ (2 : ℤ) = 1 := by
      rw [← map_zpow]; norm_num [Units.val_neg]
    have h2z : (2 : ZMod 2) = 0 := rfl
    rcases Int.emod_two_eq_zero_or_one m with h0 | h1
    · obtain ⟨k, rfl⟩ : 2 ∣ m := Int.dvd_of_emod_eq_zero h0
      have hc0 : Int.castRingHom (ZMod 2) (2 * k) = 0 := by simp [h2z]
      rw [hc0, zpow_mul, hsq, one_zpow]; rfl
    · have hm : m = 2 * (m / 2) + 1 := by omega
      have hc1 : Int.castRingHom (ZMod 2) m = 1 := by rw [hm]; simp [h2z]
      rw [hc1]; conv_lhs => rw [hm]
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]; exact (pow_one _).symm

private lemma intUnitsToCircle_comp_modTwoReduction {α β : Type*} [Fintype α]
    (M : (α → ℤ) →ₗ[ℤ] (β → ℤ)) (ε : α → ℤˣ) (j : β) :
    intUnitsToCircle (M.modTwoReduction.intUnitsHom ε j) =
      M.circleTorusHom (fun a ↦ intUnitsToCircle (ε a)) j := by
  rw [LinearMap.intUnitsHom_apply_prod, LinearMap.circleTorusHom_apply, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [LinearMap.modTwoReduction_classicalSingle, map_pow, ← intUnitsToCircle_zpow_eq_modTwo]

private lemma circle_sq_eq_one_exists_intUnits {z : Circle} (hz : z ^ 2 = 1) :
    ∃ u : ℤˣ, intUnitsToCircle u = z := by
  have hc : (z : ℂ) ^ 2 = 1 :=
    by simpa [Circle.coe_pow] using congrArg (fun w : Circle ↦ (w : ℂ)) hz
  rcases sq_eq_one_iff.mp hc with h1 | hm1
  · exact ⟨1, Circle.ext (by simp [h1])⟩
  · exact ⟨-1, Circle.ext (by simp [hm1, Units.val_neg])⟩

private lemma faceRestrict_circleTorusHom_range {ι κ : Type*} [Fintype ι] {σ : Finset ι}
    (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    (Λ.faceRestrict (σ : Set ι)).circleTorusHom.range = faceSubtorus Λ (σ : Set ι) := by
  rw [faceSubtorus_def, LinearMap.faceRestrict_def, LinearMap.circleTorusHom_comp]
  ext t; rw [MonoidHom.mem_range, Subgroup.mem_map]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨(LinearMap.zeroExtend ℤ (σ : Set ι)).circleTorusHom v, ?_, hv⟩,
    fun ⟨u, hu, hut⟩ ↦ ⟨fun i : σ ↦ u i.1, ?_⟩⟩
  · rw [Subgroup.mem_piCoord_iff]; intro i hi
    rw [LinearMap.circleTorusHom_apply]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [LinearMap.zeroExtend_classicalSingle,
        Pi.classicalSingle_eq_of_ne (fun h : i = j.1 ↦ hi (h ▸ j.2)), zpow_zero]
  · rw [← hut, MonoidHom.comp_apply]; congr 1; funext i
    by_cases hi : i ∈ (σ : Set ι)
    · rw [LinearMap.circleTorusHom_apply, Finset.prod_eq_single ⟨i, hi⟩]
      · rw [LinearMap.zeroExtend_classicalSingle, Pi.classicalSingle_eq_same, zpow_one]
      · intro j _ hji
        rw [LinearMap.zeroExtend_classicalSingle,
          Pi.classicalSingle_eq_of_ne (fun h : i = j.1 ↦ hji (Subtype.ext h.symm)), zpow_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [Subgroup.mem_piCoord_iff.mp hu i hi, LinearMap.circleTorusHom_apply]
      refine Finset.prod_eq_one fun (j : σ) _ ↦ ?_
      rw [LinearMap.zeroExtend_classicalSingle,
        Pi.classicalSingle_eq_of_ne (fun h : i = j.1 ↦ hi (h ▸ j.2)), zpow_zero]

/-- For closed facets `F i`, the quotient map `X × (κ → Circle) → QuasitoricManifold F Λ` is a
closed map over any topological space `X`. -/
theorem isClosedMap_quasitoricMk {X ι κ : Type*} [TopologicalSpace X] [Fintype ι]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    IsClosedMap (fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 p.2) := by
  classical
  intro C hC
  rw [← (isQuotientMap_quasitoricMk F Λ).isClosed_preimage]
  let π := fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 p.2
  have hpre : π ⁻¹' (π '' C) = ⋃ S : Finset ι,
      ({p : X × (κ → Circle) | ∀ i ∈ S, p.1 ∈ F i} ∩
        {p : X × (κ → Circle) | ∃ g ∈ faceSubtorus Λ (S : Set ι), (p.1, g⁻¹ * p.2) ∈ C}) := by
    ext ⟨x, t⟩
    simp only [π, Set.mem_preimage, Set.mem_image, Prod.exists, quasitoricMk_eq_iff,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, s, hys, rfl, hts⟩
      refine ⟨(activeFacetSet F y).toFinite.toFinset,
        fun i hi ↦ ((activeFacetSet F y).toFinite.mem_toFinset).mp hi,
        (s * t⁻¹)⁻¹, ?_, ?_⟩
      · rw [Set.Finite.coe_toFinset]
        exact (faceSubtorus Λ (activeFacetSet F y)).inv_mem hts
      · have hgs : ((s * t⁻¹)⁻¹)⁻¹ * t = s := by rw [inv_inv, inv_mul_cancel_right]
        rwa [hgs]
    · rintro ⟨S, hS, g, hg, hgc⟩
      refine ⟨x, g⁻¹ * t, hgc, rfl, ?_⟩
      rw [mul_inv_cancel_right]
      exact faceSubtorus_mono Λ (fun i hi ↦ hS i hi) ((faceSubtorus Λ (S : Set ι)).inv_mem hg)
  rw [hpre]
  refine isClosed_iUnion_of_finite fun S ↦ ?_
  have h1 : IsClosed {p : X × (κ → Circle) | ∀ i ∈ S, p.1 ∈ F i} := by
    have heq : {p : X × (κ → Circle) | ∀ i ∈ S, p.1 ∈ F i} =
        ⋂ i ∈ S, {p : X × (κ → Circle) | p.1 ∈ F i} := by ext; simp
    rw [heq]; exact isClosed_biInter fun i _ ↦ (hF i).preimage continuous_fst
  let KS := (faceSubtorus Λ (S : Set ι) : Set (κ → Circle))
  have : CompactSpace KS := isCompact_iff_compactSpace.mp (isCompact_faceSubtorus Λ (S : Set ι))
  let μ : (X × (κ → Circle)) × KS → X × (κ → Circle) := fun r ↦ (r.1.1, (r.2.1)⁻¹ * r.1.2)
  have hμ : Continuous μ := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).inv.mul (continuous_snd.comp continuous_fst))
  have h2_eq : {p : X × (κ → Circle) | ∃ g ∈ faceSubtorus Λ (S : Set ι), (p.1, g⁻¹ * p.2) ∈ C} =
      Prod.fst '' (μ ⁻¹' C) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, μ]
    exact ⟨fun ⟨g, hg, hgp⟩ ↦ ⟨(p, ⟨g, hg⟩), hgp, rfl⟩,
      fun ⟨⟨_, ⟨g, hg⟩⟩, hgp, hp⟩ ↦ hp ▸ ⟨g, hg, hgp⟩⟩
  rw [h2_eq]
  exact h1.inter (isClosedMap_fst_of_compactSpace _ (hC.preimage hμ))

private noncomputable def smallCoverToConjFixed {X ι κ : Type*} [TopologicalSpace X] [Fintype ι]
    (F : ι → Set X) (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    SmallCoverManifold F Λ.modTwoReduction → Function.fixedPoints (quasitoricConj F Λ) :=
  Quotient.lift
    (fun p : X × (κ → ℤˣ) ↦ ⟨quasitoricMk F Λ p.1 (fun j ↦ intUnitsToCircle (p.2 j)), by
      change quasitoricConj F Λ _ = _
      rw [quasitoricConj_mk]
      exact congrArg (quasitoricMk F Λ p.1) (funext fun j ↦ intUnitsToCircle_inv_eq_self (p.2 j))⟩)
    fun ⟨x, ε⟩ ⟨_, δ⟩ ⟨hxy, hεδ⟩ ↦ Subtype.ext <| quasitoricMk_eq_iff.mpr ⟨hxy, by
      obtain ⟨α, hα, hα_eq⟩ := mem_faceSignSubgroup_iff.mp hεδ
      rw [mem_faceSubtorus_iff]
      refine ⟨fun i ↦ intUnitsToCircle (α i), Subgroup.mem_piCoord_iff.mpr fun i hi ↦ by
        rw [Subgroup.mem_piCoord_iff.mp hα i hi, map_one], funext fun j ↦ ?_⟩
      rw [← intUnitsToCircle_comp_modTwoReduction Λ α j, hα_eq, Pi.mul_apply, Pi.inv_apply,
        map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]⟩

private lemma bijective_smallCoverToConjFixed {X ι κ : Type*} [TopologicalSpace X] [Fintype ι]
    [Finite κ] {F : ι → Set X} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {L : LowerSet (Set ι)}
    (hΛ : Λ.IsUnimodularlySplit L) (hF_mem : ∀ x : X, activeFacetSet F x ∈ L) :
    Function.Bijective (smallCoverToConjFixed F Λ) := by
  classical
  cases nonempty_fintype κ
  refine ⟨fun p q hpq ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · induction p using smallCoverManifold_inductionOn with | h x ε => ?_
    induction q using smallCoverManifold_inductionOn with | h y δ => ?_
    have hpq' : quasitoricMk F Λ x (fun j ↦ intUnitsToCircle (ε j)) =
        quasitoricMk F Λ y (fun j ↦ intUnitsToCircle (δ j)) := congrArg Subtype.val hpq
    obtain ⟨rfl, hts⟩ := quasitoricMk_eq_iff.mp hpq'
    let σ := (activeFacetSet F x).toFinite.toFinset
    have hσ_coe : (σ : Set ι) = activeFacetSet F x := Set.Finite.coe_toFinset _
    obtain ⟨r, hr⟩ := hΛ σ (hσ_coe.symm ▸ hF_mem x)
    have hmem : (fun j ↦ intUnitsToCircle ((ε * δ⁻¹) j)) ∈
        (Λ.faceRestrict (σ : Set ι)).circleTorusHom.range := by
      rw [faceRestrict_circleTorusHom_range, hσ_coe]
      convert hts using 1
      funext j; rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
    obtain ⟨u, hu⟩ := hmem
    have hru : r.circleTorusHom (fun j ↦ intUnitsToCircle ((ε * δ⁻¹) j)) = u := by
      rw [← hu, ← MonoidHom.comp_apply, ← LinearMap.circleTorusHom_comp, hr,
        LinearMap.circleTorusHom_id, MonoidHom.id_apply]
    have hu_sq : ∀ i : σ, (u i) ^ 2 = 1 := fun i ↦ by
      rw [← hru]
      have hsq : (r.circleTorusHom (fun j ↦ intUnitsToCircle ((ε * δ⁻¹) j))) ^ 2 = 1 := by
        rw [← map_pow]
        have h1 : (fun j ↦ intUnitsToCircle ((ε * δ⁻¹) j)) ^ 2 = 1 := by
          funext j; rw [Pi.pow_apply, ← map_pow, Int.units_sq, map_one]; rfl
        rw [h1, map_one]
      exact congrFun hsq i
    choose α hα using fun i : σ ↦ circle_sq_eq_one_exists_intUnits (hu_sq i)
    have hu_eq : u = fun i : σ ↦ intUnitsToCircle (α i) := funext fun i ↦ (hα i).symm
    let α' : ι → ℤˣ := fun i ↦ if hi : i ∈ (σ : Set ι) then α ⟨i, hi⟩ else 1
    have hα'_coord : α' ∈ Subgroup.piCoord (fun _ : ι ↦ ℤˣ) (activeFacetSet F x) := by
      rw [← hσ_coe, Subgroup.mem_piCoord_iff]
      intro i hi; exact dite_eq_right hi
    have hα'_map : Λ.modTwoReduction.intUnitsHom α' = ε * δ⁻¹ := by
      funext j; apply intUnitsToCircle_injective
      rw [intUnitsToCircle_comp_modTwoReduction, ← congrFun hu j]
      have hzero : (fun i : ι ↦ intUnitsToCircle (α' i)) =
          (LinearMap.zeroExtend ℤ (σ : Set ι)).circleTorusHom u := by
        funext i; by_cases hi : i ∈ (σ : Set ι)
        · rw [LinearMap.circleTorusHom_apply, Finset.prod_eq_single ⟨i, hi⟩]
          · dsimp [α']; rw [dite_eq_left hi, hu_eq, LinearMap.zeroExtend_classicalSingle,
              Pi.classicalSingle_eq_same, zpow_one]
          · intro b _ hbi
            rw [LinearMap.zeroExtend_classicalSingle,
              Pi.classicalSingle_eq_of_ne (fun h : i = b.1 ↦ hbi (Subtype.ext h.symm)), zpow_zero]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · rw [LinearMap.circleTorusHom_apply]
          dsimp [α']; rw [dite_eq_right hi, map_one]
          symm; refine Finset.prod_eq_one fun (b : σ) _ ↦ ?_
          rw [LinearMap.zeroExtend_classicalSingle,
            Pi.classicalSingle_eq_of_ne (fun h : i = b.1 ↦ hi (h ▸ b.2)), zpow_zero]
      rw [hzero, ← MonoidHom.comp_apply, ← LinearMap.circleTorusHom_comp,
        ← LinearMap.faceRestrict_def]
    exact smallCoverMk_eq_iff.mpr ⟨rfl, mem_faceSignSubgroup_iff.mpr ⟨α', hα'_coord, hα'_map⟩⟩
  · induction q using quasitoricManifold_inductionOn with | h x t =>
    have hq' : quasitoricMk F Λ x t⁻¹ = quasitoricMk F Λ x t := hq
    have hts : t⁻¹ * t⁻¹ ∈ faceSubtorus Λ (activeFacetSet F x) := (quasitoricMk_eq_iff.mp hq').2
    have ht_sq : t ^ 2 ∈ faceSubtorus Λ (activeFacetSet F x) := by
      have hinv : (t⁻¹ * t⁻¹)⁻¹ = t ^ 2 := by rw [mul_inv_rev, inv_inv, sq]
      exact hinv ▸ (faceSubtorus Λ (activeFacetSet F x)).inv_mem hts
    let σ := (activeFacetSet F x).toFinite.toFinset
    have hσ_coe : (σ : Set ι) = activeFacetSet F x := Set.Finite.coe_toFinset _
    obtain ⟨r, hr⟩ := hΛ σ (hσ_coe.symm ▸ hF_mem x)
    rw [← hσ_coe, ← faceRestrict_circleTorusHom_range] at ht_sq
    obtain ⟨v, hv⟩ := ht_sq
    let Pσ : (κ → ℤ) →ₗ[ℤ] (κ → ℤ) := (Λ.faceRestrict (σ : Set ι)).comp r
    let Qσ : (κ → ℤ) →ₗ[ℤ] (κ → ℤ) := LinearMap.id - Pσ
    have hQ_comp : Qσ.comp (Λ.faceRestrict (σ : Set ι)) = 0 := LinearMap.ext fun w ↦ by
      change Λ.faceRestrict (σ : Set ι) w -
        Λ.faceRestrict (σ : Set ι) (r (Λ.faceRestrict (σ : Set ι) w)) = 0
      rw [show r (Λ.faceRestrict (σ : Set ι) w) = w from LinearMap.congr_fun hr w, sub_self]
    have hw_sq : ∀ j : κ, (Qσ.circleTorusHom t j) ^ 2 = 1 := fun j ↦ by
      have h1 : (Qσ.circleTorusHom t) ^ 2 = 1 := by
        rw [← map_pow, ← hv, ← MonoidHom.comp_apply, ← LinearMap.circleTorusHom_comp, hQ_comp]
        funext _; simp [LinearMap.circleTorusHom_apply]
      exact congrFun h1 j
    choose ε hε using fun j : κ ↦ circle_sq_eq_one_exists_intUnits (hw_sq j)
    refine ⟨smallCoverMk F Λ.modTwoReduction x ε,
      Subtype.ext <| quasitoricMk_eq_iff.mpr ⟨rfl, ?_⟩⟩
    rw [← hσ_coe, ← faceRestrict_circleTorusHom_range]
    have hPQ : Pσ + Qσ = LinearMap.id := by ext u j; simp [Qσ]
    have ht_split : Pσ.circleTorusHom t * Qσ.circleTorusHom t = t := by
      have h := DFunLike.congr_fun (congrArg LinearMap.circleTorusHom hPQ) t
      rw [LinearMap.circleTorusHom_id, MonoidHom.id_apply] at h
      refine Eq.trans ?_ h; funext j
      simp [LinearMap.circleTorusHom_apply, zpow_add, Finset.prod_mul_distrib]
    have hε_eq : (fun j ↦ intUnitsToCircle (ε j)) = Qσ.circleTorusHom t := funext hε
    refine ⟨(r.circleTorusHom t)⁻¹, ?_⟩
    rw [map_inv, hε_eq]
    have hP_eq : (Λ.faceRestrict (σ : Set ι)).circleTorusHom (r.circleTorusHom t) =
        Pσ.circleTorusHom t := by rw [← MonoidHom.comp_apply, ← LinearMap.circleTorusHom_comp]
    rw [hP_eq]
    calc (Pσ.circleTorusHom t)⁻¹
        = Qσ.circleTorusHom t * (Pσ.circleTorusHom t * Qσ.circleTorusHom t)⁻¹ := by
            rw [mul_inv_rev, mul_inv_cancel_left]
      _ = Qσ.circleTorusHom t * t⁻¹ := by rw [ht_split]

/-- **Fixed-point identification theorem**: when `[Fintype ι] [Finite κ]`, every facet `F i` is
closed in `X`, `Λ.IsUnimodularlySplit L`, and `∀ x : X, activeFacetSet F x ∈ L`, the conjugation
fixed-point locus `Function.fixedPoints (quasitoricConj F Λ)` is `(κ → ℤˣ)`-weakly equivariantly
homeomorphic to `SmallCoverManifold F Λ.modTwoReduction`. -/
@[no_expose] noncomputable def quasitoricConjFixedWeakEquivariantHomeomorph
    {X ι κ : Type*} [TopologicalSpace X] [Fintype ι] [Finite κ]
    {F : ι → Set X} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {L : LowerSet (Set ι)}
    (hF_closed : ∀ i, IsClosed (F i)) (hΛ : Λ.IsUnimodularlySplit L)
    (hF_mem : ∀ x : X, activeFacetSet F x ∈ L) :
    PaperLib.AlgebraicTopology.WeakEquivariantHomeomorph (κ → ℤˣ) (κ → ℤˣ)
      (Function.fixedPoints (quasitoricConj F Λ))
      (SmallCoverManifold F Λ.modTwoReduction) := by
  let ιSign : (κ → ℤˣ) → (κ → Circle) := fun ε j ↦ intUnitsToCircle (ε j)
  have hι_cont : Continuous ιSign :=
    continuous_pi fun j ↦ continuous_of_discreteTopology.comp (continuous_apply j)
  have hι_inj : Function.Injective ιSign :=
    fun _ _ h ↦ funext fun j ↦ intUnitsToCircle_injective (congrFun h j)
  have hι_emb : Topology.IsClosedEmbedding ιSign := hι_cont.isClosedEmbedding hι_inj
  have hprod_emb : Topology.IsClosedEmbedding (Prod.map (@id X) ιSign) :=
    Topology.IsClosedEmbedding.id.prodMap hι_emb
  let f := smallCoverToConjFixed F Λ
  have hf_cont : Continuous f :=
    continuous_quot_lift _ (Continuous.subtype_mk
      ((continuous_quasitoricMk F Λ).comp (continuous_fst.prodMk (hι_cont.comp continuous_snd))) _)
  have hf_bij : Function.Bijective f := bijective_smallCoverToConjFixed hΛ hF_mem
  have hf_closed : IsClosedMap f := fun C hC ↦ by
    let π_sc := fun p : X × (κ → ℤˣ) ↦ smallCoverMk F Λ.modTwoReduction p.1 p.2
    let π_qt := fun p : X × (κ → Circle) ↦ quasitoricMk F Λ p.1 p.2
    have hC₀ : IsClosed (π_sc ⁻¹' C) := hC.preimage (continuous_smallCoverMk F Λ.modTwoReduction)
    have hC₁ : IsClosed (Prod.map (@id X) ιSign '' (π_sc ⁻¹' C)) :=
      hprod_emb.isClosedMap _ hC₀
    have hD : IsClosed (π_qt '' (Prod.map (@id X) ιSign '' (π_sc ⁻¹' C))) :=
      isClosedMap_quasitoricMk hF_closed Λ _ hC₁
    have himg : f '' C = Subtype.val ⁻¹' (π_qt '' (Prod.map (@id X) ιSign '' (π_sc ⁻¹' C))) := by
      ext q; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨p, hpC, rfl⟩
        induction p using smallCoverManifold_inductionOn with | h x ε =>
          exact ⟨(x, ιSign ε), ⟨(x, ε), hpC, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, ε⟩, hxε, rfl⟩, hq_eq⟩
        exact ⟨smallCoverMk F Λ.modTwoReduction x ε, hxε, Subtype.ext hq_eq⟩
    rw [himg]; exact hD.preimage continuous_subtype_val
  let e := (Equiv.ofBijective f hf_bij).symm
  have he_cont : Continuous e := by
    rw [continuous_iff_isClosed]; intro C hC
    have hpre : e ⁻¹' C = f '' C := by
      ext y; simp only [e, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy ↦ ⟨(Equiv.ofBijective f hf_bij).symm y, hy,
          (Equiv.ofBijective f hf_bij).apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ((Equiv.ofBijective f hf_bij).symm_apply_apply x).symm ▸ hx⟩
    rw [hpre]; exact hf_closed C hC
  let homeo : Function.fixedPoints (quasitoricConj F Λ) ≃ₜ
      SmallCoverManifold F Λ.modTwoReduction :=
    { toEquiv := e
      continuous_toFun := he_cont
      continuous_invFun := hf_cont }
  refine
    { toHomeomorph := homeo
      groupEquiv := ContinuousMulEquiv.refl (κ → ℤˣ)
      map_smul' := fun g p ↦ homeo.symm.injective <| by
        change homeo.symm (homeo (g • p)) = f (g • homeo p)
        rw [homeo.symm_apply_apply]
        obtain ⟨x, ε, hq⟩ : ∃ x ε, f (smallCoverMk F Λ.modTwoReduction x ε) = p := by
          obtain ⟨r, hr⟩ := hf_bij.2 p
          induction r using smallCoverManifold_inductionOn with | h x ε => exact ⟨x, ε, hr⟩
        have hp_eq : homeo p = smallCoverMk F Λ.modTwoReduction x ε :=
          homeo.symm.injective (by rw [homeo.symm_apply_apply]; exact hq.symm)
        rw [hp_eq, smul_smallCoverMk, ← hq]
        ext1
        rw [coe_smul_fixedPoints_quasitoricConj]
        change ιSign g • quasitoricMk F Λ x (ιSign ε) = quasitoricMk F Λ x (ιSign (g * ε))
        rw [smul_quasitoricMk]
        exact congrArg (quasitoricMk F Λ x)
          (funext fun j ↦ (map_mul intUnitsToCircle (g j) (ε j)).symm) }

/-- Inverse evaluation of `quasitoricConjFixedWeakEquivariantHomeomorph` on `smallCoverMk`. -/
theorem quasitoricConjFixedWeakEquivariantHomeomorph_symm_mk
    {X ι κ : Type*} [TopologicalSpace X] [Fintype ι] [Finite κ]
    {F : ι → Set X} {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {L : LowerSet (Set ι)}
    (hF_closed : ∀ i, IsClosed (F i)) (hΛ : Λ.IsUnimodularlySplit L)
    (hF_mem : ∀ x : X, activeFacetSet F x ∈ L) (x : X) (ε : κ → ℤˣ) :
    ((quasitoricConjFixedWeakEquivariantHomeomorph hF_closed hΛ hF_mem).toHomeomorph.symm
      (smallCoverMk F Λ.modTwoReduction x ε)).1 =
      quasitoricMk F Λ x (fun j ↦ intUnitsToCircle (ε j)) := by
  unfold quasitoricConjFixedWeakEquivariantHomeomorph; rfl

/-- Specialization of `quasitoricConjFixedWeakEquivariantHomeomorph` to the geometric carrier
facets `P.carrierFacet` of any $H$-polytope `P : GeomHPolytope ι n` with
`Λ.IsUnimodularlySplit P.toFaceLowerSet`. -/
noncomputable def polytopeQuasitoricConjFixedWeakEquivariantHomeomorph
    {ι κ : Type*} [Fintype ι] [Finite κ] {n : ℕ}
    (P : GeomHPolytope ι n) {Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)}
    (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet) :
    PaperLib.AlgebraicTopology.WeakEquivariantHomeomorph (κ → ℤˣ) (κ → ℤˣ)
      (Function.fixedPoints (quasitoricConj P.carrierFacet Λ))
      (SmallCoverManifold P.carrierFacet Λ.modTwoReduction) :=
  quasitoricConjFixedWeakEquivariantHomeomorph P.isClosed_carrierFacet hΛ fun x ↦ by
    rw [GeomHPolytope.mem_toFaceLowerSet_iff]
    refine ⟨P.activeFacets x.1, GeomHPolytope.mem_geomNerve_iff.mpr
      ⟨x.1, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet x.2).mp Finset.Subset.rfl⟩, ?_⟩
    ext i; simp [mem_activeFacetSet_iff, GeomHPolytope.mem_carrierFacet_iff,
      GeomHPolytope.mem_facet_iff, x.2, GeomHPolytope.mem_activeFacets_iff]

end FixedPointsHomeomorph

/-! ### 3. Orbit-Strata Nerve Reconstruction and Quasitoric Non-Realizability -/

section NerveReconstruction

private lemma activeFacetSet_carrierFacet_eq {ι : Type*} [Fintype ι] {n : ℕ}
    (P : GeomHPolytope ι n) (x : P.carrier) :
    activeFacetSet P.carrierFacet x = (P.activeFacets x.1 : Set ι) := by
  ext i
  simp [mem_activeFacetSet_iff, GeomHPolytope.mem_carrierFacet_iff, GeomHPolytope.mem_facet_iff,
    x.2, GeomHPolytope.mem_activeFacets_iff]

private lemma card_stabilizer_smallCoverMk_polytope {ι : Type*} [Fintype ι] {n : ℕ}
    {P : GeomHPolytope ι n} {lam : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)}
    (hlam : lam.IsUnimodularlySplit P.toFaceLowerSet) (x : P.carrier) (ε : Fin n → ℤˣ) :
    Nat.card (MulAction.stabilizer (Fin n → ℤˣ) (smallCoverMk P.carrierFacet lam x ε)) =
      2 ^ (P.activeFacets x.1).card := by
  classical
  rw [stabilizer_smallCoverMk, activeFacetSet_carrierFacet_eq]
  set σ := P.activeFacets x.1
  have hσ : (σ : Set ι) ∈ P.toFaceLowerSet :=
    GeomHPolytope.coe_mem_toFaceLowerSet_iff.mpr <| GeomHPolytope.mem_geomNerve_iff.mpr
      ⟨x.1, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet x.2).mp Finset.Subset.rfl⟩
  obtain ⟨r, hr⟩ := hlam σ hσ
  have hinj_lin : Function.Injective (lam.faceRestrict (σ : Set ι)) :=
    Function.LeftInverse.injective fun u ↦ LinearMap.congr_fun hr u
  let ψ : (σ → ℤˣ) →* (Fin n → ℤˣ) := (lam.faceRestrict (σ : Set ι)).intUnitsHom
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]; intro α hα
    have hker := (LinearMap.mem_ker_intUnitsHom_iff _ α).mp (MonoidHom.mem_ker.mpr hα)
    have h0 := hinj_lin (LinearMap.mem_ker.mp hker |>.trans (map_zero _).symm)
    funext i
    have h0i : (zmod2MulEquivIntUnits.symm (α i)).toAdd = 0 := congrFun h0 i
    exact zmod2MulEquivIntUnits.symm.injective
      (Multiplicative.toAdd.injective (h0i.trans toAdd_one.symm))
  have hrange : ψ.range = faceSignSubgroup lam (σ : Set ι) := by
    rw [faceSignSubgroup_def]; dsimp [ψ]
    rw [LinearMap.faceRestrict_def, LinearMap.intUnitsHom_comp]
    ext δ; rw [MonoidHom.mem_range, Subgroup.mem_map]
    refine ⟨fun ⟨α, hα⟩ ↦ ⟨(LinearMap.zeroExtend (ZMod 2) (σ : Set ι)).intUnitsHom α, ?_, hα⟩,
      fun ⟨β, hβ, hβδ⟩ ↦ ⟨fun i : σ ↦ β i.1, ?_⟩⟩
    · rw [Subgroup.mem_piCoord_iff]; intro i hi
      rw [LinearMap.intUnitsHom_apply, LinearMap.zeroExtend_apply_notMem _ hi]; rfl
    · rw [← hβδ, MonoidHom.comp_apply]; congr 1; funext i
      by_cases hi : i ∈ (σ : Set ι)
      · rw [LinearMap.intUnitsHom_apply, LinearMap.zeroExtend_apply_mem _ hi]; simp
      · rw [Subgroup.mem_piCoord_iff.mp hβ i hi, LinearMap.intUnitsHom_apply,
          LinearMap.zeroExtend_apply_notMem _ hi]; rfl
  let eRange : (σ → ℤˣ) ≃ ψ.range :=
    Equiv.ofBijective ψ.rangeRestrict
      ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  have hc2 : Fintype.card ℤˣ = 2 := by decide
  rw [← hrange, ← Nat.card_congr eRange, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_coe, hc2]

private def regularFacetInterior {ι : Type*} [Fintype ι] {n : ℕ}
    (P : GeomHPolytope ι n) (i : ι) : Set P.carrier :=
  {x : P.carrier | P.activeFacets x.1 = {i}}

private lemma nonempty_regularFacetInterior {ι : Type*} [Fintype ι] {n : ℕ}
    {P : GeomHPolytope ι n} (hP : P.IsCompactSimpleHPolytope) (i : ι) :
    (regularFacetInterior P i).Nonempty := by
  obtain ⟨x, hxP, hact⟩ := hP.irredundant i
  exact ⟨⟨x, hxP⟩, hact⟩

private lemma isPreconnected_regularFacetInterior {ι : Type*} [Fintype ι] {n : ℕ}
    (P : GeomHPolytope ι n) (i : ι) : IsPreconnected (regularFacetInterior P i) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have himg : Subtype.val '' regularFacetInterior P i =
      {y : Fin n → ℝ | P.normal i ⬝ᵥ y = P.bound i ∧ ∀ j ≠ i, P.normal j ⬝ᵥ y < P.bound j} := by
    ext y; simp only [Set.mem_image, regularFacetInterior, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨x, hxP, hact, rfl⟩
      refine ⟨GeomHPolytope.mem_activeFacets_iff.mp (hact ▸ Finset.mem_singleton_self i),
        fun j hj ↦ (GeomHPolytope.mem_carrier_iff.mp hxP j).lt_of_ne fun heq ↦ hj ?_⟩
      exact Finset.mem_singleton.mp (hact ▸ GeomHPolytope.mem_activeFacets_iff.mpr heq)
    · rintro ⟨hi, hlt⟩
      have hyP : y ∈ P.carrier := GeomHPolytope.mem_carrier_iff.mpr fun j ↦ by
        by_cases hji : j = i
        · exact hji ▸ hi.le
        · exact (hlt j hji).le
      refine ⟨y, hyP, Finset.ext fun j ↦ ?_, rfl⟩
      rw [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
      exact ⟨fun heq ↦ by_contra fun hji ↦ (hlt j hji).ne heq, fun hji ↦ hji ▸ hi⟩
  rw [himg]
  refine Convex.isPreconnected fun x ⟨hxi, hxj⟩ y ⟨hyi, hyj⟩ a b ha hb hab ↦ ⟨?_, fun j hj ↦ ?_⟩
  · change P.normal i ⬝ᵥ (a • x + b • y) = P.bound i
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hxi, hyi,
      ← add_mul, hab, one_mul]
  · change P.normal j ⬝ᵥ (a • x + b • y) < P.bound j
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsum : a * P.bound j + b * P.bound j = P.bound j := by rw [← add_mul, hab, one_mul]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · rw [zero_add] at hab; subst hab
      linarith [hyj j hj]
    · have h1 : a * (P.normal j ⬝ᵥ x) < a * P.bound j := mul_lt_mul_of_pos_left (hxj j hj) hapos
      have h2 : b * (P.normal j ⬝ᵥ y) ≤ b * P.bound j :=
        mul_le_mul_of_nonneg_left (hyj j hj).le hb
      linarith

private lemma closure_regularFacetInterior_eq_carrierFacet {ι : Type*} [Fintype ι] {n : ℕ}
    {P : GeomHPolytope ι n} (hP : P.IsCompactSimpleHPolytope) (i : ι) :
    closure (regularFacetInterior P i) = P.carrierFacet i := by
  refine Set.Subset.antisymm ((P.isClosed_carrierFacet i).closure_subset_iff.mpr fun x hx ↦ ?_)
    fun z hz ↦ ?_
  · rw [GeomHPolytope.mem_carrierFacet_iff, GeomHPolytope.mem_facet_iff]
    exact ⟨x.2, GeomHPolytope.mem_activeFacets_iff.mp (hx ▸ Finset.mem_singleton_self i)⟩
  · obtain ⟨x₀, hx₀⟩ := nonempty_regularFacetInterior hP i
    have hx₀i : P.normal i ⬝ᵥ x₀.1 = P.bound i :=
      GeomHPolytope.mem_activeFacets_iff.mp (hx₀ ▸ Finset.mem_singleton_self i)
    have hx₀j : ∀ j ≠ i, P.normal j ⬝ᵥ x₀.1 < P.bound j := fun j hj ↦
      (GeomHPolytope.mem_carrier_iff.mp x₀.2 j).lt_of_ne fun heq ↦
        hj (Finset.mem_singleton.mp (hx₀ ▸ GeomHPolytope.mem_activeFacets_iff.mpr heq))
    have hzi : P.normal i ⬝ᵥ z.1 = P.bound i :=
      (GeomHPolytope.mem_facet_iff.mp (GeomHPolytope.mem_carrierFacet_iff.mp hz)).2
    let γ : ℕ → P.carrier := fun k ↦
      let t : ℝ := 1 / ((k : ℝ) + 1)
      ⟨(1 - t) • z.1 + t • x₀.1, P.convex_carrier z.2 x₀.2
        (by dsimp [t]; rw [sub_nonneg]; exact div_le_one_of_le₀ (by linarith) (by positivity))
        (by dsimp [t]; positivity) (by ring)⟩
    have hγ_mem : ∀ k : ℕ, γ k ∈ regularFacetInterior P i := fun k ↦ by
      let t : ℝ := 1 / ((k : ℝ) + 1)
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have ht_le : t ≤ 1 := by dsimp [t]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      ext j; rw [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
      change P.normal j ⬝ᵥ ((1 - t) • z.1 + t • x₀.1) = P.bound j ↔ j = i
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      refine ⟨fun heq ↦ by_contra fun hji ↦ ?_, fun hji ↦ by subst hji; rw [hzi, hx₀i]; ring⟩
      have h1 : (1 - t) * (P.normal j ⬝ᵥ z.1) ≤ (1 - t) * P.bound j :=
        mul_le_mul_of_nonneg_left (GeomHPolytope.mem_carrier_iff.mp z.2 j) (sub_nonneg.mpr ht_le)
      have h2 : t * (P.normal j ⬝ᵥ x₀.1) < t * P.bound j :=
        mul_lt_mul_of_pos_left (hx₀j j hji) ht_pos
      linarith
    have hγ_lim : Filter.Tendsto γ Filter.atTop (nhds z) := by
      rw [tendsto_subtype_rng]
      have ht0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop
          (nhds (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [γ] using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).smul
        (tendsto_const_nhds (x := z.1))).add (ht0.smul (tendsto_const_nhds (x := x₀.1)))
    exact mem_closure_of_tendsto hγ_lim (Filter.Eventually.of_forall hγ_mem)

private lemma exists_image_regularFacetInterior_subset {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {d₁ d₂ : ℕ} {P₁ : GeomHPolytope ι₁ d₁} {P₂ : GeomHPolytope ι₂ d₂}
    (hP₁ : P₁.IsCompactSimpleHPolytope) (g : P₁.carrier ≃ₜ P₂.carrier)
    (hg_card : ∀ x : P₁.carrier, (P₂.activeFacets (g x).1).card = (P₁.activeFacets x.1).card)
    (i : ι₁) : ∃ j : ι₂, g '' regularFacetInterior P₁ i ⊆ regularFacetInterior P₂ j := by
  obtain ⟨x₀, hx₀⟩ := nonempty_regularFacetInterior hP₁ i
  have hc1 : (P₂.activeFacets (g x₀).1).card = 1 := by
    rw [hg_card x₀, hx₀, Finset.card_singleton]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
  refine ⟨j, ?_⟩
  let S₂ : Set P₂.carrier := {y : P₂.carrier | (P₂.activeFacets y.1).card = 1}
  have himg_S₂ : g '' regularFacetInterior P₁ i ⊆ S₂ := by
    rintro _ ⟨x, hx, rfl⟩
    change (P₂.activeFacets (g x).1).card = 1
    rw [hg_card x, hx, Finset.card_singleton]
  let A : Set P₂.carrier := P₂.carrierFacet j
  let B : Set P₂.carrier := ⋃ k ∈ ({j}ᶜ : Set ι₂), P₂.carrierFacet k
  have hA_closed : IsClosed A := P₂.isClosed_carrierFacet j
  have hB_closed : IsClosed B :=
    (Set.toFinite ({j}ᶜ : Set ι₂)).isClosed_biUnion fun k _ ↦ P₂.isClosed_carrierFacet k
  have hcov : g '' regularFacetInterior P₁ i ⊆ A ∪ B := fun y hy ↦ by
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (himg_S₂ hy)
    have hyk : y ∈ P₂.carrierFacet k := by
      rw [GeomHPolytope.mem_carrierFacet_iff, GeomHPolytope.mem_facet_iff]
      exact ⟨y.2, GeomHPolytope.mem_activeFacets_iff.mp (hk ▸ Finset.mem_singleton_self k)⟩
    by_cases hkj : k = j
    · subst hkj; exact Or.inl hyk
    · exact Or.inr (Set.mem_biUnion hkj hyk)
  have hdisj : Disjoint (g '' regularFacetInterior P₁ i) (A ∩ B) :=
    Set.disjoint_left.mpr fun y hy ⟨hyA, hyB⟩ ↦ by
      obtain ⟨k, hkj, hyk⟩ := Set.mem_iUnion₂.mp hyB
      have hj_mem : j ∈ P₂.activeFacets y.1 := GeomHPolytope.mem_activeFacets_iff.mpr
        (GeomHPolytope.mem_facet_iff.mp (GeomHPolytope.mem_carrierFacet_iff.mp hyA)).2
      have hk_mem : k ∈ P₂.activeFacets y.1 := GeomHPolytope.mem_activeFacets_iff.mpr
        (GeomHPolytope.mem_facet_iff.mp (GeomHPolytope.mem_carrierFacet_iff.mp hyk)).2
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (himg_S₂ hy)
      rw [hm, Finset.mem_singleton] at hj_mem hk_mem
      exact hkj (hk_mem.trans hj_mem.symm)
  have hpre : IsPreconnected (g '' regularFacetInterior P₁ i) :=
    (isPreconnected_regularFacetInterior P₁ i).image g g.continuous.continuousOn
  have hx₀A : g x₀ ∈ A := by
    rw [GeomHPolytope.mem_carrierFacet_iff, GeomHPolytope.mem_facet_iff]
    exact ⟨(g x₀).2, GeomHPolytope.mem_activeFacets_iff.mp (hj ▸ Finset.mem_singleton_self j)⟩
  intro y hy
  have hyA : y ∈ A := by
    rcases hcov hy with hyA | hyB
    · exact hyA
    · exfalso
      obtain ⟨z, hzU, hzAB⟩ := isPreconnected_closed_iff.mp hpre A B hA_closed hB_closed hcov
        ⟨g x₀, ⟨x₀, hx₀, rfl⟩, hx₀A⟩ ⟨y, hy, hyB⟩
      exact Set.disjoint_left.mp hdisj hzU hzAB
  have hj_mem : j ∈ P₂.activeFacets y.1 := GeomHPolytope.mem_activeFacets_iff.mpr
    (GeomHPolytope.mem_facet_iff.mp (GeomHPolytope.mem_carrierFacet_iff.mp hyA)).2
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (himg_S₂ hy)
  rw [hm, Finset.mem_singleton] at hj_mem
  exact hm.trans (congrArg _ hj_mem.symm)

/-- **Orbit-strata nerve reconstruction theorem**: if two small covers over compact simple
$H$-polytopes `P : GeomHPolytope ι n` and `Q : GeomHPolytope ι' d` with unimodularly split mod-$2$
characteristic maps `lam` and `lam'` admit a weakly equivariant homeomorphism, then `n = d` and
there exists a facet bijection `β : ι ≃ ι'` carrying `P.geomNerve` onto `Q.geomNerve`. -/
theorem eq_and_exists_geomNerve_equiv_of_smallCoverWeakEquivariantHomeomorph
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {n d : ℕ}
    {P : GeomHPolytope ι n} {Q : GeomHPolytope ι' d}
    (hP : P.IsCompactSimpleHPolytope) (hQ : Q.IsCompactSimpleHPolytope)
    {lam : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)}
    {lam' : (ι' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)}
    (hlam : lam.IsUnimodularlySplit P.toFaceLowerSet)
    (hlam' : lam'.IsUnimodularlySplit Q.toFaceLowerSet)
    (Φ : PaperLib.AlgebraicTopology.WeakEquivariantHomeomorph (Fin n → ℤˣ) (Fin d → ℤˣ)
      (SmallCoverManifold P.carrierFacet lam) (SmallCoverManifold Q.carrierFacet lam')) :
    n = d ∧ ∃ β : ι ≃ ι', ∀ σ : Finset ι, σ ∈ P.geomNerve ↔ σ.map β.toEmbedding ∈ Q.geomNerve := by
  have hnd : n = d := by
    have hcard := Fintype.card_congr Φ.groupEquiv.toEquiv
    have hc2 : Fintype.card ℤˣ = 2 := by decide
    simp only [Fintype.card_fun, Fintype.card_fin, hc2] at hcard
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard
  refine ⟨hnd, ?_⟩
  let horb : MulAction.orbitRel.Quotient (Fin n → ℤˣ) (SmallCoverManifold P.carrierFacet lam) ≃ₜ
      MulAction.orbitRel.Quotient (Fin d → ℤˣ) (SmallCoverManifold Q.carrierFacet lam') :=
    { toFun := Quotient.lift (fun p ↦ Quotient.mk'' (Φ p)) fun a b hab ↦ Quotient.sound <| by
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
        exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
          ⟨Φ.groupEquiv g, (Φ.map_smul g b).symm⟩)
      invFun := Quotient.lift (fun q ↦ Quotient.mk'' (Φ.toHomeomorph.symm q)) fun a b hab ↦
        Quotient.sound <| by
          obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
          refine MulAction.orbitRel_apply.mpr
            (MulAction.mem_orbit_iff.mpr ⟨Φ.groupEquiv.symm g, ?_⟩)
          exact Φ.toHomeomorph.injective (by
            rw [Φ.map_smul, ContinuousMulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply,
              Homeomorph.apply_symm_apply])
      left_inv := Quotient.ind fun p ↦ congrArg Quotient.mk'' (Φ.toHomeomorph.symm_apply_apply p)
      right_inv := Quotient.ind fun q ↦ congrArg Quotient.mk'' (Φ.toHomeomorph.apply_symm_apply q)
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp Φ.toHomeomorph.continuous)
      continuous_invFun :=
        continuous_quot_lift _ (continuous_quot_mk.comp Φ.toHomeomorph.symm.continuous) }
  let h : P.carrier ≃ₜ Q.carrier :=
    (smallCoverOrbitHomeomorph P.carrierFacet lam).symm.trans
      (horb.trans (smallCoverOrbitHomeomorph Q.carrierFacet lam'))
  have hh_mk : ∀ x : P.carrier,
      smallCoverOrbitProj Q.carrierFacet lam' (Φ (smallCoverMk P.carrierFacet lam x 1)) = h x :=
    fun _ ↦ rfl
  have hcard_act : ∀ x : P.carrier, (Q.activeFacets (h x).1).card = (P.activeFacets x.1).card := by
    intro x
    let p := smallCoverMk P.carrierFacet lam x 1
    obtain ⟨y, δ, hΦp⟩ : ∃ y δ, smallCoverMk Q.carrierFacet lam' y δ = Φ p :=
      let ⟨r, hr⟩ := smallCoverMk_surjective Q.carrierFacet lam' (Φ p); ⟨r.1, r.2, hr⟩
    have hy : y = h x := by
      have := congrArg (smallCoverOrbitProj Q.carrierFacet lam') hΦp
      rwa [smallCoverOrbitProj_mk, hh_mk] at this
    subst hy
    let eStab : MulAction.stabilizer (Fin n → ℤˣ) p ≃
        MulAction.stabilizer (Fin d → ℤˣ) (Φ p) :=
      { toFun := fun g ↦ ⟨Φ.groupEquiv g.1, by
          rw [MulAction.mem_stabilizer_iff, ← Φ.map_smul, g.2]⟩
        invFun := fun g' ↦ ⟨Φ.groupEquiv.symm g'.1, Φ.toHomeomorph.injective <| by
          rw [Φ.map_smul, ContinuousMulEquiv.apply_symm_apply, g'.2]⟩
        left_inv := fun g ↦ Subtype.ext (Φ.groupEquiv.symm_apply_apply g.1)
        right_inv := fun g' ↦ Subtype.ext (Φ.groupEquiv.apply_symm_apply g'.1) }
    have hc := Nat.card_congr eStab
    rw [← hΦp, card_stabilizer_smallCoverMk_polytope hlam x 1,
      card_stabilizer_smallCoverMk_polytope hlam' (h x) δ] at hc
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hc).symm
  have hcard_symm : ∀ y : Q.carrier,
      (P.activeFacets (h.symm y).1).card = (Q.activeFacets y.1).card := fun y ↦ by
    have := hcard_act (h.symm y); rw [h.apply_symm_apply] at this; exact this.symm
  choose β_to hβ_to using exists_image_regularFacetInterior_subset hP h hcard_act
  choose β_inv hβ_inv using exists_image_regularFacetInterior_subset hQ h.symm hcard_symm
  have hleft : Function.LeftInverse β_inv β_to := fun i ↦ by
    obtain ⟨x₀, hx₀⟩ := nonempty_regularFacetInterior hP i
    have hx₁ : h x₀ ∈ regularFacetInterior Q (β_to i) := hβ_to i ⟨x₀, hx₀, rfl⟩
    have hx₂ : x₀ ∈ regularFacetInterior P (β_inv (β_to i)) := by
      simpa using hβ_inv (β_to i) ⟨h x₀, hx₁, rfl⟩
    exact Finset.singleton_injective (hx₂.symm.trans hx₀)
  have hright : Function.RightInverse β_inv β_to := fun j ↦ by
    obtain ⟨y₀, hy₀⟩ := nonempty_regularFacetInterior hQ j
    have hy₁ : h.symm y₀ ∈ regularFacetInterior P (β_inv j) := hβ_inv j ⟨y₀, hy₀, rfl⟩
    have hy₂ : y₀ ∈ regularFacetInterior Q (β_to (β_inv j)) := by
      simpa using hβ_to (β_inv j) ⟨h.symm y₀, hy₁, rfl⟩
    exact Finset.singleton_injective (hy₂.symm.trans hy₀)
  let β : ι ≃ ι' := ⟨β_to, β_inv, hleft, hright⟩
  have hU_eq : ∀ i : ι, h '' regularFacetInterior P i = regularFacetInterior Q (β i) := fun i ↦ by
    refine Set.Subset.antisymm (hβ_to i) fun y hy ↦ ?_
    refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    have := hβ_inv (β_to i) ⟨y, hy, rfl⟩
    rwa [hleft i] at this
  have hfacet_eq : ∀ i : ι, h '' P.carrierFacet i = Q.carrierFacet (β i) := fun i ↦ by
    rw [← closure_regularFacetInterior_eq_carrierFacet hP i,
      ← closure_regularFacetInterior_eq_carrierFacet hQ (β i), h.image_closure, hU_eq i]
  have hmem_facet : ∀ (x : P.carrier) (i : ι),
      x ∈ P.carrierFacet i ↔ h x ∈ Q.carrierFacet (β i) := fun x i ↦
    ⟨fun hx ↦ hfacet_eq i ▸ ⟨x, hx, rfl⟩,
     fun hy ↦ by obtain ⟨x', hx', hxx'⟩ := hfacet_eq i ▸ hy; exact h.injective hxx' ▸ hx'⟩
  refine ⟨β, fun σ ↦ ?_⟩
  rw [GeomHPolytope.mem_geomNerve_iff, GeomHPolytope.mem_geomNerve_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hxP, hxf⟩ := GeomHPolytope.mem_faceSet_iff.mp hx
    refine ⟨(h ⟨x, hxP⟩).1, GeomHPolytope.mem_faceSet_iff.mpr ⟨(h ⟨x, hxP⟩).2, fun j hj ↦ ?_⟩⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hxi : (⟨x, hxP⟩ : P.carrier) ∈ P.carrierFacet i :=
      GeomHPolytope.mem_carrierFacet_iff.mpr (GeomHPolytope.mem_facet_iff.mpr ⟨hxP, hxf i hi⟩)
    exact (GeomHPolytope.mem_facet_iff.mp
      (GeomHPolytope.mem_carrierFacet_iff.mp ((hmem_facet ⟨x, hxP⟩ i).mp hxi))).2
  · rintro ⟨y, hy⟩
    obtain ⟨hyQ, hyf⟩ := GeomHPolytope.mem_faceSet_iff.mp hy
    refine ⟨(h.symm ⟨y, hyQ⟩).1,
      GeomHPolytope.mem_faceSet_iff.mpr ⟨(h.symm ⟨y, hyQ⟩).2, fun i hi ↦ ?_⟩⟩
    have hyb : (⟨y, hyQ⟩ : Q.carrier) ∈ Q.carrierFacet (β i) :=
      GeomHPolytope.mem_carrierFacet_iff.mpr (GeomHPolytope.mem_facet_iff.mpr
        ⟨hyQ, hyf (β i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)⟩)
    have hxi : h.symm ⟨y, hyQ⟩ ∈ P.carrierFacet i :=
      (hmem_facet (h.symm ⟨y, hyQ⟩) i).mpr (by simpa using hyb)
    exact (GeomHPolytope.mem_facet_iff.mp (GeomHPolytope.mem_carrierFacet_iff.mp hxi)).2

/-- **Quasitoric realizability obstruction for small covers**: if a small cover
`SmallCoverManifold P.carrierFacet lam` over a compact simple $H$-polytope `P` (`hlam` unimodularly
split) is weakly equivariantly homeomorphic to the conjugation fixed-point locus
`Function.fixedPoints (quasitoricConj Q.carrierFacet Λ')` of *any* quasitoric manifold over a
compact simple $H$-polytope `Q` (`hΛ'` unimodularly split), then `P` itself admits an integral
characteristic map `Λ : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ)` unimodularly split on `P.toFaceLowerSet`. -/
theorem exists_unimodularlySplit_of_weakEquivariantHomeomorph_quasitoricConjFixed
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {n d : ℕ}
    {P : GeomHPolytope ι n} {Q : GeomHPolytope ι' d}
    (hP : P.IsCompactSimpleHPolytope) (hQ : Q.IsCompactSimpleHPolytope)
    {lam : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)}
    (hlam : lam.IsUnimodularlySplit P.toFaceLowerSet)
    {Λ' : (ι' → ℤ) →ₗ[ℤ] (Fin d → ℤ)}
    (hΛ' : Λ'.IsUnimodularlySplit Q.toFaceLowerSet)
    (Φ : PaperLib.AlgebraicTopology.WeakEquivariantHomeomorph (Fin n → ℤˣ) (Fin d → ℤˣ)
      (SmallCoverManifold P.carrierFacet lam)
      (Function.fixedPoints (quasitoricConj Q.carrierFacet Λ'))) :
    ∃ Λ : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ), Λ.IsUnimodularlySplit P.toFaceLowerSet := by
  let Ψ := Φ.trans (polytopeQuasitoricConjFixedWeakEquivariantHomeomorph Q hΛ')
  obtain ⟨hnd, β, hnerve⟩ :=
    eq_and_exists_geomNerve_equiv_of_smallCoverWeakEquivariantHomeomorph
      hP hQ hlam hΛ'.modTwoReduction Ψ
  subst hnd
  let Λ : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
    Λ'.comp (LinearEquiv.funCongrLeft ℤ ℤ β.symm).toLinearMap
  refine ⟨Λ, LinearMap.isUnimodularlySplit_iff.mpr fun σ hσ ↦ ?_⟩
  have hσ_mem : σ ∈ P.geomNerve := GeomHPolytope.coe_mem_toFaceLowerSet_iff.mp hσ
  let σ' : Finset ι' := σ.map β.toEmbedding
  have hσ'_mem : (σ' : Set ι') ∈ Q.toFaceLowerSet :=
    GeomHPolytope.coe_mem_toFaceLowerSet_iff.mpr ((hnerve σ).mp hσ_mem)
  obtain ⟨r', hr'⟩ := hΛ' σ' hσ'_mem
  let eσ : σ ≃ σ' :=
    { toFun := fun i ↦ ⟨β i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
      invFun := fun j ↦ ⟨β.symm j.1, by
        obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp j.2
        simpa [← hij] using hi⟩
      left_inv := fun i ↦ Subtype.ext (β.symm_apply_apply i.1)
      right_inv := fun j ↦ Subtype.ext (β.apply_symm_apply j.1) }
  let eqv := LinearEquiv.funCongrLeft ℤ ℤ eσ
  refine ⟨eqv.toLinearMap.comp r', LinearMap.ext fun u ↦ ?_⟩
  have hface : Λ.faceRestrict (σ : Set ι) u = Λ'.faceRestrict (σ' : Set ι') (eqv.symm u) := by
    change Λ' (fun j ↦ LinearMap.zeroExtend ℤ (σ : Set ι) u (β.symm j)) =
      Λ' (LinearMap.zeroExtend ℤ (σ' : Set ι') (eqv.symm u))
    congr 1; funext j
    by_cases hj : j ∈ (σ' : Set ι')
    · have hi : β.symm j ∈ (σ : Set ι) := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj; simpa using hi
      rw [LinearMap.zeroExtend_apply_mem u hi, LinearMap.zeroExtend_apply_mem _ hj]; rfl
    · have hi : β.symm j ∉ (σ : Set ι) := fun hi ↦
        hj (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨β.symm j, hi, β.apply_symm_apply j⟩))
      rw [LinearMap.zeroExtend_apply_notMem u hi, LinearMap.zeroExtend_apply_notMem _ hj]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hface]
  exact (congrArg eqv (LinearMap.congr_fun hr' (eqv.symm u))).trans (eqv.apply_symm_apply u)

end NerveReconstruction

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- For every `n ≥ 1`, the standard simplex small cover ($\simeq \mathbb{R}P^n$) is `Nontrivial`. -/
instance instNontrivialSmallCoverStdSimplex (n : ℕ) :
    Nontrivial (SmallCoverManifold (stdSimplexFacet (n + 1))
      (stdSimplexCharMap (n + 1)).modTwoReduction) := by
  let x₀ : stdSimplexCarrier (n + 1) := ⟨0, fun _ ↦ le_rfl, by simp⟩
  let x₁ : stdSimplexCarrier (n + 1) :=
    ⟨Pi.single (0 : Fin (n + 1)) (1 : ℝ), fun j ↦ by by_cases hj : j = 0 <;> simp [hj], by simp⟩
  refine ⟨smallCoverMk _ _ x₀ 1, smallCoverMk _ _ x₁ 1, fun h ↦ ?_⟩
  have hx := congrArg (fun p ↦ (smallCoverOrbitProj _ _ p).1 0) h; simp [x₀, x₁] at hx

/-- The conjugation fixed-point locus of the standard `(n + 1)`-simplex quasitoric manifold is
`Nontrivial`. -/
instance instNontrivialFixedPointsQuasitoricConjStdSimplex (n : ℕ) :
    Nontrivial (Function.fixedPoints
      (quasitoricConj (stdSimplexFacet (n + 1)) (stdSimplexCharMap (n + 1)))) := by
  have hmem : ∀ x : stdSimplexCarrier (n + 1),
      activeFacetSet (stdSimplexFacet (n + 1)) x ∈
        LowerSet.Iio (Set.univ : Set (Fin (n + 2))) := fun x ↦ by
    change activeFacetSet (stdSimplexFacet (n + 1)) x < Set.univ
    rw [Set.ssubset_univ_iff]
    intro huniv
    have h0 : ∀ j : Fin (n + 1), x.1 j = 0 := fun j ↦
      (mem_stdSimplexFacet_castSucc_iff j x).mp
        (mem_activeFacetSet_iff.mp (huniv ▸ Set.mem_univ j.castSucc))
    have h1 : ∑ j : Fin (n + 1), x.1 j = 1 :=
      (mem_stdSimplexFacet_last_iff x).mp
        (mem_activeFacetSet_iff.mp (huniv ▸ Set.mem_univ (Fin.last (n + 1))))
    simp [h0] at h1
  let e := (quasitoricConjFixedWeakEquivariantHomeomorph
    (isClosed_stdSimplexFacet (n + 1))
    (isUnimodularlySplit_stdSimplexCharMap (n + 1)) hmem).toHomeomorph
  exact e.toEquiv.nontrivial

end Witnesses

end TopologicalSpace
