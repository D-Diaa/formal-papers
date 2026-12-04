module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import PaperLib.Geometry.Toric.SimplicialCone
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine

/-!
# Toric Wall Geometry, Adjacent Maximal Cones, and Smooth Wall Relations

For a finite fan `Φ` in an integral lattice `i : N →+ V`, this module develops the cone-dimension
and wall-geometry foundations for smooth and complete fans (Cox–Little–Schenck §§3.1, 6.1, 6.4):
full-dimensional maximal cones, codimension-one walls, primitive wall normals, unique pairs of
adjacent maximal cones across a wall, smooth wall relations, dual-basis facet characterizations for
regular maximal cones, two-dimensional regular cone generation, and concrete witnesses on
`projectiveLineFan`.

## Main declarations

- `TauCeti.Toric.Fan.coneDim`, `TauCeti.Toric.Fan.IsMaximalCone`, `TauCeti.Toric.Fan.IsWall`:
  cone dimension, full-dimensional maximal cones, and codimension-one walls, together with the
  complete-fan equivalence `IsComplete.isMaximalCone_iff_maximal`.
- `TauCeti.Toric.Fan.exists_isPrimitive_wallNormal`, `TauCeti.Toric.Fan.wallNormal_unique_sign`,
  `TauCeti.Toric.Fan.existsUnique_adjacentMaximalCones`,
  `TauCeti.Toric.Fan.existsUnique_wallRelation`: primitive wall normals, the two opposite adjacent
  maximal cones across a wall, and the smooth wall relation
  `u_{ρ₁} + u_{ρ₂} = ∑_{ρ ⊆ τ} c_ρ u_ρ`.
- `TauCeti.Toric.Fan.IsRegular.existsUnique_oppositeRay_of_isWall`,
  `TauCeti.Toric.Fan.IsRegular.maximalCone_basis_and_facets`,
  `TauCeti.Toric.Fan.IsRegular.cone_eq_hull_two_rays`: opposite-ray uniqueness for a wall inside a
  regular maximal cone, the lattice-basis and dual-coordinate facet description of a regular
  maximal cone, and the two-ray hull characterization of regular two-dimensional cones.
- `TauCeti.Toric.Fan.isMaximalCone_affineRayCone_projectiveLineFan`,
  `TauCeti.Toric.Fan.isMaximalCone_negativeRayCone_projectiveLineFan`,
  `TauCeti.Toric.Fan.isWall_bot_projectiveLineFan`,
  `TauCeti.Toric.Fan.wallRelation_projectiveLineFan`: concrete maximal-cone, wall, and smooth
  wall-relation witnesses on `projectiveLineFan` under standard Lean axioms.
-/

public section

namespace TauCeti.Toric.Fan

section ConeDimensionAndMaximal

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The dimension of a pointed cone `σ` in `V`, defined as the real dimension of its linear span. -/
noncomputable def coneDim (σ : PointedCone ℝ V) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (σ : Set V))

/-- Definitional unfolding of `coneDim`. -/
theorem coneDim_def (σ : PointedCone ℝ V) :
    coneDim σ = Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) := (rfl)

/-- The trivial cone `⊥` has dimension zero. -/
@[simp, grind =]
theorem coneDim_bot : coneDim (⊥ : PointedCone ℝ V) = 0 := by
  simp [coneDim_def]

/-- For a simplicial toric cone, `coneDim σ` equals the number of rays of `σ`. -/
theorem coneDim_eq_card_rays {σ : PointedCone ℝ V} (hσ : IsSimplicialCone i σ) :
    coneDim σ = Nat.card (ToricRay σ) :=
  hσ.finrank_span

/-- For a regular cone, `coneDim σ` equals the number of rays of `σ`. -/
theorem coneDim_eq_card_rays_of_isRegular (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) : coneDim σ = Nat.card (ToricRay σ) :=
  coneDim_eq_card_rays (hσ.isSimplicialCone hi)

/-- For a cone of a fan `Φ`, `coneDim σ` is bounded above by the lattice rank `finrank ℤ N`. -/
theorem coneDim_le_finrank (Φ : Fan i) (σ : PointedCone ℝ V) :
    coneDim σ ≤ Module.finrank ℤ N := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  rw [coneDim_def, Φ.lattice.finrank_eq]
  exact Submodule.finrank_le _

/-- `coneDim` is monotone with respect to cone inclusion. -/
theorem coneDim_mono (Φ : Fan i) {τ σ : PointedCone ℝ V} (h : τ ≤ σ) :
    coneDim τ ≤ coneDim σ := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  exact Submodule.finrank_mono (Submodule.span_mono h)

/-- A cone `σ` of a fan `Φ` is *maximal* (full-dimensional) when `σ ∈ Φ.cones` and
`coneDim σ = Module.finrank ℤ N`. -/
def IsMaximalCone (Φ : Fan i) (σ : PointedCone ℝ V) : Prop :=
  σ ∈ Φ.cones ∧ Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Module.finrank ℤ N

/-- Definitional characterization of `Φ.IsMaximalCone σ`. -/
@[grind =]
theorem isMaximalCone_iff (Φ : Fan i) {σ : PointedCone ℝ V} :
    Φ.IsMaximalCone σ ↔
      σ ∈ Φ.cones ∧ Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Module.finrank ℤ N :=
  Iff.rfl

/-- The trivial cone `⊥` is maximal in `Φ` iff `⊥ ∈ Φ.cones` and the ambient lattice has rank
zero. -/
@[simp, grind =]
theorem isMaximalCone_bot_iff (Φ : Fan i) :
    Φ.IsMaximalCone ⊥ ↔ (⊥ : PointedCone ℝ V) ∈ Φ.cones ∧ Module.finrank ℤ N = 0 := by
  rw [isMaximalCone_iff, ← coneDim_def, coneDim_bot, eq_comm]

/-- `Φ.IsMaximalCone σ` is equivalent to `σ ∈ Φ.cones` and `Submodule.span ℝ (σ : Set V) = ⊤`. -/
theorem isMaximalCone_iff_span_eq_top (Φ : Fan i) {σ : PointedCone ℝ V} :
    Φ.IsMaximalCone σ ↔ σ ∈ Φ.cones ∧ Submodule.span ℝ (σ : Set V) = ⊤ := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  rw [isMaximalCone_iff, Φ.lattice.finrank_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ Submodule.eq_top_of_finrank_eq h, fun h ↦ by rw [h, finrank_top]⟩

/-- A *wall* of `Φ` is a codimension-one cone `τ ∈ Φ.cones`, expressed without natural subtraction
as `Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) + 1 = Module.finrank ℤ N`. -/
def IsWall (Φ : Fan i) (τ : PointedCone ℝ V) : Prop :=
  τ ∈ Φ.cones ∧ Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) + 1 = Module.finrank ℤ N

/-- Definitional characterization of `Φ.IsWall τ`. -/
@[grind =]
theorem isWall_iff (Φ : Fan i) {τ : PointedCone ℝ V} :
    Φ.IsWall τ ↔
      τ ∈ Φ.cones ∧ Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) + 1 = Module.finrank ℤ N :=
  Iff.rfl

/-- The trivial cone `⊥` is a wall of `Φ` iff `⊥ ∈ Φ.cones` and the ambient lattice has rank
one. -/
@[simp, grind =]
theorem isWall_bot_iff (Φ : Fan i) :
    Φ.IsWall ⊥ ↔ (⊥ : PointedCone ℝ V) ∈ Φ.cones ∧ Module.finrank ℤ N = 1 := by
  rw [isWall_iff, ← coneDim_def, coneDim_bot, zero_add, eq_comm]

/-- A cone cannot simultaneously be a maximal cone and a wall. -/
theorem IsMaximalCone.not_isWall {Φ : Fan i} {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) :
    ¬ Φ.IsWall σ := fun hτ ↦ by
  have := hσ.2
  have := hτ.2
  omega

/-- Auxiliary: transport a finitely generated pointed cone to `Fin d → ℝ` via a real basis to show
that its preimage along a real affine line is closed in `ℝ`. -/
private lemma isClosed_preimage_line_of_fg (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ.FG)
    (a b : V) : IsClosed {t : ℝ | a + t • b ∈ σ} := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  let B := Module.finBasis ℝ V
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := B.equivFun
  let C : PointedCone ℝ (Fin (Module.finrank ℝ V) → ℝ) := σ.map (e : V →ₗ[ℝ] _)
  have hCfg : C.FG := hσ.map _
  obtain ⟨s, hs⟩ := PointedCone.fg_iff_dualFG.1 hCfg
  have hCclosed : IsClosed (C : Set (Fin (Module.finrank ℝ V) → ℝ)) := by
    rw [← hs]
    exact PointedCone.isClosed_dual (fun _ ↦ LinearMap.continuous_of_finiteDimensional _)
  have hcont : Continuous (fun t : ℝ ↦ e a + t • e b) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre : {t : ℝ | a + t • b ∈ σ} = (fun t : ℝ ↦ e a + t • e b) ⁻¹' (C : Set _) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, C]
    constructor
    · intro ht
      exact ⟨a + t • b, ht, by simp⟩
    · rintro ⟨x, hx, hxe⟩
      have : x = a + t • b := e.injective (by simpa using hxe)
      exact this ▸ hx
  rw [hpre]
  exact hCclosed.preimage hcont

/-- Every complete fan has a cover by its maximal cones. -/
theorem IsComplete.exists_mem_isMaximalCone {Φ : Fan i} (hΦ : Φ.IsComplete) (v : V) :
    ∃ σ : PointedCone ℝ V, Φ.IsMaximalCone σ ∧ v ∈ σ := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  let S : Set (PointedCone ℝ V) := {τ ∈ Φ.cones | ¬ Φ.IsMaximalCone τ}
  have hSfin : S.Finite := Φ.finite_cones.subset fun _ h ↦ h.1
  have _ : Finite S := hSfin.to_subtype
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun τ : S ↦ Submodule.span ℝ (τ.1 : Set V))
    (fun τ htop ↦ τ.2.2 ((Φ.isMaximalCone_iff_span_eq_top).2 ⟨τ.2.1, htop⟩))
  let x : ℕ → V := fun n ↦ v + (n : ℝ)⁻¹ • w
  have hbad_fin : {n : ℕ | 1 ≤ n ∧ ∃ τ ∈ S, x n ∈ Submodule.span ℝ (τ : Set V)}.Finite := by
    rw [show {n : ℕ | 1 ≤ n ∧ ∃ τ ∈ S, x n ∈ Submodule.span ℝ (τ : Set V)} =
        ⋃ τ ∈ S, {n : ℕ | 1 ≤ n ∧ x n ∈ Submodule.span ℝ (τ : Set V)} by ext; simp]
    refine hSfin.biUnion fun τ hτ ↦ Set.Subsingleton.finite fun m hm k hk ↦ ?_
    by_contra hmk
    have hdiff : x m - x k = ((m : ℝ)⁻¹ - (k : ℝ)⁻¹) • w := by simp [x, sub_smul]
    exact hw ⟨τ, hτ⟩ (((Submodule.span ℝ (τ : Set V)).smul_mem_iff fun heq ↦
      hmk (Nat.cast_injective (inv_inj.1 (sub_eq_zero.1 heq)))).1
      (hdiff ▸ Submodule.sub_mem _ hm.2 hk.2))
  let M : Set (PointedCone ℝ V) := {σ | Φ.IsMaximalCone σ}
  have hev_max : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ)⁻¹ ∈ ⋃ σ ∈ M, {t : ℝ | v + t • w ∈ σ} := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
      Nat.cofinite_eq_atTop ▸ hbad_fin.compl_mem_cofinite] with n hn1 hn
    obtain ⟨σ, hσ, hxσ⟩ := Φ.isComplete_iff.1 hΦ (x n)
    by_cases hmax : Φ.IsMaximalCone σ
    · exact Set.mem_biUnion hmax hxσ
    · exact absurd ⟨hn1, σ, ⟨hσ, hmax⟩, Submodule.subset_span hxσ⟩ hn
  have hMfin : M.Finite := Φ.finite_cones.subset fun _ h ↦ h.1
  have hclosed : IsClosed (⋃ σ ∈ M, {t : ℝ | v + t • w ∈ σ}) :=
    hMfin.isClosed_biUnion fun σ hσ ↦
      isClosed_preimage_line_of_fg Φ (Φ.isToricCone hσ.1).fg v w
  have h0 : (0 : ℝ) ∈ ⋃ σ ∈ M, {t : ℝ | v + t • w ∈ σ} :=
    hclosed.mem_of_tendsto tendsto_inv_atTop_nhds_zero_nat hev_max
  obtain ⟨σ, hσ, hvσ⟩ := Set.mem_iUnion₂.1 h0
  exact ⟨σ, hσ, by simpa using hvσ⟩

/-- On a complete fan, every maximal-under-inclusion cone is full-dimensional. -/
theorem IsComplete.isMaximalCone_of_maximal {Φ : Fan i} (hΦ : Φ.IsComplete)
    {σ : PointedCone ℝ V} (hσ : Maximal (· ∈ Φ.cones) σ) : Φ.IsMaximalCone σ := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  rw [isMaximalCone_iff_span_eq_top]
  refine ⟨hσ.prop, ?_⟩
  by_contra htop
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ Submodule.span ℝ (σ : Set V) := by
    by_contra hall
    push Not at hall
    exact htop (Submodule.eq_top_iff'.2 hall)
  let F := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ.prop).fg
  let u : V := i (∑ ρ ∈ F, primitiveGenerator Φ.lattice (Φ.isToricCone hσ.prop) ρ)
  have hu : u ∈ σ := by
    simp only [u, map_sum]
    refine σ.sum_mem fun ρ _ ↦ ?_
    exact ρ.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ.prop) ρ)
  have hinf : ∃ τ ∈ Φ.cones, Set.Infinite {n : ℕ | u + ((n + 1 : ℕ) : ℝ)⁻¹ • w ∈ τ} := by
    have huniv :
        (Set.univ : Set ℕ) = ⋃ τ ∈ Φ.cones, {n : ℕ | u + ((n + 1 : ℕ) : ℝ)⁻¹ • w ∈ τ} := by
      ext n
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff, exists_prop]
      exact Φ.isComplete_iff.1 hΦ (u + ((n + 1 : ℕ) : ℝ)⁻¹ • w)
    by_contra hfin
    push Not at hfin
    have hfinU : (Set.univ : Set ℕ).Finite := by
      rw [huniv]
      exact Φ.finite_cones.biUnion fun τ hτ ↦ hfin τ hτ
    exact Set.infinite_univ hfinU
  obtain ⟨τ, hτ, hτinf⟩ := hinf
  have hclosed : IsClosed {t : ℝ | u + t • w ∈ τ} :=
    isClosed_preimage_line_of_fg Φ (Φ.isToricCone hτ).fg u w
  have huτ : u ∈ τ := by
    have hfreq : ∃ᶠ n in Filter.atTop, ((n + 1 : ℕ) : ℝ)⁻¹ ∈ {t : ℝ | u + t • w ∈ τ} := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hN⟩ := hτinf.exists_gt N
      exact ⟨n, hN.le, hn⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have h0 : (0 : ℝ) ∈ {t : ℝ | u + t • w ∈ τ} :=
      hclosed.mem_of_frequently_of_tendsto hfreq htend
    simpa using h0
  have hface : (σ ⊓ τ).IsFaceOf σ := Φ.inf_isFaceOf_left hσ.prop hτ
  have hσle : σ ≤ σ ⊓ τ :=
    (Φ.isToricCone hσ.prop).le_of_isFaceOf_of_sum_primitiveGenerator_mem Φ.lattice hface ⟨hu, huτ⟩
  have hστ : σ ≤ τ := hσle.trans inf_le_right
  have hτeq : τ = σ := le_antisymm (hσ.2 hτ hστ) hστ
  obtain ⟨n, hn⟩ := hτinf.nonempty
  rw [hτeq] at hn
  have hpos : ((n + 1 : ℕ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hmem : ((n + 1 : ℕ) : ℝ)⁻¹ • w ∈ Submodule.span ℝ (σ : Set V) := by
    have := Submodule.sub_mem (Submodule.span ℝ (σ : Set V))
      (Submodule.subset_span hn) (Submodule.subset_span hu)
    simpa using this
  exact hw (((Submodule.span ℝ (σ : Set V)).smul_mem_iff hpos).1 hmem)

/-- Every full-dimensional cone of a fan `Φ` is maximal with respect to inclusion in `Φ.cones`. -/
theorem IsMaximalCone.maximal {Φ : Fan i} {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) :
    Maximal (· ∈ Φ.cones) σ := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  refine ⟨hσ.1, fun τ hτ hστ ↦ ?_⟩
  by_contra hnot
  have hface : σ.IsFaceOf τ := Φ.isFaceOf_of_le hτ hσ.1 hστ
  obtain ⟨f, _, hf_zero⟩ := hface.exists_nonneg_linear_zero_iff (Φ.isToricCone hτ).fg
  have hker : Submodule.span ℝ (σ : Set V) ≤ LinearMap.ker f :=
    Submodule.span_le.2 fun x hx ↦ (hf_zero x (hστ hx)).2 hx
  rw [(Φ.isMaximalCone_iff_span_eq_top).1 hσ |>.2] at hker
  have hf0 : f = 0 := LinearMap.ext fun x ↦ hker trivial
  have hτle : τ ≤ σ := fun x hx ↦ (hf_zero x hx).1 (by simp [hf0])
  exact hnot hτle

/-- On a complete fan `Φ`, full-dimensional cones coincide with maximal cones under inclusion. -/
theorem IsComplete.isMaximalCone_iff_maximal {Φ : Fan i} (hΦ : Φ.IsComplete)
    {σ : PointedCone ℝ V} : Φ.IsMaximalCone σ ↔ Maximal (· ∈ Φ.cones) σ :=
  ⟨fun h ↦ h.maximal, fun h ↦ hΦ.isMaximalCone_of_maximal h⟩

/-- On a complete fan `Φ`, every cone `σ ∈ Φ.cones` is contained in a full-dimensional cone. -/
theorem IsComplete.exists_le_isMaximalCone {Φ : Fan i} (hΦ : Φ.IsComplete)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) :
    ∃ τ : PointedCone ℝ V, σ ≤ τ ∧ Φ.IsMaximalCone τ := by
  obtain ⟨τ, hστ, hτmax⟩ := Φ.finite_cones.exists_le_maximal hσ
  exact ⟨τ, hστ, hΦ.isMaximalCone_of_maximal hτmax⟩

/-- Two maximal cones of a complete fan have equal real characters if they agree on one of them. -/
theorem IsMaximalCone.character_unique {Φ : Fan i} {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ)
    {m₁ m₂ : N →+ ℤ}
    (h : ∀ x ∈ σ, Φ.lattice.realCharacter m₁ x = Φ.lattice.realCharacter m₂ x) : m₁ = m₂ := by
  apply Φ.lattice.realCharacter_injective
  ext x
  have htop : Submodule.span ℝ (σ : Set V) = ⊤ := (Φ.isMaximalCone_iff_span_eq_top).1 hσ |>.2
  have hker : (⊤ : Submodule ℝ V) ≤
      LinearMap.ker (Φ.lattice.realCharacter m₁ - Φ.lattice.realCharacter m₂) := by
    rw [← htop]
    exact Submodule.span_le.2 fun y hy ↦ by simp [LinearMap.mem_ker, h y hy]
  exact sub_eq_zero.1 (hker trivial)

end ConeDimensionAndMaximal

section WallNormalAndAdjacentCones

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every regular wall `τ` admits an integral basis of `N` whose first `ToricRay τ` vectors are the
primitive ray generators of `τ` and with a single complementary basis vector. -/
private lemma exists_wall_basis {Φ : Fan i} (hreg : Φ.IsRegular) {τ : PointedCone ℝ V}
    (hτ : Φ.IsWall τ) :
    ∃ b : Module.Basis (ToricRay τ ⊕ Fin 1) ℤ N,
      ∀ ρ : ToricRay τ, b (Sum.inl ρ) = primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) ρ := by
  have hτreg : IsRegularCone i τ := (Fan.isRegular_iff.1 hreg) τ hτ.1
  obtain ⟨l, b, hb⟩ := hτreg.exists_basis_sum
  have _ : Module.Free ℤ N := Φ.lattice.free
  have _ : Module.Finite ℤ N := Φ.lattice.finite
  have _ : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ.1).fg
  have hcard : Nat.card (ToricRay τ) + l = Module.finrank ℤ N := by
    have hfr := Module.finrank_eq_nat_card_basis b
    rw [Nat.card_sum, Nat.card_fin] at hfr
    exact hfr.symm
  have hdim : Nat.card (ToricRay τ) = Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) :=
    (coneDim_eq_card_rays_of_isRegular Φ.lattice hτreg).symm
  have hl : l = 1 := by
    have hwall := hτ.2
    omega
  subst hl
  refine ⟨b, fun ρ ↦ (hb ρ).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1)⟩

/-- Every wall `τ` of a regular fan `Φ` admits a primitive integral normal character `m : N →+ ℤ`
whose real extension has kernel `Submodule.span ℝ (τ : Set V)`. -/
theorem exists_isPrimitive_wallNormal {Φ : Fan i} (hreg : Φ.IsRegular) {τ : PointedCone ℝ V}
    (hτ : Φ.IsWall τ) :
    ∃ m : N →+ ℤ, IsPrimitive m ∧
      LinearMap.ker (Φ.lattice.realCharacter m) = Submodule.span ℝ (τ : Set V) := by
  obtain ⟨b, hb⟩ := exists_wall_basis hreg hτ
  let m : N →+ ℤ := (b.coord (Sum.inr 0)).toAddMonoidHom
  have hm_prim : IsPrimitive m := by
    rw [isPrimitive_def]
    refine ⟨LinearMap.mk ⟨fun f ↦ f (b (Sum.inr 0)), fun _ _ ↦ rfl⟩ (fun _ _ ↦ by simp), ?_⟩
    simp [m]
  have hm_ker : LinearMap.ker (Φ.lattice.realCharacter m) = Submodule.span ℝ (τ : Set V) := by
    have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
    have hspan_le : Submodule.span ℝ (τ : Set V) ≤ LinearMap.ker (Φ.lattice.realCharacter m) := by
      rw [← (Φ.isToricCone hτ.1).hull_primitiveGenerator Φ.lattice]
      refine Submodule.span_le.2 fun x hx ↦ ?_
      change Φ.lattice.realCharacter m x = 0
      rw [← LinearMap.mem_ker]
      have hx' : x ∈ Submodule.span ℝ (i '' Set.range
          (primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1))) :=
        PointedCone.hull_le_span ℝ _ hx
      refine (Submodule.span_le.2 ?_) hx'
      rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      change Φ.lattice.realCharacter m (i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) ρ)) = 0
      rw [IsIntegralLattice.realCharacter_apply, ← hb ρ]
      have h0 : m (b (Sum.inl ρ)) = 0 := by
        change b.coord (Sum.inr 0) (b (Sum.inl ρ)) = 0
        simp
      simp [h0]
    have h1 : Φ.lattice.realCharacter m (i (b (Sum.inr 0))) = 1 := by
      rw [IsIntegralLattice.realCharacter_apply]
      change ((b.coord (Sum.inr 0) (b (Sum.inr 0)) : ℤ) : ℝ) = 1
      simp
    have hsurj : LinearMap.range (Φ.lattice.realCharacter m) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      exact ⟨r • i (b (Sum.inr 0)), by simp [h1]⟩
    have hfin_ker :
        Module.finrank ℝ (LinearMap.ker (Φ.lattice.realCharacter m)) + 1 = Module.finrank ℝ V := by
      have hnull := LinearMap.finrank_range_add_finrank_ker (Φ.lattice.realCharacter m)
      rw [hsurj, finrank_top, Module.finrank_self] at hnull
      omega
    have hfin_eq :
        Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) =
          Module.finrank ℝ (LinearMap.ker (Φ.lattice.realCharacter m)) := by
      have h1 := hτ.2
      rw [Φ.lattice.finrank_eq] at h1
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hspan_le hfin_eq).symm
  exact ⟨m, hm_prim, hm_ker⟩

/-- Any two primitive integral characters with kernel `Submodule.span ℝ (τ : Set V)` on a regular
wall `τ` agree up to sign. -/
theorem wallNormal_unique_sign {Φ : Fan i} (hreg : Φ.IsRegular) {τ : PointedCone ℝ V}
    (hτ : Φ.IsWall τ) {m₁ m₂ : N →+ ℤ} (h₁ : IsPrimitive m₁) (h₂ : IsPrimitive m₂)
    (hk₁ : LinearMap.ker (Φ.lattice.realCharacter m₁) = Submodule.span ℝ (τ : Set V))
    (hk₂ : LinearMap.ker (Φ.lattice.realCharacter m₂) = Submodule.span ℝ (τ : Set V)) :
    m₁ = m₂ ∨ m₁ = -m₂ := by
  obtain ⟨b, hb⟩ := exists_wall_basis hreg hτ
  let m₀ : N →+ ℤ := (b.coord (Sum.inr 0)).toAddMonoidHom
  have hmul : ∀ m : N →+ ℤ,
      LinearMap.ker (Φ.lattice.realCharacter m) = Submodule.span ℝ (τ : Set V) →
      m = m (b (Sum.inr 0)) • m₀ := by
    intro m hkm
    apply AddMonoidHom.toIntLinearMap_injective
    apply b.ext
    rintro (ρ | j)
    · have hmem : i (b (Sum.inl ρ)) ∈ Submodule.span ℝ (τ : Set V) := by
        rw [hb ρ]
        exact Submodule.subset_span
          (ρ.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hτ.1) ρ))
      rw [← hkm] at hmem
      have hz : (m (b (Sum.inl ρ)) : ℝ) = 0 := by
        simpa [LinearMap.mem_ker] using hmem
      have hzZ : m (b (Sum.inl ρ)) = 0 := by exact_mod_cast hz
      simp [m₀, hzZ]
    · fin_cases j
      simp [m₀]
  have h1eq := hmul m₁ hk₁
  have h2eq := hmul m₂ hk₂
  have hu1 : IsUnit (m₁ (b (Sum.inr 0))) := by
    rw [isPrimitive_def] at h₁
    obtain ⟨f, hf⟩ := h₁
    rw [h1eq, map_zsmul, zsmul_eq_mul] at hf
    exact isUnit_iff_exists_inv.2 ⟨_, hf⟩
  have hu2 : IsUnit (m₂ (b (Sum.inr 0))) := by
    rw [isPrimitive_def] at h₂
    obtain ⟨f, hf⟩ := h₂
    rw [h2eq, map_zsmul, zsmul_eq_mul] at hf
    exact isUnit_iff_exists_inv.2 ⟨_, hf⟩
  rcases Int.isUnit_iff.1 hu1 with h1v | h1v <;>
    rcases Int.isUnit_iff.1 hu2 with h2v | h2v
  · left; rw [h1eq, h2eq, h1v, h2v]
  · right; rw [h1eq, h2eq, h1v, h2v]; simp
  · right; rw [h1eq, h2eq, h1v, h2v]; simp
  · left; rw [h1eq, h2eq, h1v, h2v]

/-- Auxiliary: given a regular cone `σ` properly containing a wall `τ` of `Φ`, `σ` is maximal and
has a unique ray not contained in `τ`, whose primitive generator evaluates to `±1` under any
primitive normal character `m` of `τ`. -/
private lemma wall_gt_cone_structure {Φ : Fan i} (hreg : Φ.IsRegular) {τ σ : PointedCone ℝ V}
    (hτ : Φ.IsWall τ) (hσ : σ ∈ Φ.cones) (hτσ : τ ≤ σ) (hne : σ ≠ τ) {m : N →+ ℤ}
    (hm_ker : LinearMap.ker (Φ.lattice.realCharacter m) = Submodule.span ℝ (τ : Set V)) :
    Φ.IsMaximalCone σ ∧
      (∃! ρ : Φ.Ray, ρ.toCone.1 ≤ σ ∧ ¬ ρ.toCone.1 ≤ τ) ∧
      ((∀ x ∈ σ, 0 ≤ Φ.lattice.realCharacter m x) ∧ (∃ x ∈ σ, 0 < Φ.lattice.realCharacter m x) ∨
        (∀ x ∈ σ, Φ.lattice.realCharacter m x ≤ 0) ∧
          (∃ x ∈ σ, Φ.lattice.realCharacter m x < 0)) := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  have hσreg : IsRegularCone i σ := (Fan.isRegular_iff.1 hreg) σ hσ
  have hτreg : IsRegularCone i τ := (Fan.isRegular_iff.1 hreg) τ hτ.1
  have hface : τ.IsFaceOf σ := Φ.isFaceOf_of_le hσ hτ.1 hτσ
  have hspan_lt : Submodule.span ℝ (τ : Set V) < Submodule.span ℝ (σ : Set V) := by
    refine lt_of_le_of_ne (Submodule.span_mono hτσ) fun heq ↦ hne ?_
    obtain ⟨f, _, hf_zero⟩ := hface.exists_nonneg_linear_zero_iff (Φ.isToricCone hσ).fg
    have hker : Submodule.span ℝ (τ : Set V) ≤ LinearMap.ker f :=
      Submodule.span_le.2 fun x hx ↦ (hf_zero x (hτσ hx)).2 hx
    rw [heq] at hker
    exact le_antisymm (fun x hx ↦ (hf_zero x hx).1 (hker (Submodule.subset_span hx))) hτσ
  have hfin_lt :
      Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) <
        Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) :=
    Submodule.finrank_lt_finrank_of_lt hspan_lt
  have hσmax : Φ.IsMaximalCone σ := by
    refine ⟨hσ, ?_⟩
    have hle := Φ.coneDim_le_finrank σ
    rw [coneDim_def] at hle
    have hwall := hτ.2
    omega
  -- Count rays of `τ` inside `σ`
  have hcard_σ : Nat.card (ToricRay σ) = Module.finrank ℤ N := by
    rw [← coneDim_eq_card_rays_of_isRegular Φ.lattice hσreg, coneDim_def, hσmax.2]
  have hcard_τ : Nat.card (ToricRay τ) + 1 = Module.finrank ℤ N := by
    rw [← coneDim_eq_card_rays_of_isRegular Φ.lattice hτreg, coneDim_def, hτ.2]
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg (Φ.isToricCone hσ).fg
  have _ : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ.1).fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  let _ : Fintype (ToricRay τ) := Fintype.ofFinite (ToricRay τ)
  classical
  let sτ : Finset (ToricRay σ) := ToricRay.faceFinset hface (Φ.isToricCone hτ.1).fg
  have hsτ_card : sτ.card = Nat.card (ToricRay τ) := by
    have hmap : sτ = Finset.univ.map (ToricRay.faceEmbedding hface) := by
      ext r
      simp only [sτ, ToricRay.mem_faceFinset, Finset.mem_map, Finset.mem_univ, true_and]
      have := ToricRay.range_faceEmbedding hface
      exact (Set.ext_iff.1 this r).symm
    rw [hmap, Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]
  have hdiff_card : (Finset.univ \ sτ).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hsτ_card]
    omega
  obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.1 hdiff_card
  have hr₀_not_le : ¬ r₀.toPointedCone ≤ τ := by
    have hr₀_mem : r₀ ∈ Finset.univ \ sτ := by rw [hr₀_eq]; simp
    simpa [sτ, ToricRay.mem_faceFinset] using hr₀_mem
  have hr₀_unique : ∀ r : ToricRay σ, ¬ r.toPointedCone ≤ τ → r = r₀ := by
    intro r hr
    have hrmem : r ∈ Finset.univ \ sτ := by
      simp [sτ, ToricRay.mem_faceFinset, hr]
    rw [hr₀_eq, Finset.mem_singleton] at hrmem
    exact hrmem
  let ρ₀ : Φ.Ray := Ray.ofToricRay Φ ⟨σ, hσ⟩ r₀
  have hρ₀ : ∃! ρ : Φ.Ray, ρ.toCone.1 ≤ σ ∧ ¬ ρ.toCone.1 ≤ τ := by
    refine ⟨ρ₀, ⟨?_, ?_⟩, fun ρ ⟨hρσ, hρτ⟩ ↦ ?_⟩
    · rw [Ray.toCone_ofToricRay]; exact r₀.1.isFaceOf.le
    · rw [Ray.toCone_ofToricRay]; exact hr₀_not_le
    · have hr : ρ.toToricRay Φ ⟨σ, hσ⟩ hρσ = r₀ := by
        apply hr₀_unique
        rw [Ray.toPointedCone_toToricRay]
        exact hρτ
      have hcone : ρ.toCone.1 = ρ₀.toCone.1 := by
        calc
          ρ.toCone.1 = (ρ.toToricRay Φ ⟨σ, hσ⟩ hρσ).toPointedCone :=
            (Ray.toPointedCone_toToricRay Φ ρ ⟨σ, hσ⟩ hρσ).symm
          _ = r₀.toPointedCone := congrArg ToricRay.toPointedCone hr
          _ = ρ₀.toCone.1 := (Ray.toCone_ofToricRay Φ ⟨σ, hσ⟩ r₀).symm
      exact Subtype.ext (Subtype.ext hcone)
  -- Check sign of `m` on `σ` via its ray generators
  have hm_r₀_ne : m (Φ.rayGenerator ρ₀) ≠ 0 := by
    intro h0
    have hmem : i (Φ.rayGenerator ρ₀) ∈ Submodule.span ℝ (τ : Set V) := by
      rw [← hm_ker, LinearMap.mem_ker, IsIntegralLattice.realCharacter_apply, h0, Int.cast_zero]
    have hspan_le : Submodule.span ℝ (σ : Set V) ≤ Submodule.span ℝ (τ : Set V) := by
      have hσ_eq : σ = PointedCone.hull ℝ
          ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) :=
        (Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩).symm
      rw [hσ_eq]
      refine Submodule.span_le.2 fun x hx ↦ ?_
      have hx' := PointedCone.hull_le_span ℝ _ hx
      refine (Submodule.span_le.2 ?_) hx'
      rintro _ ⟨ρ, hρσ, rfl⟩
      by_cases hρτ : ρ.toCone.1 ≤ τ
      · exact Submodule.subset_span (hρτ (Φ.rayGenerator_mem ρ))
      · have heq : ρ = ρ₀ := hρ₀.unique ⟨hρσ, hρτ⟩
          ⟨by rw [Ray.toCone_ofToricRay]; exact r₀.1.isFaceOf.le,
            by rw [Ray.toCone_ofToricRay]; exact hr₀_not_le⟩
        exact heq ▸ hmem
    exact hspan_lt.not_ge hspan_le
  have hsign :
      (∀ x ∈ σ, 0 ≤ Φ.lattice.realCharacter m x) ∧ (∃ x ∈ σ, 0 < Φ.lattice.realCharacter m x) ∨
        (∀ x ∈ σ, Φ.lattice.realCharacter m x ≤ 0) ∧
          (∃ x ∈ σ, Φ.lattice.realCharacter m x < 0) := by
    have hnonneg_of_pos : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
        0 < s * m (Φ.rayGenerator ρ₀) →
        (∀ x ∈ σ, 0 ≤ Φ.lattice.realCharacter (s • m) x) ∧
          ∃ x ∈ σ, 0 < Φ.lattice.realCharacter (s • m) x := by
      intro s _ hspos
      have hmem_dual : s • m ∈ dualSemigroup Φ.lattice σ := by
        rw [Φ.mem_dualSemigroup_iff_rayGenerator ⟨σ, hσ⟩]
        intro ρ hρσ
        by_cases hρτ : ρ.toCone.1 ≤ τ
        · have hmem : i (Φ.rayGenerator ρ) ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
            rw [hm_ker]; exact Submodule.subset_span (hρτ (Φ.rayGenerator_mem ρ))
          have hz : (m (Φ.rayGenerator ρ) : ℝ) = 0 := by simpa [LinearMap.mem_ker] using hmem
          have hzZ : m (Φ.rayGenerator ρ) = 0 := by exact_mod_cast hz
          simp [hzZ]
        · have heq : ρ = ρ₀ := hρ₀.unique ⟨hρσ, hρτ⟩
            ⟨by rw [Ray.toCone_ofToricRay]; exact r₀.1.isFaceOf.le,
              by rw [Ray.toCone_ofToricRay]; exact hr₀_not_le⟩
          rw [heq]
          simpa [zsmul_eq_mul] using hspos.le
      refine ⟨fun x hx ↦ (mem_dualSemigroup Φ.lattice (s • m)).1 hmem_dual hx,
        i (Φ.rayGenerator ρ₀),
        Φ.rayGenerator_mem_of_le (σ := ⟨σ, hσ⟩) (Ray.toCone_ofToricRay_le Φ ⟨σ, hσ⟩ r₀), ?_⟩
      rw [IsIntegralLattice.realCharacter_apply]
      have : (0 : ℤ) < (s • m) (Φ.rayGenerator ρ₀) := by simpa [zsmul_eq_mul] using hspos
      exact_mod_cast this
    rcases lt_or_gt_of_ne hm_r₀_ne with hlt | hgt
    · right
      obtain ⟨h1, x, hx, h2⟩ := hnonneg_of_pos (-1) (Or.inr rfl) (by linarith)
      refine ⟨fun y hy ↦ ?_, x, hx, ?_⟩
      · have := h1 y hy
        simp only [neg_one_zsmul, map_neg, LinearMap.neg_apply, Left.nonneg_neg_iff] at this
        exact this
      · simp only [neg_one_zsmul, map_neg, LinearMap.neg_apply, Left.neg_pos_iff] at h2
        exact h2
    · left
      obtain ⟨h1, x, hx, h2⟩ := hnonneg_of_pos 1 (Or.inl rfl) (by linarith)
      exact ⟨fun y hy ↦ by simpa using h1 y hy, x, hx, by simpa using h2⟩
  exact ⟨hσmax, hρ₀, hsign⟩

/-- Auxiliary: if `m` is a primitive wall normal of `τ` and `σ` is a regular cone properly
containing `τ` with unique opposite ray `ρ₀`, then `m (Φ.rayGenerator ρ₀) = 1` on the positive
side and `-1` on the negative side. -/
private lemma wallNormal_apply_oppositeRay {Φ : Fan i} (hreg : Φ.IsRegular) {τ σ : PointedCone ℝ V}
    (hτ : Φ.IsWall τ) (hσ : Φ.IsMaximalCone σ) (hτσ : τ ≤ σ) {m : N →+ ℤ}
    (hm_prim : IsPrimitive m)
    (hm_ker : LinearMap.ker (Φ.lattice.realCharacter m) = Submodule.span ℝ (τ : Set V))
    {ρ₀ : Φ.Ray} (hρ₀σ : ρ₀.toCone.1 ≤ σ) (hρ₀τ : ¬ ρ₀.toCone.1 ≤ τ) :
    m (Φ.rayGenerator ρ₀) = 1 ∨ m (Φ.rayGenerator ρ₀) = -1 := by
  have hσreg : IsRegularCone i σ := (Fan.isRegular_iff.1 hreg) σ hσ.1
  obtain ⟨l, b, hb⟩ := hσreg.exists_basis_sum
  have _ : Module.Free ℤ N := Φ.lattice.free
  have _ : Module.Finite ℤ N := Φ.lattice.finite
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg (Φ.isToricCone hσ.1).fg
  have hl : l = 0 := by
    have hfr := Module.finrank_eq_nat_card_basis b
    rw [Nat.card_sum, Nat.card_fin, ← coneDim_eq_card_rays_of_isRegular Φ.lattice hσreg,
      coneDim_def, hσ.2] at hfr
    omega
  subst hl
  let bσ : Module.Basis (ToricRay σ) ℤ N :=
    b.reindex ((Equiv.sumEmpty (ToricRay σ) (Fin 0)).trans (Equiv.refl _))
  have hbσ : ∀ r : ToricRay σ, bσ r = primitiveGenerator Φ.lattice (Φ.isToricCone hσ.1) r := by
    intro r
    have hmem : bσ r = b (Sum.inl r) := by
      simp [bσ, Module.Basis.reindex_apply]
    rw [hmem]
    exact (hb r).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ.1)
  let r₀ : ToricRay σ := ρ₀.toToricRay Φ ⟨σ, hσ.1⟩ hρ₀σ
  have hm_eq : m = m (Φ.rayGenerator ρ₀) • (bσ.coord r₀).toAddMonoidHom := by
    apply AddMonoidHom.toIntLinearMap_injective
    apply bσ.ext
    intro r
    by_cases hr : r = r₀
    · subst hr
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.smul_apply, smul_eq_mul,
        LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, mul_one]
      rw [hbσ r₀, Φ.primitiveGenerator_toToricRay]
    · have hne : σ ≠ τ := fun heq ↦ hρ₀τ (heq ▸ hρ₀σ)
      have ⟨_, huniq, _⟩ := wall_gt_cone_structure hreg hτ hσ.1 hτσ hne hm_ker
      have hr_le_τ : r.toPointedCone ≤ τ := by
        by_contra hnot
        let ρr : Φ.Ray := Ray.ofToricRay Φ ⟨σ, hσ.1⟩ r
        have hρr_eq : ρr = ρ₀ := huniq.unique
          ⟨by rw [Ray.toCone_ofToricRay]; exact r.1.isFaceOf.le,
            by rw [Ray.toCone_ofToricRay]; exact hnot⟩
          ⟨hρ₀σ, hρ₀τ⟩
        apply hr
        apply ToricRay.toPointedCone_injective
        calc
          r.toPointedCone = ρr.toCone.1 := (Ray.toCone_ofToricRay Φ ⟨σ, hσ.1⟩ r).symm
          _ = ρ₀.toCone.1 := congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.1) hρr_eq
          _ = r₀.toPointedCone := (Ray.toPointedCone_toToricRay Φ ρ₀ ⟨σ, hσ.1⟩ hρ₀σ).symm
      have hmem : i (bσ r) ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
        rw [hm_ker, hbσ r]
        exact Submodule.subset_span
          (hr_le_τ (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ.1) r))
      have hz : (m (bσ r) : ℝ) = 0 := by simpa [LinearMap.mem_ker] using hmem
      have hzZ : m (bσ r) = 0 := by exact_mod_cast hz
      simp [hzZ, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hr)]
  rw [isPrimitive_def] at hm_prim
  obtain ⟨f, hf⟩ := hm_prim
  rw [hm_eq, map_zsmul, zsmul_eq_mul] at hf
  exact Int.isUnit_iff.1 (isUnit_iff_exists_inv.2 ⟨_, hf⟩)

/-- Every wall `τ` of a smooth complete fan `Φ` with primitive normal `m` is a facet of a unique
pair `(σ₁, σ₂)` of maximal cones lying strictly on the positive and negative sides of `m`.
Moreover, every cone of `Φ` strictly containing `τ` is either `σ₁` or `σ₂`, and `σ₁ ⊓ σ₂ = τ`. -/
theorem existsUnique_adjacentMaximalCones {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) {m : N →+ ℤ} (hm_prim : IsPrimitive m)
    (hm_ker : LinearMap.ker (Φ.lattice.realCharacter m) = Submodule.span ℝ (τ : Set V)) :
    ∃! p : PointedCone ℝ V × PointedCone ℝ V,
      Φ.IsMaximalCone p.1 ∧ Φ.IsMaximalCone p.2 ∧
      τ ≤ p.1 ∧ τ ≤ p.2 ∧ p.1 ⊓ p.2 = τ ∧
      (∀ x ∈ p.1, 0 ≤ Φ.lattice.realCharacter m x) ∧
      (∃ x ∈ p.1, 0 < Φ.lattice.realCharacter m x) ∧
      (∀ x ∈ p.2, Φ.lattice.realCharacter m x ≤ 0) ∧
      (∃ x ∈ p.2, Φ.lattice.realCharacter m x < 0) ∧
      (∀ σ ∈ Φ.cones, τ ≤ σ → σ ≠ τ → σ = p.1 ∨ σ = p.2) := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  -- Pick the barycenter `u` of `τ` and a vector `w` with `realCharacter m w = 1`
  let F := ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) (Φ.isToricCone hτ.1).fg
  let u : V := i (∑ ρ ∈ F, primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) ρ)
  have huτ : u ∈ τ := by
    simp only [u, map_sum]
    refine τ.sum_mem fun ρ _ ↦ ?_
    exact ρ.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hτ.1) ρ)
  have hmu : Φ.lattice.realCharacter m u = 0 := by
    have : u ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
      rw [hm_ker]; exact Submodule.subset_span huτ
    exact this
  obtain ⟨w, hmw⟩ : ∃ w : V, Φ.lattice.realCharacter m w = 1 := by
    have hne : Φ.lattice.realCharacter m ≠ 0 := by
      intro h0
      have : (⊤ : Submodule ℝ V) = Submodule.span ℝ (τ : Set V) := by
        rw [← hm_ker, h0]; simp
      have hfin := congrArg (fun S : Submodule ℝ V ↦ Module.finrank ℝ S) this
      rw [finrank_top, ← Φ.lattice.finrank_eq] at hfin
      have := hτ.2
      omega
    obtain ⟨v, hv⟩ : ∃ v : V, Φ.lattice.realCharacter m v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (LinearMap.ext hall)
    exact ⟨(Φ.lattice.realCharacter m v)⁻¹ • v, by simp [hv]⟩
  -- Construct a maximal cone on each side `s ∈ {1, -1}`
  have hexists_side : ∀ s : ℝ, s ≠ 0 →
      ∃ σ : PointedCone ℝ V, Φ.IsMaximalCone σ ∧ τ ≤ σ ∧
        (∀ x ∈ σ, 0 ≤ s * Φ.lattice.realCharacter m x) ∧
        (∃ x ∈ σ, 0 < s * Φ.lattice.realCharacter m x) := by
    intro s hs
    have hinf : ∃ σ ∈ Φ.cones,
        Set.Infinite {n : ℕ | u + ((n + 1 : ℕ) : ℝ)⁻¹ • (s • w) ∈ σ} := by
      have huniv :
          (Set.univ : Set ℕ) =
            ⋃ σ ∈ Φ.cones, {n : ℕ | u + ((n + 1 : ℕ) : ℝ)⁻¹ • (s • w) ∈ σ} := by
        ext n
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff, exists_prop]
        exact Φ.isComplete_iff.1 hcomp (u + ((n + 1 : ℕ) : ℝ)⁻¹ • (s • w))
      by_contra hfin
      push Not at hfin
      exact Set.infinite_univ (huniv ▸ Φ.finite_cones.biUnion fun σ hσ ↦ hfin σ hσ)
    obtain ⟨σ, hσ, hσinf⟩ := hinf
    have hclosed : IsClosed {t : ℝ | u + t • (s • w) ∈ σ} :=
      isClosed_preimage_line_of_fg Φ (Φ.isToricCone hσ).fg u (s • w)
    have huσ : u ∈ σ := by
      have hfreq : ∃ᶠ n in Filter.atTop,
          ((n + 1 : ℕ) : ℝ)⁻¹ ∈ {t : ℝ | u + t • (s • w) ∈ σ} := by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨n, hn, hN⟩ := hσinf.exists_gt N
        exact ⟨n, hN.le, hn⟩
      have htend : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      simpa using hclosed.mem_of_frequently_of_tendsto hfreq htend
    have hτσ : τ ≤ σ :=
      ((Φ.isToricCone hτ.1).le_of_isFaceOf_of_sum_primitiveGenerator_mem Φ.lattice
        (Φ.inf_isFaceOf_left hτ.1 hσ) ⟨huτ, huσ⟩).trans inf_le_right
    obtain ⟨n, hn⟩ := hσinf.nonempty
    have hval : Φ.lattice.realCharacter m (u + ((n + 1 : ℕ) : ℝ)⁻¹ • (s • w)) =
        ((n + 1 : ℕ) : ℝ)⁻¹ * s := by
      simp [hmu, hmw]
    have hσne : σ ≠ τ := by
      intro heq
      rw [heq] at hn
      have hz : Φ.lattice.realCharacter m (u + ((n + 1 : ℕ) : ℝ)⁻¹ • (s • w)) = 0 := by
        have : u + ((n + 1 : ℕ) : ℝ)⁻¹ • (s • w) ∈
            LinearMap.ker (Φ.lattice.realCharacter m) := by
          rw [hm_ker]; exact Submodule.subset_span hn
        exact this
      rw [hval] at hz
      have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      exact mul_ne_zero hinv hs hz
    have ⟨hσmax, _, hsign⟩ := wall_gt_cone_structure hreg hτ hσ hτσ hσne hm_ker
    have hs_pos : 0 < s * Φ.lattice.realCharacter m (u + ((n + 1 : ℕ) : ℝ)⁻¹ • (s • w)) := by
      rw [hval]
      have hsq : 0 < s * s := mul_self_pos.2 hs
      have hinv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (by positivity)
      nlinarith
    rcases hsign with ⟨hge, _⟩ | ⟨hle, _⟩
    · have hsgt : 0 < s := by
        have hge_pt := hge _ hn
        rw [hval] at hge_pt
        have hinv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (by positivity)
        have : 0 ≤ s := nonneg_of_mul_nonneg_right hge_pt hinv
        exact lt_of_le_of_ne this hs.symm
      exact ⟨σ, hσmax, hτσ, fun x hx ↦ mul_nonneg hsgt.le (hge x hx),
        _, hn, hs_pos⟩
    · have hslt : s < 0 := by
        have hle_pt := hle _ hn
        rw [hval] at hle_pt
        have hinv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (by positivity)
        have : s ≤ 0 := nonpos_of_mul_nonpos_right hle_pt hinv
        exact lt_of_le_of_ne this hs
      exact ⟨σ, hσmax, hτσ, fun x hx ↦ mul_nonneg_of_nonpos_of_nonpos hslt.le (hle x hx),
        _, hn, hs_pos⟩
  obtain ⟨σ₁, hσ₁max, hτσ₁, hσ₁ge, hσ₁pos⟩ := hexists_side 1 one_ne_zero
  obtain ⟨σ₂, hσ₂max, hτσ₂, hσ₂le, hσ₂neg⟩ := hexists_side (-1) (neg_ne_zero.2 one_ne_zero)
  simp only [one_mul] at hσ₁ge hσ₁pos
  simp only [neg_one_mul, Left.nonneg_neg_iff, Left.neg_pos_iff] at hσ₂le hσ₂neg
  -- Uniqueness on the same side: two maximal cones on the same side of `τ` must coincide!
  have hsame_side : ∀ {σ σ' : PointedCone ℝ V},
      σ ∈ Φ.cones → σ' ∈ Φ.cones → τ ≤ σ → τ ≤ σ' →
      ((∀ x ∈ σ, 0 ≤ Φ.lattice.realCharacter m x) ∧ (∃ x ∈ σ, 0 < Φ.lattice.realCharacter m x) ∧
        (∀ x ∈ σ', 0 ≤ Φ.lattice.realCharacter m x) ∧
          (∃ x ∈ σ', 0 < Φ.lattice.realCharacter m x) ∨
       (∀ x ∈ σ, Φ.lattice.realCharacter m x ≤ 0) ∧ (∃ x ∈ σ, Φ.lattice.realCharacter m x < 0) ∧
        (∀ x ∈ σ', Φ.lattice.realCharacter m x ≤ 0) ∧
          (∃ x ∈ σ', Φ.lattice.realCharacter m x < 0)) →
      σ = σ' := by
    intro σ σ' hσ hσ' hτσ hτσ' hside
    have hσne : σ ≠ τ := by
      intro heq
      rcases hside with ⟨_, ⟨x, hx, hpos⟩, _, _⟩ | ⟨_, ⟨x, hx, hneg⟩, _, _⟩
      · have : x ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
          rw [hm_ker]; exact Submodule.subset_span (heq ▸ hx)
        exact hpos.ne' this
      · have : x ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
          rw [hm_ker]; exact Submodule.subset_span (heq ▸ hx)
        exact hneg.ne this
    have hσ'ne : σ' ≠ τ := by
      intro heq
      rcases hside with ⟨_, _, _, ⟨x, hx, hpos⟩⟩ | ⟨_, _, _, ⟨x, hx, hneg⟩⟩
      · have : x ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
          rw [hm_ker]; exact Submodule.subset_span (heq ▸ hx)
        exact hpos.ne' this
      · have : x ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
          rw [hm_ker]; exact Submodule.subset_span (heq ▸ hx)
        exact hneg.ne this
    have ⟨hσmax, ⟨ρ, ⟨hρσ, hρτ⟩, _⟩, _⟩ :=
      wall_gt_cone_structure hreg hτ hσ hτσ hσne hm_ker
    have ⟨hσ'max, ⟨ρ', ⟨hρ'σ', hρ'τ⟩, _⟩, _⟩ :=
      wall_gt_cone_structure hreg hτ hσ' hτσ' hσ'ne hm_ker
    have hmρ := wallNormal_apply_oppositeRay hreg hτ hσmax hτσ hm_prim hm_ker hρσ hρτ
    have hmρ' := wallNormal_apply_oppositeRay hreg hτ hσ'max hτσ' hm_prim hm_ker hρ'σ' hρ'τ
    have hsame_val : m (Φ.rayGenerator ρ) = m (Φ.rayGenerator ρ') := by
      have hρmem : i (Φ.rayGenerator ρ) ∈ σ := hρσ (Φ.rayGenerator_mem ρ)
      have hρ'mem : i (Φ.rayGenerator ρ') ∈ σ' := hρ'σ' (Φ.rayGenerator_mem ρ')
      rcases hside with ⟨hge, _, hge', _⟩ | ⟨hle, _, hle', _⟩
      · have h1 : (0 : ℝ) ≤ m (Φ.rayGenerator ρ) := by simpa using hge _ hρmem
        have h2 : (0 : ℝ) ≤ m (Φ.rayGenerator ρ') := by simpa using hge' _ hρ'mem
        have h1Z : (0 : ℤ) ≤ m (Φ.rayGenerator ρ) := by exact_mod_cast h1
        have h2Z : (0 : ℤ) ≤ m (Φ.rayGenerator ρ') := by exact_mod_cast h2
        omega
      · have h1 : (m (Φ.rayGenerator ρ) : ℝ) ≤ 0 := by simpa using hle _ hρmem
        have h2 : (m (Φ.rayGenerator ρ') : ℝ) ≤ 0 := by simpa using hle' _ hρ'mem
        have h1Z : m (Φ.rayGenerator ρ) ≤ 0 := by exact_mod_cast h1
        have h2Z : m (Φ.rayGenerator ρ') ≤ 0 := by exact_mod_cast h2
        omega
    -- Express `i (u_ρ) - i (u_{ρ'})` as a real linear combination of rays of `τ`
    obtain ⟨b, hb⟩ := exists_wall_basis hreg hτ
    have _ : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ.1).fg
    let _ : Fintype (ToricRay τ) := Fintype.ofFinite (ToricRay τ)
    have hdiff_repr :
        i (Φ.rayGenerator ρ) - i (Φ.rayGenerator ρ') =
          ∑ r : ToricRay τ,
            ((b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inl r) : ℤ) : ℝ) •
              i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) r) := by
      have hcoord0 : b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inr 0) = 0 := by
        have hsum := b.sum_repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ')
        have hm0 : ∀ r : ToricRay τ, m (b (Sum.inl r)) = 0 := by
          intro r
          have : i (b (Sum.inl r)) ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
            rw [hm_ker, hb r]
            exact Submodule.subset_span
              (r.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hτ.1) r))
          have hz : (m (b (Sum.inl r)) : ℝ) = 0 := by simpa [LinearMap.mem_ker] using this
          exact_mod_cast hz
        have hmb_ne : m (b (Sum.inr 0)) ≠ 0 := by
          intro h0
          have hm_zero : m = 0 := by
            apply AddMonoidHom.toIntLinearMap_injective
            apply b.ext
            rintro (r | j)
            · simp [hm0 r]
            · fin_cases j; simp [h0]
          exact hm_prim.ne_zero hm_zero
        have happ := congrArg m hsum
        rw [map_sum, Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add] at happ
        · simp only [Fin.sum_univ_one, map_zsmul, zsmul_eq_mul] at happ
          have hm_diff : m (Φ.rayGenerator ρ - Φ.rayGenerator ρ') = 0 := by
            rw [map_sub, hsame_val, sub_self]
          rw [hm_diff] at happ
          exact (mul_eq_zero.1 happ).resolve_right hmb_ne
        · intro r _
          simp [hm0 r]
      have hsum := b.sum_repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ')
      have hsum' : Φ.rayGenerator ρ - Φ.rayGenerator ρ' =
          ∑ r : ToricRay τ,
            b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inl r) •
              primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) r := by
        calc
          Φ.rayGenerator ρ - Φ.rayGenerator ρ' =
              ∑ x : ToricRay τ ⊕ Fin 1,
                b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') x • b x := hsum.symm
          _ = (∑ r : ToricRay τ,
                b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inl r) • b (Sum.inl r)) +
              b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inr 0) • b (Sum.inr 0) := by
            rw [Fintype.sum_sum_type, Fin.sum_univ_one]
          _ = ∑ r : ToricRay τ,
                b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inl r) •
                  primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) r := by
            rw [hcoord0, zero_smul, add_zero]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [hb r]
      calc
        i (Φ.rayGenerator ρ) - i (Φ.rayGenerator ρ') =
            i (Φ.rayGenerator ρ - Φ.rayGenerator ρ') := (map_sub i _ _).symm
        _ = i (∑ r : ToricRay τ,
              b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inl r) •
                primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) r) := congrArg i hsum'
        _ = ∑ r : ToricRay τ,
              ((b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inl r) : ℤ) : ℝ) •
                i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) r) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    -- Choose `K : ℝ` large enough so `K + c_r ≥ 0` for all `r : ToricRay τ`
    let c : ToricRay τ → ℝ := fun r ↦
      ((b.repr (Φ.rayGenerator ρ - Φ.rayGenerator ρ') (Sum.inl r) : ℤ) : ℝ)
    let K : ℝ := 1 + ∑ r : ToricRay τ, |c r|
    have hK_nonneg : 0 ≤ K := by
      have : (0 : ℝ) ≤ ∑ r : ToricRay τ, |c r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hKc : ∀ r : ToricRay τ, 0 ≤ K + c r := by
      intro r
      have hle : |c r| ≤ ∑ r' : ToricRay τ, |c r'| :=
        Finset.single_le_sum (f := fun r' : ToricRay τ ↦ |c r'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
      have hneg : -|c r| ≤ c r := neg_abs_le (c r)
      linarith
    let u₀ : V := ∑ r : ToricRay τ, i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) r)
    have hu₀τ : u₀ ∈ τ := τ.sum_mem fun r _ ↦
      r.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hτ.1) r)
    let z : V := i (Φ.rayGenerator ρ) + K • u₀
    have hzσ : z ∈ σ := σ.add_mem (hρσ (Φ.rayGenerator_mem ρ)) (σ.smul_mem hK_nonneg (hτσ hu₀τ))
    have hzσ' : z ∈ σ' := by
      have hz_eq : z = i (Φ.rayGenerator ρ') +
          ∑ r : ToricRay τ,
            (K + c r) • i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) r) := by
        simp only [z, u₀, Finset.smul_sum, add_smul, Finset.sum_add_distrib]
        have : i (Φ.rayGenerator ρ) = i (Φ.rayGenerator ρ') +
            ∑ r : ToricRay τ,
              c r • i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1) r) := by
          rw [← hdiff_repr]; abel
        rw [this]
        abel
      rw [hz_eq]
      refine σ'.add_mem (hρ'σ' (Φ.rayGenerator_mem ρ')) (σ'.sum_mem fun r _ ↦ ?_)
      exact σ'.smul_mem (hKc r) (hτσ' (r.1.isFaceOf.le
        (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hτ.1) r)))
    -- `z ∈ σ ⊓ σ'`, and `z ∉ τ` because `realCharacter m z = m(u_ρ) ≠ 0`
    have hz_not_τ : z ∉ τ := by
      intro hzτ
      have hmz0 : Φ.lattice.realCharacter m z = 0 := by
        have : z ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
          rw [hm_ker]; exact Submodule.subset_span hzτ
        exact this
      have hmu0 : Φ.lattice.realCharacter m u₀ = 0 := by
        have : u₀ ∈ LinearMap.ker (Φ.lattice.realCharacter m) := by
          rw [hm_ker]; exact Submodule.subset_span hu₀τ
        exact this
      simp only [z, map_add, map_smul, hmu0, smul_zero, add_zero,
        IsIntegralLattice.realCharacter_apply] at hmz0
      have : m (Φ.rayGenerator ρ) = 0 := by exact_mod_cast hmz0
      omega
    -- Since `τ < σ ⊓ σ' ≤ σ`, maximality gives `σ = σ ⊓ σ' = σ'`
    have hinf_mem : σ ⊓ σ' ∈ Φ.cones := Φ.inf_mem hσ hσ'
    have hτ_le_inf : τ ≤ σ ⊓ σ' := le_inf hτσ hτσ'
    have hinf_ne_τ : σ ⊓ σ' ≠ τ := fun heq ↦ hz_not_τ (heq ▸ ⟨hzσ, hzσ'⟩)
    have ⟨hinf_max, _, _⟩ :=
      wall_gt_cone_structure hreg hτ hinf_mem hτ_le_inf hinf_ne_τ hm_ker
    have hσeq : σ = σ ⊓ σ' := le_antisymm (hinf_max.maximal.2 hσ inf_le_left) inf_le_left
    have hσ'eq : σ' = σ ⊓ σ' := le_antisymm (hinf_max.maximal.2 hσ' inf_le_right) inf_le_right
    exact hσeq.trans hσ'eq.symm
  -- Also `σ₁ ⊓ σ₂ = τ`
  have hinf_eq : σ₁ ⊓ σ₂ = τ := by
    refine le_antisymm ?_ (le_inf hτσ₁ hτσ₂)
    intro x ⟨hx₁, hx₂⟩
    by_contra hxτ
    have hne : σ₁ ⊓ σ₂ ≠ τ := fun heq ↦ hxτ (heq ▸ ⟨hx₁, hx₂⟩)
    have ⟨hinf_max, _, _⟩ := wall_gt_cone_structure hreg hτ (Φ.inf_mem hσ₁max.1 hσ₂max.1)
      (le_inf hτσ₁ hτσ₂) hne hm_ker
    have hspan_le : Submodule.span ℝ ((σ₁ ⊓ σ₂ : PointedCone ℝ V) : Set V) ≤
        LinearMap.ker (Φ.lattice.realCharacter m) :=
      Submodule.span_le.2 fun y ⟨hy₁, hy₂⟩ ↦ le_antisymm (hσ₂le y hy₂) (hσ₁ge y hy₁)
    rw [(Φ.isMaximalCone_iff_span_eq_top).1 hinf_max |>.2, hm_ker] at hspan_le
    have hfin := Submodule.finrank_mono hspan_le
    rw [finrank_top, ← Φ.lattice.finrank_eq] at hfin
    have := hτ.2
    omega
  refine ⟨(σ₁, σ₂), ⟨hσ₁max, hσ₂max, hτσ₁, hτσ₂, hinf_eq, hσ₁ge, hσ₁pos, hσ₂le, hσ₂neg, ?_⟩, ?_⟩
  · intro σ hσ hτσ hσne
    have ⟨_, _, hsign⟩ := wall_gt_cone_structure hreg hτ hσ hτσ hσne hm_ker
    rcases hsign with ⟨hge, hpos⟩ | ⟨hle, hneg⟩
    · left; exact hsame_side hσ hσ₁max.1 hτσ hτσ₁ (Or.inl ⟨hge, hpos, hσ₁ge, hσ₁pos⟩)
    · right; exact hsame_side hσ hσ₂max.1 hτσ hτσ₂ (Or.inr ⟨hle, hneg, hσ₂le, hσ₂neg⟩)
  · rintro ⟨τ₁, τ₂⟩ ⟨hτ₁max, hτ₂max, hτle1, hτle2, _, h1ge, h1pos, h2le, h2neg, _⟩
    exact Prod.ext
      (hsame_side hτ₁max.1 hσ₁max.1 hτle1 hτσ₁ (Or.inl ⟨h1ge, h1pos, hσ₁ge, hσ₁pos⟩))
      (hsame_side hτ₂max.1 hσ₂max.1 hτle2 hτσ₂ (Or.inr ⟨h2le, h2neg, hσ₂le, hσ₂neg⟩))

/-- Smooth wall relation: for a wall `τ` of a smooth complete fan `Φ` with distinct adjacent
maximal cones `σ₁, σ₂` and their opposite rays `ρ₁, ρ₂` not contained in `τ`, there exist unique
integers `c : {r : Φ.Ray // r.toCone.1 ≤ τ} → ℤ` such that
`Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂ = ∑ r, c r • Φ.rayGenerator r.1`. -/
theorem existsUnique_wallRelation {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ σ₁ σ₂ : PointedCone ℝ V} (hτ : Φ.IsWall τ)
    (hσ₁ : Φ.IsMaximalCone σ₁) (hσ₂ : Φ.IsMaximalCone σ₂)
    (hτσ₁ : τ ≤ σ₁) (hτσ₂ : τ ≤ σ₂) (hne : σ₁ ≠ σ₂)
    {ρ₁ ρ₂ : Φ.Ray} (hρ₁σ : ρ₁.toCone.1 ≤ σ₁) (hρ₁τ : ¬ ρ₁.toCone.1 ≤ τ)
    (hρ₂σ : ρ₂.toCone.1 ≤ σ₂) (hρ₂τ : ¬ ρ₂.toCone.1 ≤ τ) :
    ∃! c : {r : Φ.Ray // r.toCone.1 ≤ τ} → ℤ,
      Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂ =
        ∑ r ∈ (Set.toFinite (Set.univ : Set {r : Φ.Ray // r.toCone.1 ≤ τ})).toFinset,
          c r • Φ.rayGenerator r.1 := by
  obtain ⟨m, hm_prim, hm_ker⟩ := exists_isPrimitive_wallNormal hreg hτ
  obtain ⟨⟨s₁, s₂⟩, hs_spec, _⟩ := existsUnique_adjacentMaximalCones hreg hcomp hτ hm_prim hm_ker
  have hσ₁_ne_τ : σ₁ ≠ τ := fun heq ↦ hρ₁τ (heq ▸ hρ₁σ)
  have hσ₂_ne_τ : σ₂ ≠ τ := fun heq ↦ hρ₂τ (heq ▸ hρ₂σ)
  have hσ₁_or := hs_spec.2.2.2.2.2.2.2.2.2 σ₁ hσ₁.1 hτσ₁ hσ₁_ne_τ
  have hσ₂_or := hs_spec.2.2.2.2.2.2.2.2.2 σ₂ hσ₂.1 hτσ₂ hσ₂_ne_τ
  have hm₁ := wallNormal_apply_oppositeRay hreg hτ hσ₁ hτσ₁ hm_prim hm_ker hρ₁σ hρ₁τ
  have hm₂ := wallNormal_apply_oppositeRay hreg hτ hσ₂ hτσ₂ hm_prim hm_ker hρ₂σ hρ₂τ
  have hsum_zero : m (Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂) = 0 := by
    rw [map_add]
    have hmem₁ : i (Φ.rayGenerator ρ₁) ∈ σ₁ := hρ₁σ (Φ.rayGenerator_mem ρ₁)
    have hmem₂ : i (Φ.rayGenerator ρ₂) ∈ σ₂ := hρ₂σ (Φ.rayGenerator_mem ρ₂)
    rcases hσ₁_or with rfl | rfl <;> rcases hσ₂_or with h' | h'
    · exact (hne h'.symm).elim
    · subst h'
      have h1 : (0 : ℝ) ≤ m (Φ.rayGenerator ρ₁) := by
        simpa using hs_spec.2.2.2.2.2.1 _ hmem₁
      have h2 : (m (Φ.rayGenerator ρ₂) : ℝ) ≤ 0 := by
        simpa using hs_spec.2.2.2.2.2.2.2.1 _ hmem₂
      have h1Z : (0 : ℤ) ≤ m (Φ.rayGenerator ρ₁) := by exact_mod_cast h1
      have h2Z : m (Φ.rayGenerator ρ₂) ≤ 0 := by exact_mod_cast h2
      omega
    · subst h'
      have h1 : (m (Φ.rayGenerator ρ₁) : ℝ) ≤ 0 := by
        simpa using hs_spec.2.2.2.2.2.2.2.1 _ hmem₁
      have h2 : (0 : ℝ) ≤ m (Φ.rayGenerator ρ₂) := by
        simpa using hs_spec.2.2.2.2.2.1 _ hmem₂
      have h1Z : m (Φ.rayGenerator ρ₁) ≤ 0 := by exact_mod_cast h1
      have h2Z : (0 : ℤ) ≤ m (Φ.rayGenerator ρ₂) := by exact_mod_cast h2
      omega
    · exact (hne h'.symm).elim
  -- Since `m(u_{ρ₁} + u_{ρ₂}) = 0`, `u_{ρ₁} + u_{ρ₂} ∈ coneSublattice i τ = raySublattice i τ`
  have hmem_cone : Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂ ∈ coneSublattice i τ := by
    rw [mem_coneSublattice, ← hm_ker, LinearMap.mem_ker, IsIntegralLattice.realCharacter_apply,
      hsum_zero, Int.cast_zero]
  have hτreg : IsRegularCone i τ := (Fan.isRegular_iff.1 hreg) τ hτ.1
  have hτsimp : IsSimplicialCone i τ := hτreg.isSimplicialCone Φ.lattice
  have hray_eq : TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone hτ.1) = coneSublattice i τ :=
    (hτsimp.coneMultiplicity_eq_one_iff Φ.lattice).1 (hτreg.coneMultiplicity_eq_one Φ.lattice)
  have hmem_ray : Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂ ∈
      TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone hτ.1) := hray_eq ▸ hmem_cone
  let bτ := hτsimp.rayBasis Φ.lattice
  let e : {r : Φ.Ray // r.toCone.1 ≤ τ} ≃ ToricRay τ := Φ.rayEquiv ⟨τ, hτ.1⟩
  let S := (Set.toFinite (Set.univ : Set {r : Φ.Ray // r.toCone.1 ≤ τ})).toFinset
  let c₀ : {r : Φ.Ray // r.toCone.1 ≤ τ} → ℤ := fun r ↦
    bτ.repr ⟨Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂, hmem_ray⟩ (e r)
  have _ : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ.1).fg
  let _ : Fintype (ToricRay τ) := Fintype.ofFinite (ToricRay τ)
  let _ : Fintype {r : Φ.Ray // r.toCone.1 ≤ τ} := Fintype.ofEquiv (ToricRay τ) e.symm
  have hc₀_eq :
      Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂ = ∑ r ∈ S, c₀ r • Φ.rayGenerator r.1 := by
    have hsum := congrArg
      (TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone hτ.1)).subtype
      (bτ.sum_repr ⟨Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂, hmem_ray⟩)
    simp only [map_sum, map_zsmul, AddSubgroup.coe_subtype] at hsum
    rw [← hsum]
    have hS_univ : S = Finset.univ := by ext x; simp [S]
    rw [hS_univ]
    symm
    refine Fintype.sum_equiv e _ _ fun r ↦ ?_
    simp only [c₀, bτ, IsSimplicialCone.coe_rayBasis_apply, e,
      Φ.primitiveGenerator_rayEquiv ⟨τ, hτ.1⟩ r]
  refine ⟨c₀, hc₀_eq, fun c hc ↦ ?_⟩
  -- Uniqueness from ℤ-linear independence of primitive ray generators of `τ`
  have hli : LinearIndependent ℤ fun r : {r : Φ.Ray // r.toCone.1 ≤ τ} ↦ Φ.rayGenerator r.1 := by
    have hli0 := hτsimp.linearIndependent_int_primitiveGenerator Φ.lattice
    have hcomp_eq : (fun r : {r : Φ.Ray // r.toCone.1 ≤ τ} ↦ Φ.rayGenerator r.1) =
        (primitiveGenerator Φ.lattice (Φ.isToricCone hτ.1)) ∘ e := by
      ext r; exact (Φ.primitiveGenerator_rayEquiv ⟨τ, hτ.1⟩ r).symm
    rw [hcomp_eq]
    exact hli0.comp e e.injective
  have hsum_eq : ∑ r ∈ S, (c r - c₀ r) • Φ.rayGenerator r.1 = 0 := by
    rw [Finset.sum_congr rfl fun r _ ↦ sub_smul (c r) (c₀ r) (Φ.rayGenerator r.1),
      Finset.sum_sub_distrib, ← hc₀_eq, ← hc, sub_self]
  ext r
  have hr_mem : r ∈ S := by simp [S]
  have hz := (linearIndependent_iff'.1 hli) S (fun x ↦ c x - c₀ x) hsum_eq r hr_mem
  omega

end WallNormalAndAdjacentCones

section RegularConeHelpers

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every maximal cone `σ` of a regular fan `Φ` containing a wall `τ` has a unique ray not
contained in `τ`. -/
theorem IsRegular.existsUnique_oppositeRay_of_isWall {Φ : Fan i} (hreg : Φ.IsRegular)
    {τ σ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (hσ : Φ.IsMaximalCone σ) (hτσ : τ ≤ σ) :
    ∃! ρ : Φ.Ray, ρ.toCone.1 ≤ σ ∧ ¬ ρ.toCone.1 ≤ τ := by
  obtain ⟨m, -, hm_ker⟩ := exists_isPrimitive_wallNormal hreg hτ
  have hne : σ ≠ τ := fun heq ↦ hσ.not_isWall (heq ▸ hτ)
  exact (wall_gt_cone_structure hreg hτ (Φ.isMaximalCone_iff.1 hσ).1 hτσ hne hm_ker).2.1

/-- For any maximal cone `σ` of a regular fan `Φ`, its primitive ray generators form a `ℤ`-basis
`b` of `N`, every dual coordinate `m_r = b.coord r` is a primitive wall normal for the opposite
facet wall `τ_r`, and `σ = {x ∈ V | ∀ r, 0 ≤ m_r(x)}`. -/
theorem IsRegular.maximalCone_basis_and_facets {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) :
    ∃ b : Module.Basis (ToricRay σ) ℤ N,
      (∀ r : ToricRay σ,
        b r = primitiveGenerator Φ.lattice (Φ.isToricCone (Φ.isMaximalCone_iff.1 hσ).1) r) ∧
      (∀ x : V, x ∈ σ ↔ ∀ r : ToricRay σ,
        0 ≤ Φ.lattice.realCharacter (b.coord r).toAddMonoidHom x) ∧
      (∀ r : ToricRay σ, ∃ τ : PointedCone ℝ V, Φ.IsWall τ ∧ τ ≤ σ ∧
        IsPrimitive (b.coord r).toAddMonoidHom ∧
        LinearMap.ker (Φ.lattice.realCharacter (b.coord r).toAddMonoidHom) =
          Submodule.span ℝ (τ : Set V)) := by
  classical
  obtain ⟨hσmem, hσdim⟩ := Φ.isMaximalCone_iff.1 hσ
  have hσreg : IsRegularCone i σ := (Fan.isRegular_iff.1 hreg) σ hσmem
  obtain ⟨l, b0, hb0⟩ := hσreg.exists_basis_sum
  have _ : Module.Free ℤ N := Φ.lattice.free
  have _ : Module.Finite ℤ N := Φ.lattice.finite
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg (Φ.isToricCone hσmem).fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  have hl : l = 0 := by
    have hfr := Module.finrank_eq_nat_card_basis b0
    rw [Nat.card_sum, Nat.card_fin, ← coneDim_eq_card_rays_of_isRegular Φ.lattice hσreg,
      coneDim_def, hσdim] at hfr
    omega
  subst hl
  let b : Module.Basis (ToricRay σ) ℤ N :=
    b0.reindex ((Equiv.sumEmpty (ToricRay σ) (Fin 0)).trans (Equiv.refl _))
  have hb : ∀ r : ToricRay σ,
      b r = primitiveGenerator Φ.lattice (Φ.isToricCone hσmem) r := fun r ↦ by
    have hmem : b r = b0 (Sum.inl r) := by simp [b, Module.Basis.reindex_apply]
    rw [hmem]
    exact (hb0 r).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσmem)
  let c : Module.Basis (ToricRay σ) ℝ V := Φ.lattice.isBaseChange.basis b
  have hcb : ∀ r : ToricRay σ, c r = i (b r) := fun r ↦ by
    simpa [c] using Φ.lattice.isBaseChange.basis_apply b r
  have hrc : ∀ (r : ToricRay σ) (x : V),
      Φ.lattice.realCharacter (b.coord r).toAddMonoidHom x = c.repr x r := fun r x ↦ by
    have heq : Φ.lattice.realCharacter (b.coord r).toAddMonoidHom = c.coord r := by
      apply c.ext
      intro s
      rw [hcb s, IsIntegralLattice.realCharacter_apply, ← hcb s]
      change ((b.coord r (b s) : ℤ) : ℝ) = c.coord r (c s)
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    exact DFunLike.congr_fun heq x
  have hnonneg_all : ∀ (r : ToricRay σ) {x : V}, x ∈ σ →
      0 ≤ Φ.lattice.realCharacter (b.coord r).toAddMonoidHom x := fun r x hx ↦ by
    rw [← (Φ.isToricCone hσmem).hull_primitiveGenerator Φ.lattice] at hx
    obtain ⟨f, hfsupp, hf_nonneg, hfx⟩ :=
      (PointedCone.mem_hull_image_iff_linearCombination (R := ℝ)).1 hx
    rw [← hfx, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun s hs ↦ ?_
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (hf_nonneg s) ?_
    obtain ⟨r', rfl⟩ := (Finsupp.mem_supported ℝ f).1 hfsupp hs
    rw [← hb r', ← hcb r', hrc r (c r'), Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  refine ⟨b, hb, fun x ↦ ?_, fun r₀ ↦ ?_⟩
  · constructor
    · intro hx r
      exact hnonneg_all r hx
    · intro hnonneg
      rw [← (Φ.isToricCone hσmem).hull_primitiveGenerator Φ.lattice, ← c.sum_repr x]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      have hr : 0 ≤ c.repr x r := (hrc r x) ▸ hnonneg r
      rw [hcb r, hb r]
      exact PointedCone.smul_mem _ hr (PointedCone.subset_hull (R := ℝ) ⟨_, ⟨r, rfl⟩, rfl⟩)
  · let τ : PointedCone ℝ V :=
      σ ⊓ PointedCone.ofSubmodule
        (LinearMap.ker (Φ.lattice.realCharacter (b.coord r₀).toAddMonoidHom))
    have hτface : τ.IsFaceOf σ := PointedCone.isFaceOf_inf_ker fun x hx ↦ hnonneg_all r₀ hx
    have hτmem : τ ∈ Φ.cones := Φ.mem_of_isFaceOf hσmem hτface
    have hprim : IsPrimitive (b.coord r₀).toAddMonoidHom := by
      rw [isPrimitive_def]
      refine ⟨LinearMap.mk ⟨fun f ↦ f (b r₀), fun _ _ ↦ rfl⟩ (fun _ _ ↦ by simp), ?_⟩
      simp
    have hker_eq :
        LinearMap.ker (Φ.lattice.realCharacter (b.coord r₀).toAddMonoidHom) =
          Submodule.span ℝ (τ : Set V) := by
      refine le_antisymm ?_ (Submodule.span_le.2 fun x hx ↦ hx.2)
      intro v hv
      have hvr₀ : c.repr v r₀ = 0 := by simpa [LinearMap.mem_ker, hrc r₀ v] using hv
      rw [← c.sum_repr v]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      by_cases hr : r = r₀
      · subst hr; simp [hvr₀]
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
        · rw [hcb r, hb r]
          exact r.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσmem) r)
        · change Φ.lattice.realCharacter (b.coord r₀).toAddMonoidHom (c r) = 0
          rw [hrc r₀ (c r), Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hr)]
    have hsurj : LinearMap.range (Φ.lattice.realCharacter (b.coord r₀).toAddMonoidHom) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro t
      refine ⟨t • c r₀, ?_⟩
      rw [map_smul, hrc r₀ (c r₀), Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
    have hwall : Φ.IsWall τ := by
      refine ⟨hτmem, ?_⟩
      have hnull := LinearMap.finrank_range_add_finrank_ker
        (Φ.lattice.realCharacter (b.coord r₀).toAddMonoidHom)
      rw [hsurj, finrank_top, Module.finrank_self, hker_eq, ← Φ.lattice.finrank_eq] at hnull
      omega
    exact ⟨τ, hwall, inf_le_left, hprim, hker_eq⟩

/-- Every regular cone `τ` of `Φ` containing exactly two rays is the conical hull of its two
distinct primitive ray generators `ρ₁, ρ₂`. -/
theorem IsRegular.cone_eq_hull_two_rays {Φ : Fan i} {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones)
    (hcard : Nat.card {r : Φ.Ray // r.toCone ≤ ⟨τ, hτ⟩} = 2) :
    ∃ ρ₁ ρ₂ : Φ.Ray, ρ₁ ≠ ρ₂ ∧
      ρ₁.toCone.1 ≤ τ ∧ ρ₂.toCone.1 ≤ τ ∧
      (∀ ρ : Φ.Ray, ρ.toCone.1 ≤ τ ↔ ρ = ρ₁ ∨ ρ = ρ₂) ∧
      τ = PointedCone.hull ℝ {i (Φ.rayGenerator ρ₁), i (Φ.rayGenerator ρ₂)} := by
  classical
  have _ : Finite {r : Φ.Ray // r.toCone ≤ ⟨τ, hτ⟩} := Subtype.finite
  let _ : Fintype {r : Φ.Ray // r.toCone ≤ ⟨τ, hτ⟩} := Fintype.ofFinite _
  have hfin_card : (Finset.univ : Finset {r : Φ.Ray // r.toCone ≤ ⟨τ, hτ⟩}).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨r₁, r₂, hne, hpair⟩ := Finset.card_eq_two.1 hfin_card
  have hne' : r₁.1 ≠ r₂.1 := fun h ↦ hne (Subtype.ext h)
  have hiff : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ τ ↔ ρ = r₁.1 ∨ ρ = r₂.1 := fun ρ ↦ by
    constructor
    · intro hle
      have hmem : (⟨ρ, hle⟩ : {r : Φ.Ray // r.toCone ≤ ⟨τ, hτ⟩}) ∈ ({r₁, r₂} : Finset _) := by
        rw [← hpair]; exact Finset.mem_univ _
      rcases Finset.mem_insert.1 hmem with h1 | h2
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.1 h2))
    · rintro (rfl | rfl)
      · exact r₁.2
      · exact r₂.2
  refine ⟨r₁.1, r₂.1, hne', r₁.2, r₂.2, hiff, ?_⟩
  have hτ_hull : τ = PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨τ, hτ⟩}) :=
    (Φ.hull_rayGenerator_eq_cone ⟨τ, hτ⟩).symm
  refine hτ_hull.trans (congrArg (PointedCone.hull ℝ) ?_)
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    rcases (hiff ρ).1 hρ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨r₁.1, r₁.2, rfl⟩
    · exact ⟨r₂.1, r₂.2, rfl⟩

end RegularConeHelpers

section ConcreteWitnesses

/-- The positive ray cone is a maximal cone of `projectiveLineFan`. -/
theorem isMaximalCone_affineRayCone_projectiveLineFan :
    projectiveLineFan.IsMaximalCone affineRayCone := by
  refine (isComplete_projectiveLineFan.isMaximalCone_iff_maximal).2
    ⟨affineRayCone_mem_projectiveLineFan, fun σ hσ hle ↦ ?_⟩
  rcases mem_projectiveLineFan_cones σ |>.1 hσ with rfl | rfl | rfl
  · have h1 : (1 : Fin 1 → ℝ) ∈ (⊥ : PointedCone ℝ (Fin 1 → ℝ)) :=
      hle ((mem_affineRayCone_iff 1).2 (by norm_num))
    have h0 : (1 : Fin 1 → ℝ) 0 = 0 := by simpa using congrFun ((Submodule.mem_bot ℝ).1 h1) 0
    norm_num at h0
  · exact le_rfl
  · have h1 : (1 : Fin 1 → ℝ) ∈ negativeRayCone :=
      hle ((mem_affineRayCone_iff 1).2 (by norm_num))
    have h0 : (1 : Fin 1 → ℝ) 0 ≤ 0 := (mem_negativeRayCone_iff 1).1 h1
    norm_num at h0

/-- The negative ray cone is a maximal cone of `projectiveLineFan`. -/
theorem isMaximalCone_negativeRayCone_projectiveLineFan :
    projectiveLineFan.IsMaximalCone negativeRayCone := by
  refine (isComplete_projectiveLineFan.isMaximalCone_iff_maximal).2
    ⟨negativeRayCone_mem_projectiveLineFan, fun σ hσ hle ↦ ?_⟩
  rcases mem_projectiveLineFan_cones σ |>.1 hσ with rfl | rfl | rfl
  · have h1 : (-1 : Fin 1 → ℝ) ∈ (⊥ : PointedCone ℝ (Fin 1 → ℝ)) :=
      hle ((mem_negativeRayCone_iff (-1)).2 (by norm_num))
    have h0 : (-1 : Fin 1 → ℝ) 0 = 0 := by simpa using congrFun ((Submodule.mem_bot ℝ).1 h1) 0
    norm_num at h0
  · have h1 : (-1 : Fin 1 → ℝ) ∈ affineRayCone :=
      hle ((mem_negativeRayCone_iff (-1)).2 (by norm_num))
    have h0 : 0 ≤ (-1 : Fin 1 → ℝ) 0 := (mem_affineRayCone_iff (-1)).1 h1
    norm_num at h0
  · exact le_rfl

/-- The origin cone `⊥` is a wall of `projectiveLineFan`. -/
theorem isWall_bot_projectiveLineFan : projectiveLineFan.IsWall ⊥ := by
  rw [isWall_bot_iff]
  exact ⟨(mem_projectiveLineFan_cones ⊥).2 (Or.inl rfl), by simp⟩

/-- Concrete smooth wall relation on `projectiveLineFan`: the two opposite ray generators `1` and
`-1` across the wall `⊥` satisfy `1 + (-1) = 0`. -/
theorem wallRelation_projectiveLineFan :
    ∃ ρ₁ ρ₂ : projectiveLineFan.Ray,
      ρ₁.toCone.1 ≤ affineRayCone ∧ ¬ ρ₁.toCone.1 ≤ ⊥ ∧
      ρ₂.toCone.1 ≤ negativeRayCone ∧ ¬ ρ₂.toCone.1 ≤ ⊥ ∧
      projectiveLineFan.rayGenerator ρ₁ + projectiveLineFan.rayGenerator ρ₂ = 0 := by
  obtain ⟨ρ₁, ⟨hρ₁le, hρ₁not⟩, -⟩ :=
    isRegular_projectiveLineFan.existsUnique_oppositeRay_of_isWall
      isWall_bot_projectiveLineFan isMaximalCone_affineRayCone_projectiveLineFan bot_le
  obtain ⟨ρ₂, ⟨hρ₂le, hρ₂not⟩, -⟩ :=
    isRegular_projectiveLineFan.existsUnique_oppositeRay_of_isWall
      isWall_bot_projectiveLineFan isMaximalCone_negativeRayCone_projectiveLineFan bot_le
  have hne : affineRayCone ≠ negativeRayCone := fun h ↦ by
    have h1 : (1 : Fin 1 → ℝ) ∈ negativeRayCone := h ▸ ((mem_affineRayCone_iff 1).2 (by norm_num))
    have h0 : (1 : Fin 1 → ℝ) 0 ≤ 0 := (mem_negativeRayCone_iff 1).1 h1
    norm_num at h0
  obtain ⟨c, hc, -⟩ := existsUnique_wallRelation isRegular_projectiveLineFan
    isComplete_projectiveLineFan isWall_bot_projectiveLineFan
    isMaximalCone_affineRayCone_projectiveLineFan isMaximalCone_negativeRayCone_projectiveLineFan
    bot_le bot_le hne hρ₁le hρ₁not hρ₂le hρ₂not
  have hempty : ∀ r : {r : projectiveLineFan.Ray // r.toCone.1 ≤ ⊥}, False := fun r ↦ by
    have hbot : r.1.toCone.1 = ⊥ := le_bot_iff.1 r.2
    have hdim := r.1.2
    rw [show r.1.1.1 = (⊥ : PointedCone ℝ (Fin 1 → ℝ)) from hbot, ← coneDim_def,
      coneDim_bot] at hdim
    omega
  have hsum0 :
      (∑ r ∈ (Set.toFinite (Set.univ : Set {r : projectiveLineFan.Ray // r.toCone.1 ≤ ⊥})).toFinset,
        c r • projectiveLineFan.rayGenerator r.1) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ (hempty r).elim
  exact ⟨ρ₁, ρ₂, hρ₁le, hρ₁not, hρ₂le, hρ₂not, hc.trans hsum0⟩

end ConcreteWitnesses

end TauCeti.Toric.Fan
