module

public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive

/-!
# Locally Solid Vector Lattices, Lebesgue Topologies, and Unbounded Convergence

Foundational theory of locally solid vector lattices (locally solid Riesz spaces), order-continuous
(Lebesgue and $\sigma$-Lebesgue) topologies, and unbounded topological convergence
($u\tau$-convergence), built on `PaperLib.Algebra.VectorLattice`:

1. **Locally solid topologies, Lebesgue properties, and $u\tau$-convergence**:
   `PaperLib.LocallySolidTopology`, balancedness of solid subsets
   (`PaperLib.LatticeOrderedAddCommGroup.IsSolid.balanced`),
   `PaperLib.HasLebesgueTopology` (with universe-polymorphic lift
   `PaperLib.HasLebesgueTopology.tendsto_of_tendstoDown`),
   `PaperLib.HasSigmaLebesgueTopology`, and `PaperLib.VectorLattice.UTauTendsto`
   ($x_\alpha \xrightarrow{u\tau} a$).
2. **Modulus domination and uniform continuity of lattice operations**:
   `PaperLib.LocallySolidTopology.tendsto_zero_of_eventually_abs_le`,
   `PaperLib.LocallySolidTopology.tendsto_squeeze`, uniform continuity and continuity of `abs`,
   `⊔`, `⊓`, `posPart`, and `negPart`, and `TopologicalLattice` instances.
3. **Hausdorff consequences, boundedness, and Lebesgue equivalence**:
   Archimedean property (`PaperLib.LocallySolidTopology.isArchimedeanLatticeGroup`), closedness
   of the positive cone (`PaperLib.LocallySolidTopology.isClosed_positiveCone`,
   `OrderClosedTopology`), monotone/antitone limit theorems
   (`PaperLib.LocallySolidTopology.isLUB_of_monotone_tendsto`,
   `PaperLib.LocallySolidTopology.isGLB_of_antitone_tendsto`), closedness of bands
   (`PaperLib.LocallySolidTopology.isClosed_band`), order boundedness vs. von Neumann boundedness
   (`PaperLib.LocallySolidTopology.isVonNBounded_of_isOrderBoundedSet`,
   `PaperLib.LocallySolidTopology.isOrderBoundedSet_of_isVonNBounded`), and equivalence of
   `PaperLib.HasLebesgueTopology` with preservation of `PaperLib.VectorLattice.OrderTendsto`
   (`PaperLib.hasLebesgueTopology_iff_orderTendsto`,
   `PaperLib.HasLebesgueTopology.tendsto_of_orderTendsto`).
4. **Canonical instances and counterexample**:
   `PaperLib.instIsLocallySolidOfHasSolidNorm` (normed vector lattices),
   `PaperLib.instHasLebesgueTopologyReal`, product instances
   `PaperLib.Prod.instIsLocallySolid` and `PaperLib.Pi.instIsLocallySolid`, and the Fréchet
   sequence space witness `PaperLib.not_exists_nhds_zero_isOrderBoundedSet_nat_real` on `ℕ → ℝ`.

## Main declarations

- `PaperLib.LocallySolidTopology`, `PaperLib.locallySolidTopology_iff`,
  `PaperLib.LocallySolidTopology.exists_solid_subset`,
  `PaperLib.LatticeOrderedAddCommGroup.IsSolid.balanced`
- `PaperLib.HasLebesgueTopology`, `PaperLib.hasLebesgueTopology_iff`,
  `PaperLib.HasLebesgueTopology.tendsto_of_tendstoDown`, `PaperLib.HasSigmaLebesgueTopology`,
  `PaperLib.hasSigmaLebesgueTopology_iff`,
  `PaperLib.HasLebesgueTopology.toHasSigmaLebesgueTopology`
- `PaperLib.VectorLattice.UTauTendsto`, `PaperLib.VectorLattice.UTauTendsto.of_tendsto`,
  `PaperLib.VectorLattice.UTauTendsto.tendsto_of_eventually_bdd`
- `PaperLib.LocallySolidTopology.tendsto_zero_of_eventually_abs_le`,
  `PaperLib.LocallySolidTopology.tendsto_zero_of_abs_le`,
  `PaperLib.LocallySolidTopology.tendsto_squeeze`
- `PaperLib.LocallySolidTopology.uniformContinuous_abs`,
  `PaperLib.LocallySolidTopology.uniformContinuous_sup`,
  `PaperLib.LocallySolidTopology.uniformContinuous_inf`,
  `PaperLib.LocallySolidTopology.uniformContinuous_posPart`,
  `PaperLib.LocallySolidTopology.uniformContinuous_negPart`,
  `PaperLib.LocallySolidTopology.instTopologicalLattice`
- `PaperLib.LocallySolidTopology.isArchimedeanLatticeGroup`,
  `PaperLib.LocallySolidTopology.isClosed_positiveCone`,
  `PaperLib.LocallySolidTopology.isLUB_of_monotone_tendsto`,
  `PaperLib.LocallySolidTopology.isGLB_of_antitone_tendsto`,
  `PaperLib.LocallySolidTopology.isClosed_band`
- `PaperLib.LocallySolidTopology.isVonNBounded_of_isOrderBoundedSet`,
  `PaperLib.LocallySolidTopology.isOrderBoundedSet_of_isVonNBounded`,
  `PaperLib.hasLebesgueTopology_iff_orderTendsto`,
  `PaperLib.HasLebesgueTopology.tendsto_of_orderTendsto`
- `PaperLib.instIsLocallySolidOfHasSolidNorm`, `PaperLib.instHasLebesgueTopologyReal`,
  `PaperLib.Prod.instIsLocallySolid`, `PaperLib.Pi.instIsLocallySolid`,
  `PaperLib.not_exists_nhds_zero_isOrderBoundedSet_nat_real`
-/

public section

open scoped Topology Pointwise Uniformity

namespace PaperLib

/-! ### Section 1: Locally Solid Topologies, Lebesgue Properties, and $u\tau$-Convergence -/

section SolidSets

/-- Every solid subset of a real vector lattice is balanced (`‖c‖ ≤ 1 → c • s ⊆ s`), since
`|c • x| = |c| • |x| ≤ |x|` whenever `|c| ≤ 1`. -/
theorem LatticeOrderedAddCommGroup.IsSolid.balanced {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {s : Set E}
    (hs : LatticeOrderedAddCommGroup.IsSolid s) : Balanced ℝ s := by
  rw [balanced_iff_smul_mem]
  intro c hc x hx
  refine hs hx ?_
  rw [VectorLattice.abs_smul]
  have hc1 : |c| ≤ 1 := by simpa [Real.norm_eq_abs] using hc
  have hsub : 0 ≤ (1 - |c|) • |x| := smul_nonneg (sub_nonneg.mpr hc1) (abs_nonneg x)
  rwa [sub_smul, one_smul, sub_nonneg] at hsub

end SolidSets

section LocallySolidDefs

/-- A lattice-ordered additive group `E` equipped with a topology is *locally solid* if the
neighborhood filter `𝓝 0` admits a basis consisting of solid subsets of `E`. -/
class LocallySolidTopology (E : Type*) [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    Prop where
  /-- The neighborhood filter at `0` has a basis of solid `0`-neighborhoods. -/
  hasBasis_solid :
    (𝓝 (0 : E)).HasBasis (fun V : Set E ↦ V ∈ 𝓝 (0 : E) ∧ LatticeOrderedAddCommGroup.IsSolid V) id

@[grind =]
theorem locallySolidTopology_iff {E : Type*} [AddCommGroup E] [Lattice E] [TopologicalSpace E] :
    LocallySolidTopology E ↔
      (𝓝 (0 : E)).HasBasis
        (fun V : Set E ↦ V ∈ 𝓝 (0 : E) ∧ LatticeOrderedAddCommGroup.IsSolid V) id :=
  ⟨fun h ↦ h.hasBasis_solid, fun h ↦ ⟨h⟩⟩

/-- Every neighborhood `U ∈ 𝓝 0` in a locally solid group contains a solid `0`-neighborhood. -/
theorem LocallySolidTopology.exists_solid_subset {E : Type*} [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] [LocallySolidTopology E] {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ V ∈ 𝓝 (0 : E), LatticeOrderedAddCommGroup.IsSolid V ∧ V ⊆ U := by
  rcases LocallySolidTopology.hasBasis_solid.mem_iff.mp hU with ⟨V, ⟨hV₀, hVs⟩, hVU⟩
  exact ⟨V, hV₀, hVs, hVU⟩

/-- Constructor for `LocallySolidTopology` from existence of solid sub-neighborhoods of `0`. -/
theorem LocallySolidTopology.of_exists_solid_subset {E : Type*} [AddCommGroup E] [Lattice E]
    [TopologicalSpace E]
    (h : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), LatticeOrderedAddCommGroup.IsSolid V ∧ V ⊆ U) :
    LocallySolidTopology E where
  hasBasis_solid :=
    { mem_iff' := fun U ↦
        ⟨fun hU ↦ let ⟨V, hV₀, hVs, hVU⟩ := h U hU; ⟨V, ⟨hV₀, hVs⟩, hVU⟩,
         fun ⟨_, ⟨hV₀, _⟩, hVU⟩ ↦ Filter.mem_of_superset hV₀ hVU⟩ }

end LocallySolidDefs

section LebesgueDefs

universe u w

/-- A preordered topological space `E` with `0` has a *Lebesgue topology* (or *order-continuous
topology*) if every nonempty directed net `x_α ↓ 0` in `E` converges topologically to `0`. -/
class HasLebesgueTopology (E : Type u) [Preorder E] [Zero E] [TopologicalSpace E] : Prop where
  /-- Every nonempty directed net decreasing to `0` converges to `0` in `𝓝 0`. -/
  tendsto_zero_of_tendstoDown :
    ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E),
      VectorLattice.TendstoDown x 0 → Filter.Tendsto x Filter.atTop (𝓝 0)

@[grind =]
theorem hasLebesgueTopology_iff {E : Type u} [Preorder E] [Zero E] [TopologicalSpace E] :
    HasLebesgueTopology E ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E),
        VectorLattice.TendstoDown x 0 → Filter.Tendsto x Filter.atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_zero_of_tendstoDown, fun h ↦ ⟨h⟩⟩

/-- **Universe-polymorphic Lebesgue convergence**: in a space `E : Type u` with
`HasLebesgueTopology E`, any nonempty directed net `x : Γ → E` (`Γ : Type w` in an arbitrary
universe `w`) satisfying `x_α ↓ 0` converges to `0` in `𝓝 0`. -/
theorem HasLebesgueTopology.tendsto_of_tendstoDown {E : Type u} {Γ : Type w}
    [Preorder E] [Zero E] [TopologicalSpace E] [HasLebesgueTopology E]
    [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → E}
    (hx : VectorLattice.TendstoDown x 0) :
    Filter.Tendsto x Filter.atTop (𝓝 0) := by
  let S : Set E := Set.range x
  let Λ : Type u := (↥S)ᵒᵈ
  have hne : Nonempty Λ :=
    ⟨OrderDual.toDual ⟨x (Classical.arbitrary Γ), Set.mem_range_self _⟩⟩
  have hdir : IsDirectedOrder Λ := ⟨fun β₁ β₂ ↦ by
    obtain ⟨α₁, hα₁⟩ := (OrderDual.ofDual β₁).2
    obtain ⟨α₂, hα₂⟩ := (OrderDual.ofDual β₂).2
    obtain ⟨α₃, h₁, h₂⟩ := exists_ge_ge α₁ α₂
    exact ⟨OrderDual.toDual ⟨x α₃, α₃, rfl⟩,
      (hx.antitone h₁).trans_eq hα₁, (hx.antitone h₂).trans_eq hα₂⟩⟩
  let z : Λ → E := fun β ↦ (OrderDual.ofDual β).1
  have hz : VectorLattice.TendstoDown z 0 := by
    refine ⟨fun _ _ h ↦ h, ?_⟩
    have hrange : Set.range z = S := by
      ext y
      exact ⟨fun ⟨β, hβ⟩ ↦ hβ ▸ (OrderDual.ofDual β).2,
        fun hy ↦ ⟨OrderDual.toDual ⟨y, hy⟩, rfl⟩⟩
    rw [hrange]
    exact hx.isGLB
  have hz_tend : Filter.Tendsto z Filter.atTop (𝓝 0) :=
    HasLebesgueTopology.tendsto_zero_of_tendstoDown z hz
  let φ : Γ → Λ := fun α ↦ OrderDual.toDual ⟨x α, α, rfl⟩
  have hφ : Filter.Tendsto φ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro β₀
    obtain ⟨α₀, hα₀⟩ := (OrderDual.ofDual β₀).2
    exact (Filter.eventually_ge_atTop α₀).mono fun α hα ↦ (hx.antitone hα).trans_eq hα₀
  exact hz_tend.comp hφ

/-- A preordered topological space `E` with `0` has a *$\sigma$-Lebesgue topology* (or
*sequentially order-continuous topology*) if every sequence `x_n ↓ 0` in `E` converges to `0`. -/
class HasSigmaLebesgueTopology (E : Type*) [Preorder E] [Zero E] [TopologicalSpace E] : Prop where
  /-- Every sequence decreasing to `0` converges to `0` in `𝓝 0`. -/
  tendsto_zero_of_tendstoDown_nat :
    ∀ x : ℕ → E, VectorLattice.TendstoDown x 0 → Filter.Tendsto x Filter.atTop (𝓝 0)

@[grind =]
theorem hasSigmaLebesgueTopology_iff {E : Type*} [Preorder E] [Zero E] [TopologicalSpace E] :
    HasSigmaLebesgueTopology E ↔
      ∀ x : ℕ → E, VectorLattice.TendstoDown x 0 → Filter.Tendsto x Filter.atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_zero_of_tendstoDown_nat, fun h ↦ ⟨h⟩⟩

/-- In a space with `HasSigmaLebesgueTopology`, any sequence `x_n ↓ 0` converges to `0`. -/
theorem HasSigmaLebesgueTopology.tendsto_of_tendstoDown {E : Type*} [Preorder E] [Zero E]
    [TopologicalSpace E] [HasSigmaLebesgueTopology E] {x : ℕ → E}
    (hx : VectorLattice.TendstoDown x 0) :
    Filter.Tendsto x Filter.atTop (𝓝 0) :=
  HasSigmaLebesgueTopology.tendsto_zero_of_tendstoDown_nat x hx

/-- Every Lebesgue topology is a $\sigma$-Lebesgue topology. -/
instance (priority := 100) HasLebesgueTopology.toHasSigmaLebesgueTopology {E : Type*}
    [Preorder E] [Zero E] [TopologicalSpace E] [HasLebesgueTopology E] :
    HasSigmaLebesgueTopology E where
  tendsto_zero_of_tendstoDown_nat _ hx := HasLebesgueTopology.tendsto_of_tendstoDown hx

end LebesgueDefs

/-! ### Section 2: Modulus Domination, Squeeze, and $u\tau$-Convergence -/

section ModulusDomination

/-- **Modulus domination**: in a locally solid group, if `|y a| ≤ |x a|` eventually along `l`
and `x` tends to `0`, then `y` tends to `0`. -/
theorem LocallySolidTopology.tendsto_zero_of_eventually_abs_le {α E : Type*} [AddCommGroup E]
    [Lattice E] [TopologicalSpace E] [LocallySolidTopology E] {l : Filter α} {x y : α → E}
    (hle : ∀ᶠ a in l, |y a| ≤ |x a|) (hx : Filter.Tendsto x l (𝓝 0)) :
    Filter.Tendsto y l (𝓝 0) := by
  rw [LocallySolidTopology.hasBasis_solid.tendsto_right_iff] at hx ⊢
  rintro V ⟨hV₀, hVs⟩
  exact (hx V ⟨hV₀, hVs⟩).mp (hle.mono fun _ ha hxa ↦ hVs hxa ha)

/-- Pointwise modulus domination: if `|y a| ≤ |x a|` for all `a` and `x` tends to `0`, then
`y` tends to `0`. -/
theorem LocallySolidTopology.tendsto_zero_of_abs_le {α E : Type*} [AddCommGroup E] [Lattice E]
    [TopologicalSpace E] [LocallySolidTopology E] {l : Filter α} {x y : α → E}
    (hle : ∀ a, |y a| ≤ |x a|) (hx : Filter.Tendsto x l (𝓝 0)) :
    Filter.Tendsto y l (𝓝 0) :=
  LocallySolidTopology.tendsto_zero_of_eventually_abs_le (Filter.Eventually.of_forall hle) hx

/-- **Squeeze theorem (eventual form)** in a locally solid topological lattice-ordered group: if
`x b ≤ y b ≤ z b` eventually along `l` and `x, z → a`, then `y → a`. -/
theorem LocallySolidTopology.tendsto_squeeze_eventually {α E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallySolidTopology E]
    {l : Filter α} {x y z : α → E} {a : E}
    (hx : Filter.Tendsto x l (𝓝 a)) (hz : Filter.Tendsto z l (𝓝 a))
    (hxy : ∀ᶠ b in l, x b ≤ y b) (hyz : ∀ᶠ b in l, y b ≤ z b) :
    Filter.Tendsto y l (𝓝 a) := by
  have hx0 : Filter.Tendsto (fun b ↦ |x b - a|) l (𝓝 0) :=
    LocallySolidTopology.tendsto_zero_of_abs_le (fun b ↦ (abs_abs (x b - a)).le)
      (by simpa using hx.sub (tendsto_const_nhds (x := a)))
  have hz0 : Filter.Tendsto (fun b ↦ |z b - a|) l (𝓝 0) :=
    LocallySolidTopology.tendsto_zero_of_abs_le (fun b ↦ (abs_abs (z b - a)).le)
      (by simpa using hz.sub (tendsto_const_nhds (x := a)))
  have hsum0 : Filter.Tendsto (fun b ↦ |x b - a| + |z b - a|) l (𝓝 0) := by
    simpa using hx0.add hz0
  have hy0 : Filter.Tendsto (fun b ↦ y b - a) l (𝓝 0) := by
    refine LocallySolidTopology.tendsto_zero_of_eventually_abs_le ?_ hsum0
    refine (hxy.and hyz).mono fun b ⟨h₁, h₂⟩ ↦ ?_
    refine (abs_le'.mpr ⟨?_, ?_⟩).trans_eq
      (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
    · exact (sub_le_sub_right h₂ a).trans <|
        (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact (by simpa [neg_sub] using sub_le_sub_left h₁ a : -(y b - a) ≤ -(x b - a)).trans <|
        (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
  simpa using hy0.add (tendsto_const_nhds (x := a))

/-- **Squeeze theorem** in a locally solid topological lattice-ordered group: if `x b ≤ y b ≤ z b`
for all `b` and `x, z → a`, then `y → a`. -/
theorem LocallySolidTopology.tendsto_squeeze {α E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallySolidTopology E]
    {l : Filter α} {x y z : α → E} {a : E}
    (hx : Filter.Tendsto x l (𝓝 a)) (hz : Filter.Tendsto z l (𝓝 a))
    (hxy : ∀ b, x b ≤ y b) (hyz : ∀ b, y b ≤ z b) :
    Filter.Tendsto y l (𝓝 a) :=
  LocallySolidTopology.tendsto_squeeze_eventually hx hz
    (Filter.Eventually.of_forall hxy) (Filter.Eventually.of_forall hyz)

end ModulusDomination

namespace VectorLattice

section UTauTendsto

/-- A net `x : Γ → E` *unbounded $\tau$-converges* ($u\tau$-converges) to `a : E` if
`|x α - a| ⊓ u` converges to `0` in `𝓝 0` for every `u ≥ 0` in `E`. -/
@[expose]
def UTauTendsto {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [TopologicalSpace E]
    (x : Γ → E) (a : E) : Prop :=
  ∀ u : E, 0 ≤ u → Filter.Tendsto (fun α ↦ |x α - a| ⊓ u) Filter.atTop (𝓝 0)

lemma uTauTendsto_def {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [TopologicalSpace E]
    (x : Γ → E) (a : E) :
    UTauTendsto x a =
      (∀ u : E, 0 ≤ u → Filter.Tendsto (fun α ↦ |x α - a| ⊓ u) Filter.atTop (𝓝 0)) := rfl

@[grind =]
lemma uTauTendsto_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [TopologicalSpace E]
    {x : Γ → E} {a : E} :
    UTauTendsto x a ↔
      ∀ u : E, 0 ≤ u → Filter.Tendsto (fun α ↦ |x α - a| ⊓ u) Filter.atTop (𝓝 0) := Iff.rfl

/-- Topological convergence implies unbounded $\tau$-convergence in any locally solid topological
lattice-ordered group. -/
theorem UTauTendsto.of_tendsto {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallySolidTopology E]
    {x : Γ → E} {a : E} (h : Filter.Tendsto x Filter.atTop (𝓝 a)) :
    UTauTendsto x a := fun u hu ↦ by
  have hsub : Filter.Tendsto (fun α ↦ x α - a) Filter.atTop (𝓝 0) := by
    simpa using h.sub (tendsto_const_nhds (x := a))
  exact LocallySolidTopology.tendsto_zero_of_abs_le
    (fun α ↦ (abs_of_nonneg (le_inf (abs_nonneg _) hu)).trans_le inf_le_left) hsub

/-- On eventually order-bounded nets in a locally solid topological lattice-ordered group,
$u\tau$-convergence implies $\tau$-convergence. -/
theorem UTauTendsto.tendsto_of_eventually_bdd {Γ E : Type*} [Preorder Γ] [AddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [LocallySolidTopology E] {x : Γ → E} {a : E} (h : UTauTendsto x a)
    (hbdd : ∃ u : E, ∀ᶠ α in Filter.atTop, |x α| ≤ u) :
    Filter.Tendsto x Filter.atTop (𝓝 a) := by
  obtain ⟨u, hu⟩ := hbdd
  let w : E := (u ⊔ 0) + |a|
  have hw0 : 0 ≤ w := add_nonneg le_sup_right (abs_nonneg a)
  have htrunc : (fun α ↦ |x α - a| ⊓ w) =ᶠ[Filter.atTop] fun α ↦ |x α - a| :=
    hu.mono fun α hα ↦ inf_eq_left.mpr <|
      calc |x α - a| = |(x α) + (-a)| := by rw [sub_eq_add_neg]
        _ ≤ |x α| + |-a| := abs_add_le _ _
        _ = |x α| + |a| := by rw [abs_neg]
        _ ≤ (u ⊔ 0) + |a| := add_le_add_left (hα.trans le_sup_left) |a|
  have habs0 : Filter.Tendsto (fun α ↦ |x α - a|) Filter.atTop (𝓝 0) :=
    (h w hw0).congr' htrunc
  have hsub0 : Filter.Tendsto (fun α ↦ x α - a) Filter.atTop (𝓝 0) :=
    LocallySolidTopology.tendsto_zero_of_abs_le (fun α ↦ (abs_abs (x α - a)).ge) habs0
  simpa using hsub0.add (tendsto_const_nhds (x := a))

/-- On nets with order-bounded range, $u\tau$-convergence implies $\tau$-convergence. -/
theorem UTauTendsto.tendsto_of_isOrderBoundedSet_range {Γ E : Type*} [Preorder Γ] [AddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [LocallySolidTopology E] {x : Γ → E} {a : E} (h : UTauTendsto x a)
    (hbdd : _root_.VectorLattice.IsOrderBoundedSet (Set.range x)) :
    Filter.Tendsto x Filter.atTop (𝓝 a) := by
  obtain ⟨u, _, hu⟩ := _root_.VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mp hbdd
  exact h.tendsto_of_eventually_bdd ⟨u, Filter.Eventually.of_forall fun α ↦ hu _ ⟨α, rfl⟩⟩

end UTauTendsto

end VectorLattice

/-! ### Section 3: Uniform Continuity and Continuity of Lattice Operations -/

section UniformContinuity

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [UniformSpace E] [IsUniformAddGroup E] [LocallySolidTopology E]

/-- The lattice modulus `x ↦ |x|` is uniformly continuous on a locally solid uniform additive
group. -/
theorem LocallySolidTopology.uniformContinuous_abs : UniformContinuous (abs : E → E) := by
  rw [UniformContinuous, uniformity_eq_comap_nhds_zero E, Filter.tendsto_comap_iff]
  exact LocallySolidTopology.tendsto_zero_of_abs_le
    (fun p ↦ abs_abs_sub_abs_le p.2 p.1) Filter.tendsto_comap

/-- Binary supremum `(x, y) ↦ x ⊔ y` is uniformly continuous on a locally solid uniform additive
group. -/
theorem LocallySolidTopology.uniformContinuous_sup : UniformContinuous fun p : E × E ↦ p.1 ⊔ p.2 :=
  by
  rw [UniformContinuous, uniformity_eq_comap_nhds_zero E, Filter.tendsto_comap_iff]
  have h₁ : Filter.Tendsto (fun q : (E × E) × (E × E) ↦ |q.2.1 - q.1.1|) (𝓤 (E × E)) (𝓝 0) := by
    have hd : Filter.Tendsto (fun q : (E × E) × (E × E) ↦ q.2.1 - q.1.1) (𝓤 (E × E)) (𝓝 0) := by
      have hu : UniformContinuous (Prod.fst : E × E → E) := uniformContinuous_fst
      rw [UniformContinuous, uniformity_eq_comap_nhds_zero E, Filter.tendsto_comap_iff] at hu
      exact hu
    exact LocallySolidTopology.tendsto_zero_of_abs_le (fun q ↦ (abs_abs _).le) hd
  have h₂ : Filter.Tendsto (fun q : (E × E) × (E × E) ↦ |q.2.2 - q.1.2|) (𝓤 (E × E)) (𝓝 0) := by
    have hd : Filter.Tendsto (fun q : (E × E) × (E × E) ↦ q.2.2 - q.1.2) (𝓤 (E × E)) (𝓝 0) := by
      have hu : UniformContinuous (Prod.snd : E × E → E) := uniformContinuous_snd
      rw [UniformContinuous, uniformity_eq_comap_nhds_zero E, Filter.tendsto_comap_iff] at hu
      exact hu
    exact LocallySolidTopology.tendsto_zero_of_abs_le (fun q ↦ (abs_abs _).le) hd
  have hsum : Filter.Tendsto
      (fun q : (E × E) × (E × E) ↦ |q.2.1 - q.1.1| + |q.2.2 - q.1.2|) (𝓤 (E × E)) (𝓝 0) := by
    simpa using h₁.add h₂
  refine LocallySolidTopology.tendsto_zero_of_abs_le (fun q ↦ ?_) hsum
  simp only [Function.comp_apply]
  refine (?_ : |(q.2.1 ⊔ q.2.2) - (q.1.1 ⊔ q.1.2)| ≤
      |q.2.1 - q.1.1| + |q.2.2 - q.1.2|).trans_eq
    (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
  calc |(q.2.1 ⊔ q.2.2) - (q.1.1 ⊔ q.1.2)|
      = |((q.2.1 ⊔ q.2.2) - (q.1.1 ⊔ q.2.2)) + ((q.1.1 ⊔ q.2.2) - (q.1.1 ⊔ q.1.2))| := by abel_nf
    _ ≤ |(q.2.1 ⊔ q.2.2) - (q.1.1 ⊔ q.2.2)| + |(q.1.1 ⊔ q.2.2) - (q.1.1 ⊔ q.1.2)| :=
        abs_add_le _ _
    _ ≤ |q.2.1 - q.1.1| + |q.2.2 - q.1.2| := by
        refine add_le_add (abs_sup_sub_sup_le_abs q.2.1 q.1.1 q.2.2) ?_
        simpa only [sup_comm] using abs_sup_sub_sup_le_abs q.2.2 q.1.2 q.1.1

/-- Binary infimum `(x, y) ↦ x ⊓ y` is uniformly continuous on a locally solid uniform additive
group. -/
theorem LocallySolidTopology.uniformContinuous_inf : UniformContinuous fun p : E × E ↦ p.1 ⊓ p.2 :=
  by
  have hEq : (fun p : E × E ↦ p.1 ⊓ p.2) = fun p : E × E ↦ -((-p.1) ⊔ (-p.2)) := by
    ext p; rw [← neg_inf, neg_neg]
  rw [hEq]
  exact (LocallySolidTopology.uniformContinuous_sup.comp
    (uniformContinuous_fst.neg.prodMk uniformContinuous_snd.neg)).neg

/-- Positive part `x ↦ x⁺` is uniformly continuous on a locally solid uniform additive group. -/
theorem LocallySolidTopology.uniformContinuous_posPart : UniformContinuous (posPart : E → E) := by
  have hEq : (posPart : E → E) = fun x : E ↦ x ⊔ 0 := funext posPart_def
  rw [hEq]
  exact LocallySolidTopology.uniformContinuous_sup.comp
    (uniformContinuous_id.prodMk uniformContinuous_const)

/-- Negative part `x ↦ x⁻` is uniformly continuous on a locally solid uniform additive group. -/
theorem LocallySolidTopology.uniformContinuous_negPart : UniformContinuous (negPart : E → E) := by
  have hEq : (negPart : E → E) = fun x : E ↦ (-x)⁺ := funext fun x ↦ (posPart_neg x).symm
  rw [hEq]
  exact LocallySolidTopology.uniformContinuous_posPart.comp uniformContinuous_id.neg

end UniformContinuity

section Continuity

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallySolidTopology E]

/-- The lattice modulus `x ↦ |x|` is continuous on a locally solid topological lattice-ordered
group. -/
@[fun_prop]
theorem LocallySolidTopology.continuous_abs : Continuous (abs : E → E) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact LocallySolidTopology.uniformContinuous_abs.continuous

/-- Binary supremum `(x, y) ↦ x ⊔ y` is jointly continuous on a locally solid topological
lattice-ordered group. -/
theorem LocallySolidTopology.continuous_sup : Continuous fun p : E × E ↦ p.1 ⊔ p.2 := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact LocallySolidTopology.uniformContinuous_sup.continuous

/-- Binary infimum `(x, y) ↦ x ⊓ y` is jointly continuous on a locally solid topological
lattice-ordered group. -/
theorem LocallySolidTopology.continuous_inf : Continuous fun p : E × E ↦ p.1 ⊓ p.2 := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact LocallySolidTopology.uniformContinuous_inf.continuous

/-- Positive part `x ↦ x⁺` is continuous on a locally solid topological lattice-ordered group. -/
@[fun_prop]
theorem LocallySolidTopology.continuous_posPart : Continuous (posPart : E → E) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact LocallySolidTopology.uniformContinuous_posPart.continuous

/-- Negative part `x ↦ x⁻` is continuous on a locally solid topological lattice-ordered group. -/
@[fun_prop]
theorem LocallySolidTopology.continuous_negPart : Continuous (negPart : E → E) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact LocallySolidTopology.uniformContinuous_negPart.continuous

/-- Every locally solid topological lattice-ordered group has jointly continuous supremum. -/
instance (priority := 100) LocallySolidTopology.instContinuousSup : ContinuousSup E :=
  ⟨LocallySolidTopology.continuous_sup⟩

/-- Every locally solid topological lattice-ordered group has jointly continuous infimum. -/
instance (priority := 100) LocallySolidTopology.instContinuousInf : ContinuousInf E :=
  ⟨LocallySolidTopology.continuous_inf⟩

/-- Every locally solid topological lattice-ordered group is a `TopologicalLattice`. -/
instance (priority := 100) LocallySolidTopology.instTopologicalLattice : TopologicalLattice E :=
  TopologicalLattice.mk

end Continuity

/-! ### Section 4: Hausdorff Consequences, Boundedness, and Lebesgue Characterization -/

section HausdorffArchimedean

/-- Every Hausdorff locally solid real vector lattice with continuous scalar multiplication is
Archimedean (`IsArchimedeanLatticeGroup`). -/
theorem LocallySolidTopology.isArchimedeanLatticeGroup {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [LocallySolidTopology E] [T2Space E] :
    IsArchimedeanLatticeGroup E := by
  rw [isArchimedeanLatticeGroup_iff]
  intro x y hx hy hb
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • y) Filter.atTop (𝓝 0) := by
    have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using hreal.smul_const y
  have hx_tend : Filter.Tendsto (fun _ : ℕ ↦ x) Filter.atTop (𝓝 0) := by
    refine LocallySolidTopology.tendsto_zero_of_abs_le (fun n ↦ ?_) hinv
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hnsmul : ((n + 1 : ℕ) : ℝ) • x ≤ y := by
      rw [Nat.cast_smul_eq_nsmul]
      exact hb (n + 1)
    have hle : x ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • y := (le_inv_smul_iff_of_pos hn_pos).mpr hnsmul
    rw [abs_of_nonneg hx, abs_of_nonneg (smul_nonneg (inv_nonneg.mpr hn_pos.le) hy)]
    exact hle
  exact tendsto_nhds_unique tendsto_const_nhds hx_tend

end HausdorffArchimedean

section HausdorffConsequences

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallySolidTopology E] [T2Space E]

/-- In a Hausdorff locally solid topological lattice-ordered group, the positive cone
`VectorLattice.positiveCone E = {x : E | 0 ≤ x}` is closed. -/
theorem LocallySolidTopology.isClosed_positiveCone : IsClosed (VectorLattice.positiveCone E) := by
  have hEq : VectorLattice.positiveCone E = (negPart : E → E) ⁻¹' {0} := by
    ext x; simp [negPart_eq_zero]
  rw [hEq]
  exact isClosed_singleton.preimage LocallySolidTopology.continuous_negPart

/-- Every Hausdorff locally solid topological lattice-ordered group has an order-closed topology. -/
instance (priority := 100) LocallySolidTopology.instOrderClosedTopology : OrderClosedTopology E :=
  ⟨isClosed_le_of_isClosed_nonneg LocallySolidTopology.isClosed_positiveCone⟩

/-- Every monotone net converging topologically to `a` in a Hausdorff locally solid group has
`a` as the least upper bound of its range. -/
theorem LocallySolidTopology.isLUB_of_monotone_tendsto {Γ : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] {x : Γ → E} {a : E} (hmono : Monotone x)
    (htend : Filter.Tendsto x Filter.atTop (𝓝 a)) :
    IsLUB (Set.range x) a :=
  isLUB_of_tendsto_atTop hmono htend

/-- Every antitone net converging topologically to `a` in a Hausdorff locally solid group has
`a` as the greatest lower bound of its range. -/
theorem LocallySolidTopology.isGLB_of_antitone_tendsto {Γ : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] {x : Γ → E} {a : E} (hanti : Antitone x)
    (htend : Filter.Tendsto x Filter.atTop (𝓝 a)) :
    IsGLB (Set.range x) a :=
  isGLB_of_tendsto_atTop hanti htend

/-- Every antitone net converging topologically to `a` in a Hausdorff locally solid group satisfies
`VectorLattice.TendstoDown x a`. -/
theorem LocallySolidTopology.tendstoDown_of_antitone_tendsto {Γ : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] {x : Γ → E} {a : E} (hanti : Antitone x)
    (htend : Filter.Tendsto x Filter.atTop (𝓝 a)) :
    VectorLattice.TendstoDown x a :=
  ⟨hanti, LocallySolidTopology.isGLB_of_antitone_tendsto hanti htend⟩

/-- Every antitone net converging topologically to `a` in a Hausdorff locally solid group
order-converges to `a`. -/
theorem LocallySolidTopology.orderTendsto_of_antitone_tendsto {Γ : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] {x : Γ → E} {a : E} (hanti : Antitone x)
    (htend : Filter.Tendsto x Filter.atTop (𝓝 a)) :
    VectorLattice.OrderTendsto x a :=
  VectorLattice.OrderTendsto.of_tendstoDown
    (LocallySolidTopology.tendstoDown_of_antitone_tendsto hanti htend)

/-- Every monotone net converging topologically to `a` in a Hausdorff locally solid group
order-converges to `a`. -/
theorem LocallySolidTopology.orderTendsto_of_monotone_tendsto {Γ : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] {x : Γ → E} {a : E} (hmono : Monotone x)
    (htend : Filter.Tendsto x Filter.atTop (𝓝 a)) :
    VectorLattice.OrderTendsto x a := by
  have hneg : VectorLattice.OrderTendsto (fun α ↦ -x α) (-a) :=
    LocallySolidTopology.orderTendsto_of_antitone_tendsto hmono.neg htend.neg
  simpa using hneg.neg

/-- In a Hausdorff locally solid group, the disjoint complement `S^d` of any set `S` is closed. -/
theorem LocallySolidTopology.isClosed_disjointComplement (S : Set E) :
    IsClosed (VectorLattice.disjointComplement S) := by
  have hEq : VectorLattice.disjointComplement S =
      ⋂ z ∈ S, (fun x : E ↦ |x| ⊓ |z|) ⁻¹' {0} := by
    ext x; simp
  rw [hEq]
  exact isClosed_biInter fun z _ ↦
    isClosed_singleton.preimage (LocallySolidTopology.continuous_abs.inf continuous_const)

/-- In an Archimedean Hausdorff locally solid real vector lattice, every band `B` is closed. -/
theorem LocallySolidTopology.isClosed_band [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup
  E]
    {B : Submodule ℝ E} (hB : VectorLattice.IsBand B) :
    IsClosed (B : Set E) := by
  rw [VectorLattice.isBand_iff_eq_doubleDisjointComplement.mp hB,
    VectorLattice.coe_disjointComplementSubmodule]
  exact LocallySolidTopology.isClosed_disjointComplement _

end HausdorffConsequences

section Boundedness

/-- Every order-bounded subset of a locally solid real vector lattice with continuous scalar
multiplication is von Neumann bounded (`Bornology.IsVonNBounded ℝ`). -/
theorem LocallySolidTopology.isVonNBounded_of_isOrderBoundedSet {E : Type*} [AddCommGroup E]
  [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [LocallySolidTopology E] {A : Set E}
    (hA : VectorLattice.IsOrderBoundedSet A) :
    Bornology.IsVonNBounded ℝ A := by
  obtain ⟨u, hu0, hu⟩ := VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mp hA
  intro U hU
  obtain ⟨V, hV₀, hVs, hVU⟩ := LocallySolidTopology.exists_solid_subset hU
  have hcont : Continuous fun c : ℝ ↦ c • u := continuous_id.smul continuous_const
  have hsmul : Filter.Tendsto (fun c : ℝ ↦ c • u) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto (0 : ℝ)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hsmul hV₀)
  refine Absorbs.of_norm ⟨(δ / 2)⁻¹, fun t ht ↦ ?_⟩
  have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
  have hr_pos : 0 < (δ / 2)⁻¹ := inv_pos.mpr hδ2_pos
  have ht_pos : 0 < ‖t‖ := hr_pos.trans_le ht
  have ht_ne : t ≠ 0 := norm_pos_iff.mp ht_pos
  have hinv_lt : ‖t⁻¹‖ < δ := by
    rw [norm_inv]
    have hle : ‖t‖⁻¹ ≤ δ / 2 := by
      simpa using (inv_le_inv₀ ht_pos hr_pos).mpr ht
    exact hle.trans_lt (half_lt_self hδ_pos)
  have hcu_mem : t⁻¹ • u ∈ V := hδ (mem_ball_zero_iff.mpr hinv_lt)
  intro x hx
  have hcx_le : |t⁻¹ • x| ≤ |t⁻¹ • u| := by
    rw [VectorLattice.abs_smul, VectorLattice.abs_smul, abs_of_nonneg hu0]
    exact smul_le_smul_of_nonneg_left (hu x hx) (abs_nonneg t⁻¹)
  exact ⟨t⁻¹ • x, hVU (hVs hcu_mem hcx_le), smul_inv_smul₀ ht_ne x⟩

/-- If a topological real vector lattice possesses an order-bounded neighborhood of `0`, then
every von Neumann bounded subset `A` is order bounded. -/
theorem LocallySolidTopology.isOrderBoundedSet_of_isVonNBounded {E : Type*} [AddCommGroup E]
  [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [TopologicalSpace E] {A : Set E}
    (hV : ∃ V ∈ 𝓝 (0 : E), VectorLattice.IsOrderBoundedSet V)
    (hA : Bornology.IsVonNBounded ℝ A) :
    VectorLattice.IsOrderBoundedSet A := by
  obtain ⟨V, hV₀, hVb⟩ := hV
  obtain ⟨r, hr_pos, hr⟩ := (hA hV₀).exists_pos
  have hsub : A ⊆ r • V := hr r (by rw [Real.norm_of_nonneg hr_pos.le])
  have hrV : VectorLattice.IsOrderBoundedSet (r • V) := by
    have hEq : r • V = (fun v : E ↦ r • v) '' (id '' V) := by
      ext y; simp [Set.mem_smul_set]
    rw [hEq]
    exact VectorLattice.IsOrderBoundedSet.smul r (by simpa using hVb)
  exact hrV.subset hsub

/-- In a locally solid real vector lattice possessing an order-bounded neighborhood of `0`,
von Neumann boundedness and order boundedness of subsets are equivalent. -/
theorem LocallySolidTopology.isVonNBounded_iff_isOrderBoundedSet {E : Type*} [AddCommGroup E]
  [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [LocallySolidTopology E] {A : Set E}
    (hV : ∃ V ∈ 𝓝 (0 : E), VectorLattice.IsOrderBoundedSet V) :
    Bornology.IsVonNBounded ℝ A ↔ VectorLattice.IsOrderBoundedSet A :=
  ⟨LocallySolidTopology.isOrderBoundedSet_of_isVonNBounded hV,
   LocallySolidTopology.isVonNBounded_of_isOrderBoundedSet⟩

end Boundedness

section LebesgueOrderTendsto

universe u w

/-- **Universe-polymorphic order-to-topological convergence at `0`**: in a locally solid group
`E : Type u` with `HasLebesgueTopology E`, any net `x : Γ → E` (`Γ : Type w`) satisfying
`x_α →^o 0` converges to `0` in `𝓝 0`. -/
theorem HasLebesgueTopology.tendsto_zero_of_orderTendsto {E : Type u} {Γ : Type w} [Preorder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [TopologicalSpace E]
    [LocallySolidTopology E] [HasLebesgueTopology E] {x : Γ → E}
    (hx : VectorLattice.OrderTendsto x 0) :
    Filter.Tendsto x Filter.atTop (𝓝 0) := by
  obtain ⟨Λ, _, _, _, z, hz, hbound⟩ := hx.exists_net
  have hz_tend : Filter.Tendsto z Filter.atTop (𝓝 0) :=
    HasLebesgueTopology.tendsto_zero_of_tendstoDown z hz
  rw [LocallySolidTopology.hasBasis_solid.tendsto_right_iff]
  rintro V ⟨hV₀, hVs⟩
  obtain ⟨β, hβV⟩ := (hz_tend.eventually hV₀).exists
  obtain ⟨α₀, hα₀⟩ := hbound β
  refine (Filter.eventually_ge_atTop α₀).mono fun α hα ↦ hVs hβV ?_
  rw [abs_of_nonneg (hz.nonneg β)]
  simpa using hα₀ α hα

/-- **Universe-polymorphic order-to-topological convergence**: in a locally solid group
`E : Type u` with `ContinuousAdd E` and `HasLebesgueTopology E`, any net `x : Γ → E` (`Γ : Type w`)
order-converging to `a` converges topologically to `a`. -/
theorem HasLebesgueTopology.tendsto_of_orderTendsto {E : Type u} {Γ : Type w} [Preorder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [LocallySolidTopology E] [HasLebesgueTopology E] {x : Γ → E} {a : E}
    (hx : VectorLattice.OrderTendsto x a) :
    Filter.Tendsto x Filter.atTop (𝓝 a) := by
  have hx0 : VectorLattice.OrderTendsto (fun α ↦ x α - a) 0 := by
    simpa [VectorLattice.orderTendsto_iff] using hx
  have ht0 : Filter.Tendsto (fun α ↦ x α - a) Filter.atTop (𝓝 0) :=
    HasLebesgueTopology.tendsto_zero_of_orderTendsto hx0
  simpa using ht0.add (tendsto_const_nhds (x := a))

/-- **Characterization of the Lebesgue property**: a locally solid group `E : Type u` has
`HasLebesgueTopology E` if and only if every nonempty directed net `x : Γ → E` (`Γ : Type u`)
satisfying `x_α →^o 0` converges topologically to `0`. -/
theorem hasLebesgueTopology_iff_orderTendsto {E : Type u} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [LocallySolidTopology E] :
    HasLebesgueTopology E ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E),
        VectorLattice.OrderTendsto x 0 → Filter.Tendsto x Filter.atTop (𝓝 0) :=
  ⟨fun _ _ _ _ _ _ hx ↦ HasLebesgueTopology.tendsto_zero_of_orderTendsto hx,
   fun h ↦ ⟨fun _ _ _ _ x hx ↦ h x (VectorLattice.OrderTendsto.of_tendstoDown hx)⟩⟩

end LebesgueOrderTendsto

/-! ### Section 5: Canonical Instances and Sequence-Space Counterexample -/

section InstancesAndExamples

/-- Every normed lattice-ordered group with a solid norm (`HasSolidNorm`) is locally solid. -/
instance instIsLocallySolidOfHasSolidNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [HasSolidNorm E] : LocallySolidTopology E :=
  LocallySolidTopology.of_exists_solid_subset fun _ hU ↦
    let ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, LatticeOrderedAddCommGroup.isSolid_ball r, hrU⟩

/-- `ℝ` with its standard topology has the Lebesgue property. -/
instance instHasLebesgueTopologyReal : HasLebesgueTopology ℝ where
  tendsto_zero_of_tendstoDown _ _ _ _ _ hx := tendsto_atTop_isGLB hx.antitone hx.isGLB

/-- Binary products of locally solid groups are locally solid. -/
instance Prod.instIsLocallySolid {E F : Type*} [AddCommGroup E] [Lattice E] [TopologicalSpace E]
    [LocallySolidTopology E] [AddCommGroup F] [Lattice F] [TopologicalSpace F] [LocallySolidTopology
      F] :
    LocallySolidTopology (E × F) := by
  refine LocallySolidTopology.of_exists_solid_subset fun U hU ↦ ?_
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hU
  obtain ⟨V₁, hV₁, hV₁s, hV₁U⟩ := LocallySolidTopology.exists_solid_subset hU₁
  obtain ⟨V₂, hV₂, hV₂s, hV₂U⟩ := LocallySolidTopology.exists_solid_subset hU₂
  refine ⟨V₁ ×ˢ V₂, prod_mem_nhds hV₁ hV₂, ?_, (Set.prod_mono hV₁U hV₂U).trans hU₁₂⟩
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  exact ⟨hV₁s hx₁ hy₁, hV₂s hx₂ hy₂⟩

/-- Arbitrary indexed products of locally solid groups equipped with the product order and product
topology are locally solid. -/
instance Pi.instIsLocallySolid {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Lattice (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, LocallySolidTopology (E i)] :
    LocallySolidTopology ((i : ι) → E i) := by
  refine LocallySolidTopology.of_exists_solid_subset fun U hU ↦ ?_
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, htU⟩ := hU
  choose V hV₀ hVs hVt using fun i ↦ LocallySolidTopology.exists_solid_subset (ht i)
  refine ⟨(↑I : Set ι).pi V, set_pi_mem_nhds I.finite_toSet (fun i _ ↦ hV₀ i), ?_,
    (Set.pi_mono fun i _ ↦ hVt i).trans htU⟩
  intro x hx y hy i hi
  exact hVs i (hx i hi) (hy i)

/-- Binary products preserve `HasLebesgueTopology`. -/
instance Prod.instHasLebesgueTopology {E F : Type*} [Preorder E] [Zero E] [TopologicalSpace E]
    [HasLebesgueTopology E] [Preorder F] [Zero F] [TopologicalSpace F] [HasLebesgueTopology F] :
    HasLebesgueTopology (E × F) where
  tendsto_zero_of_tendstoDown _ _ _ _ x hx := by
    obtain ⟨h₁, h₂⟩ := isGLB_prod.mp hx.isGLB
    have hx₁ : VectorLattice.TendstoDown (Prod.fst ∘ x) 0 :=
      ⟨monotone_fst.comp_antitone hx.antitone, by rwa [Set.range_comp]⟩
    have hx₂ : VectorLattice.TendstoDown (Prod.snd ∘ x) 0 :=
      ⟨monotone_snd.comp_antitone hx.antitone, by rwa [Set.range_comp]⟩
    exact (HasLebesgueTopology.tendsto_of_tendstoDown hx₁).prodMk_nhds
      (HasLebesgueTopology.tendsto_of_tendstoDown hx₂)

/-- Arbitrary indexed products in a common universe preserve `HasLebesgueTopology`. -/
instance Pi.instHasLebesgueTopology {ι : Type*} {E : ι → Type*} [∀ i, Preorder (E i)]
    [∀ i, Zero (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, HasLebesgueTopology (E i)] :
    HasLebesgueTopology ((i : ι) → E i) where
  tendsto_zero_of_tendstoDown _ _ _ _ x hx := by
    rw [tendsto_pi_nhds]
    intro i
    have hxi : VectorLattice.TendstoDown (Function.eval i ∘ x) 0 :=
      ⟨(Function.monotone_eval i).comp_antitone hx.antitone,
        by rw [Set.range_comp]; exact isGLB_pi.mp hx.isGLB i⟩
    exact HasLebesgueTopology.tendsto_of_tendstoDown hxi

/-- **Fréchet sequence-space counterexample**: the product locally solid vector lattice `ℕ → ℝ`
possesses no order-bounded neighborhood of `0`, demonstrating that the hypothesis
`∃ V ∈ 𝓝 0, IsOrderBoundedSet V` in `LocallySolidTopology.isOrderBoundedSet_of_isVonNBounded` is
non-redundant even among Hausdorff Fréchet locally solid vector lattices. -/
theorem not_exists_nhds_zero_isOrderBoundedSet_nat_real :
    ¬ ∃ V ∈ 𝓝 (0 : ℕ → ℝ), VectorLattice.IsOrderBoundedSet V := by
  rintro ⟨V, hV₀, hVb⟩
  obtain ⟨u, hu0, hu⟩ := VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mp hVb
  obtain ⟨I, hmem⟩ := exists_finset_piecewise_mem_of_mem_nhds hV₀ (fun n : ℕ ↦ u n + 1)
  let k : ℕ := I.sup id + 1
  have hk : k ∉ I := fun hkI ↦ by
    have hle : I.sup id + 1 ≤ I.sup id := Finset.le_sup (f := id) hkI
    omega
  have hval : I.piecewise (0 : ℕ → ℝ) (fun n : ℕ ↦ u n + 1) k = u k + 1 := by
    simp [Finset.piecewise_eq_of_notMem _ _ _ hk]
  have hbound : |I.piecewise (0 : ℕ → ℝ) (fun n : ℕ ↦ u n + 1) k| ≤ u k := hu _ hmem k
  have huk0 : 0 ≤ u k := hu0 k
  rw [hval, abs_of_nonneg (by linarith)] at hbound
  linarith

end InstancesAndExamples

end PaperLib
