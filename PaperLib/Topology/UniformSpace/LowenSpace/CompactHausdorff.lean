module

public import PaperLib.Topology.UniformSpace.LowenSpace.Category
public import PaperLib.Topology.UniformSpace.LowenSpace.Sierpinski

/-!
# Quasi-Coincidence, Fuzzy Separation, Compactness Hierarchy, and Lowen's Theorem

This module develops local neighbourhood and separation theory together with the covering
compactness hierarchy for stratified `[0, 1]`-valued Lowen fuzzy topological spaces
(`PaperLib.Topology.LowenSpace`):

- Fuzzy points (`PaperLib.Topology.fuzzyPoint`), Pu–Liu's quasi-coincidence relation
  (`PaperLib.Topology.IsQuasiCoincident`), `Q`-neighbourhoods
  (`PaperLib.Topology.LowenSpace.IsQNhds`), Wang's `FT₂` fuzzy Hausdorff axiom
  (`PaperLib.Topology.IsFT2Space`), open `α`-`Q`-covers and `α⁻`-`Q`-covers
  (`PaperLib.Topology.IsOpenAlphaQCover` and `PaperLib.Topology.IsOpenAlphaMinusQCover`), and the
  three fuzzy compactness classes `PaperLib.Topology.IsLowenCompactSpace`,
  `PaperLib.Topology.IsStronglyFuzzyCompactSpace`, and `PaperLib.Topology.IsNCompactSpace`.
- Pointwise threshold characterizations of quasi-coincidence and open `Q`-covers, the universal
  implications `IsNCompactSpace → IsStronglyFuzzyCompactSpace → IsLowenCompactSpace`, and the
  equivalence of all three fuzzy compactness notions (respectively `IsFT2Space`) on induced spaces
  `LowenSpace.inducedFromTop X` and `WithInducedLowen X` with classical `CompactSpace X`
  (respectively `T2Space X`).
- Lowen's compact Hausdorff generation theorem: every Lowen fuzzy compact `FT₂` space has fuzzy
  open crisp upper level indicators, equals `LowenSpace.inducedFromTop` of its classical
  topological modification `LowenSpace.toTopologicalSpace X`, and has compact Hausdorff underlying
  topology; consequently all fuzzy compactness notions coincide under `FT₂` separation.
- Explicit Lowen topologies on `Set.Ioo (0 : ℝ) 1` witnessing that neither implication in the
  fuzzy compactness hierarchy reverses without `FT₂` separation.

## Main definitions

- `PaperLib.Topology.fuzzyPoint`, `PaperLib.Topology.IsQuasiCoincident`,
  `PaperLib.Topology.LowenSpace.IsQNhds`, `PaperLib.Topology.IsFT2Space`: fuzzy points, Pu–Liu
  quasi-coincidence, `Q`-neighbourhoods, and Wang's `FT₂` separation axiom.
- `PaperLib.Topology.IsOpenAlphaQCover`, `PaperLib.Topology.IsOpenAlphaMinusQCover`,
  `PaperLib.Topology.IsLowenCompactSpace`, `PaperLib.Topology.IsStronglyFuzzyCompactSpace`,
  `PaperLib.Topology.IsNCompactSpace`: open `Q`-covers and the three-tier fuzzy compactness
  hierarchy.

## Main results

- `PaperLib.Topology.IsNCompactSpace.to_isStronglyFuzzyCompactSpace`,
  `PaperLib.Topology.IsStronglyFuzzyCompactSpace.to_isLowenCompactSpace`,
  `PaperLib.Topology.isNCompactSpace_withInducedLowen_iff_compactSpace`,
  `PaperLib.Topology.isFT2Space_withInducedLowen_iff_t2Space`: compactness hierarchy and
  faithfulness of classical compactness and Hausdorffness under `LowenSpace.inducedFromTop` and
  `WithInducedLowen`.
- `PaperLib.Topology.isFuzzyOpen_crispFuzzySet_gt`,
  `PaperLib.Topology.isFuzzyOpen_crispFuzzySet_of_isOpen_toTopologicalSpace`,
  `PaperLib.Topology.eq_inducedFromTop_toTopologicalSpace`,
  `PaperLib.Topology.compactSpace_toTopologicalSpace`,
  `PaperLib.Topology.t2Space_toTopologicalSpace`, `PaperLib.Topology.isFT2Space_compact_tfae`:
  Lowen's topological generation theorem and equivalence of fuzzy compactness under `FT₂`.
- `PaperLib.Topology.isNCompactSpace_lowenSierpinski`,
  `PaperLib.Topology.not_isFT2Space_lowenSierpinski`,
  `PaperLib.Topology.exists_isStronglyFuzzyCompactSpace_and_not_isNCompactSpace`,
  `PaperLib.Topology.exists_isLowenCompactSpace_and_not_isStronglyFuzzyCompactSpace`:
  `N`-compactness and non-`FT₂`ness of `LowenSierpinski`, and strictness witnesses on
  `Set.Ioo (0 : ℝ) 1`.

## References

- R. Lowen, *Fuzzy topological spaces and fuzzy compactness*, J. Math. Anal. Appl. 56 (1976),
  621--633, DOI `10.1016/0022-247x(76)90029-9`.
- R. Lowen, *A comparison of different compactness notions in fuzzy topological spaces*, J. Math.
  Anal. Appl. 64 (1978), 446--454, DOI `10.1016/0022-247x(78)90052-5`.
- P.-M. Pu and Y.-M. Liu, *Fuzzy topology. I. Neighborhood structure of a fuzzy point and
  Moore-Smith convergence*, J. Math. Anal. Appl. 76 (1980), 571--599,
  DOI `10.1016/0022-247x(80)90048-7`.
- G.-J. Wang, *A new fuzzy compactness defined by fuzzy nets*, J. Math. Anal. Appl. 94 (1983),
  1--23, DOI `10.1016/0022-247x(83)90002-1`.
-/

public section

namespace PaperLib.Topology

open scoped _root_.Topology

universe u

/-! ### Arithmetic and order helpers on `unitInterval` -/

private lemma exists_between_unitInterval {a b : unitInterval} (h : a < b) :
    ∃ c : unitInterval, a < c ∧ c < b := by
  have hab : (a : ℝ) < (b : ℝ) := h
  exact ⟨⟨((a : ℝ) + (b : ℝ)) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩,
    Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩

private lemma zero_le_unitInterval (a : unitInterval) : 0 ≤ a := a.2.1

private lemma le_one_unitInterval (a : unitInterval) : a ≤ 1 := a.2.2

private lemma symm_lt_iff_lt_symm {a b : unitInterval} :
    unitInterval.symm a < b ↔ unitInterval.symm b < a := by
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma pos_iff_symm_lt_one {a : unitInterval} : 0 < a ↔ unitInterval.symm a < 1 := by
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, unitInterval.coe_symm_eq, Set.Icc.coe_zero,
    Set.Icc.coe_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma lt_one_iff_symm_pos {a : unitInterval} : a < 1 ↔ 0 < unitInterval.symm a := by
  rw [pos_iff_symm_lt_one, unitInterval.symm_symm]

private lemma lt_biSup_unitInterval_iff {ι : Type*} {s : Set ι} {f : ι → unitInterval}
    {a : unitInterval} : a < ⨆ i ∈ s, f i ↔ ∃ i ∈ s, a < f i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hlt⟩ ↦ hlt.trans_le (le_iSup₂ (f := fun i _ ↦ f i) i hi)⟩
  by_contra! hle
  exact (h.trans_le (iSup₂_le hle)).false

private lemma lt_finset_biSup_unitInterval_iff {ι : Type*} {s : Finset ι} {f : ι → unitInterval}
    {a : unitInterval} : a < ⨆ i ∈ s, f i ↔ ∃ i ∈ s, a < f i :=
  lt_biSup_unitInterval_iff (s := (s : Set ι))

private noncomputable def half_unitInterval : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma half_unitInterval_pos : 0 < half_unitInterval := Subtype.mk_lt_mk.mpr (by norm_num)

private lemma half_unitInterval_lt_one : half_unitInterval < 1 :=
  Subtype.mk_lt_mk.mpr (by norm_num)

/-! ### Fuzzy points, quasi-coincidence, `Q`-neighbourhoods, `FT₂`, and fuzzy compactness -/

section FuzzyPointsAndQuasiCoincidence

variable {X : Type u}

/-- Fuzzy point `x_α` on `X` with support `x` and height `α`, taking value `α` at `x` and `0`
elsewhere. -/
@[expose]
noncomputable def fuzzyPoint (x : X) (α : unitInterval) : X → unitInterval :=
  fun z ↦ by classical exact if z = x then α else 0

lemma fuzzyPoint_def (x : X) (α : unitInterval) :
    fuzzyPoint x α = fun z ↦ by classical exact if z = x then α else 0 := rfl

lemma fuzzyPoint_apply [DecidableEq X] (x : X) (α : unitInterval) (z : X) :
    fuzzyPoint x α z = if z = x then α else 0 := by
  rw [fuzzyPoint_def]; convert rfl

@[simp, grind =] lemma fuzzyPoint_self (x : X) (α : unitInterval) : fuzzyPoint x α x = α := by
  classical simp [fuzzyPoint_def]

@[simp, grind =] lemma fuzzyPoint_of_ne {x z : X} {α : unitInterval} (h : z ≠ x) :
    fuzzyPoint x α z = 0 := by
  classical simp [fuzzyPoint_def, h]

@[simp] lemma fuzzyPoint_zero (x : X) : fuzzyPoint x 0 = 0 := by
  classical funext z; simp [fuzzyPoint_def]

/-- Two fuzzy points of positive height agree if and only if they have the same support and the
same height. -/
theorem fuzzyPoint_eq_fuzzyPoint_iff {x y : X} {α β : unitInterval} (hα : 0 < α) :
    fuzzyPoint x α = fuzzyPoint y β ↔ x = y ∧ α = β := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hx : x = y := by
    by_contra hxy
    have hval := congrFun h x
    rw [fuzzyPoint_self, fuzzyPoint_of_ne hxy] at hval
    exact hα.ne' hval
  subst hx
  exact ⟨rfl, by simpa using congrFun h x⟩

/-- Pu–Liu's quasi-coincidence relation `A q B` between fuzzy subsets `A, B : X → unitInterval`:
there exists `z : X` such that `(A z : ℝ) + (B z : ℝ) > 1`. -/
@[expose]
def IsQuasiCoincident (A B : X → unitInterval) : Prop :=
  ∃ z : X, (1 : ℝ) < (A z : ℝ) + (B z : ℝ)

lemma isQuasiCoincident_def (A B : X → unitInterval) :
    IsQuasiCoincident A B = ∃ z : X, (1 : ℝ) < (A z : ℝ) + (B z : ℝ) := rfl

@[grind =] lemma isQuasiCoincident_iff (A B : X → unitInterval) :
    IsQuasiCoincident A B ↔ ∃ z : X, (1 : ℝ) < (A z : ℝ) + (B z : ℝ) := Iff.rfl

/-- Symmetry of Pu–Liu quasi-coincidence. -/
lemma IsQuasiCoincident.symm {A B : X → unitInterval} (h : IsQuasiCoincident A B) :
    IsQuasiCoincident B A :=
  let ⟨z, hz⟩ := h; ⟨z, by linarith⟩

/-- Commutativity of `IsQuasiCoincident`. -/
theorem isQuasiCoincident_comm {A B : X → unitInterval} :
    IsQuasiCoincident A B ↔ IsQuasiCoincident B A :=
  ⟨IsQuasiCoincident.symm, IsQuasiCoincident.symm⟩

/-- Pointwise Zadeh-complement characterization of quasi-coincidence: `A` and `B` are
quasi-coincident if and only if `1 - A z < B z` for some `z : X`. -/
theorem isQuasiCoincident_iff_exists_symm_lt {A B : X → unitInterval} :
    IsQuasiCoincident A B ↔ ∃ z : X, unitInterval.symm (A z) < B z := by
  simp only [isQuasiCoincident_iff, ← Subtype.coe_lt_coe, unitInterval.coe_symm_eq]
  exact exists_congr fun z ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Monotonicity of `IsQuasiCoincident` in both arguments. -/
lemma IsQuasiCoincident.mono {A A' B B' : X → unitInterval}
    (h : IsQuasiCoincident A B) (hA : A ≤ A') (hB : B ≤ B') : IsQuasiCoincident A' B' := by
  obtain ⟨z, hz⟩ := h
  have hAz : (A z : ℝ) ≤ (A' z : ℝ) := hA z
  have hBz : (B z : ℝ) ≤ (B' z : ℝ) := hB z
  exact ⟨z, by linarith⟩

/-- Pointwise threshold characterization of quasi-coincidence for a fuzzy point: `fuzzyPoint x α`
is quasi-coincident with `U` if and only if `1 - α < U x`. -/
@[simp, grind =]
theorem isQuasiCoincident_fuzzyPoint_iff {x : X} {α : unitInterval} {U : X → unitInterval} :
    IsQuasiCoincident (fuzzyPoint x α) U ↔ unitInterval.symm α < U x := by
  rw [isQuasiCoincident_iff_exists_symm_lt]
  refine ⟨?_, fun h ↦ ⟨x, by simpa using h⟩⟩
  rintro ⟨z, hz⟩
  by_cases hzx : z = x
  · subst hzx; simpa using hz
  · rw [fuzzyPoint_of_ne hzx, unitInterval.symm_zero] at hz
    exact False.elim ((hz.trans_le (unitInterval.le_one (U z))).false)

@[simp, grind =]
theorem isQuasiCoincident_fuzzyPoint_right_iff {x : X} {α : unitInterval} {U : X → unitInterval} :
    IsQuasiCoincident U (fuzzyPoint x α) ↔ unitInterval.symm α < U x := by
  rw [isQuasiCoincident_comm, isQuasiCoincident_fuzzyPoint_iff]

/-- If `fuzzyPoint x α` is quasi-coincident with a fuzzy subset `U`, then `0 < α`. -/
lemma IsQuasiCoincident.pos_of_fuzzyPoint {x : X} {α : unitInterval} {U : X → unitInterval}
    (h : IsQuasiCoincident (fuzzyPoint x α) U) : 0 < α :=
  pos_iff_symm_lt_one.mpr ((isQuasiCoincident_fuzzyPoint_iff.mp h).trans_le (le_one_unitInterval _))

end FuzzyPointsAndQuasiCoincidence

section QNhds

variable {X : Type u} [LowenSpace X]

/-- Pu–Liu `Q`-neighbourhood relation on a Lowen fuzzy topological space: `N` is a
`Q`-neighbourhood of the fuzzy point `x_α` if there exists a fuzzy open set `u` quasi-coincident
with `x_α` and dominated by `N`. -/
@[expose]
def LowenSpace.IsQNhds (x : X) (α : unitInterval) (N : X → unitInterval) : Prop :=
  ∃ u : FuzzyOpens X, IsQuasiCoincident (fuzzyPoint x α) ⇑u ∧ ⇑u ≤ N

lemma LowenSpace.isQNhds_def (x : X) (α : unitInterval) (N : X → unitInterval) :
    LowenSpace.IsQNhds x α N =
      ∃ u : FuzzyOpens X, IsQuasiCoincident (fuzzyPoint x α) ⇑u ∧ ⇑u ≤ N := rfl

@[grind =] lemma LowenSpace.isQNhds_iff {x : X} {α : unitInterval} {N : X → unitInterval} :
    LowenSpace.IsQNhds x α N ↔
      ∃ u : FuzzyOpens X, IsQuasiCoincident (fuzzyPoint x α) ⇑u ∧ ⇑u ≤ N := Iff.rfl

/-- Every `Q`-neighbourhood of `x_α` forces `0 < α`. -/
lemma LowenSpace.IsQNhds.pos {x : X} {α : unitInterval} {N : X → unitInterval}
    (h : LowenSpace.IsQNhds x α N) : 0 < α :=
  let ⟨_, hu, _⟩ := h; hu.pos_of_fuzzyPoint

/-- Upward closure of `Q`-neighbourhoods. -/
lemma LowenSpace.IsQNhds.mono {x : X} {α : unitInterval} {N M : X → unitInterval}
    (h : LowenSpace.IsQNhds x α N) (hNM : N ≤ M) : LowenSpace.IsQNhds x α M :=
  let ⟨u, hu, huN⟩ := h; ⟨u, hu, huN.trans hNM⟩

/-- A fuzzy open set `u` is a `Q`-neighbourhood of `x_α` if and only if `x_α` is quasi-coincident
with `u`. -/
@[simp, grind =]
lemma LowenSpace.isQNhds_fuzzyOpens_iff {x : X} {α : unitInterval} {u : FuzzyOpens X} :
    LowenSpace.IsQNhds x α ⇑u ↔ IsQuasiCoincident (fuzzyPoint x α) ⇑u :=
  ⟨fun ⟨_, hv, hvu⟩ ↦ hv.mono le_rfl hvu, fun hu ↦ ⟨u, hu, le_rfl⟩⟩

end QNhds

/-- Wang's `FT₂` (fuzzy Hausdorff) separation axiom on a stratified Lowen fuzzy topological space:
fuzzy points with distinct supports admit infimum-disjoint open `Q`-neighbourhoods. -/
@[mk_iff]
class IsFT2Space (X : Type u) [LowenSpace X] : Prop where
  /-- Any two fuzzy points with distinct supports have disjoint open `Q`-neighbourhoods. -/
  forall_exists_disjoint_qnhds :
    ∀ ⦃x y : X⦄, x ≠ y → ∀ ⦃α β : unitInterval⦄, 0 < α → 0 < β →
      ∃ u v : FuzzyOpens X,
        IsQuasiCoincident (fuzzyPoint x α) ⇑u ∧
          IsQuasiCoincident (fuzzyPoint y β) ⇑v ∧ u ⊓ v = ⊥

/-- Pointwise inequality characterization of Wang's `FT₂` separation axiom. -/
theorem isFT2Space_iff_lt {X : Type u} [LowenSpace X] :
    IsFT2Space X ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∀ ⦃α β : unitInterval⦄, 0 < α → 0 < β →
        ∃ u v : FuzzyOpens X,
          unitInterval.symm α < u x ∧ unitInterval.symm β < v y ∧ u ⊓ v = ⊥ := by
  simp only [isFT2Space_iff, isQuasiCoincident_fuzzyPoint_iff]

/-- Strict-threshold characterization of `IsFT2Space` in terms of levels `a < 1` and `b < 1`. -/
theorem isFT2Space_iff_exists_lt_one {X : Type u} [LowenSpace X] :
    IsFT2Space X ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∀ ⦃a b : unitInterval⦄, a < 1 → b < 1 →
        ∃ u v : FuzzyOpens X, a < u x ∧ b < v y ∧ u ⊓ v = ⊥ := by
  rw [isFT2Space_iff_lt]
  refine ⟨fun h x y hxy a b ha hb ↦ ?_, fun h x y hxy α β hα hβ ↦
    h hxy (pos_iff_symm_lt_one.mp hα) (pos_iff_symm_lt_one.mp hβ)⟩
  obtain ⟨u, v, hu, hv, huv⟩ := h hxy (lt_one_iff_symm_pos.mp ha) (lt_one_iff_symm_pos.mp hb)
  rw [unitInterval.symm_symm] at hu hv
  exact ⟨u, v, hu, hv, huv⟩

section OpenQCovers

variable {X : Type u} [LowenSpace X]

/-- A family `𝒰 ⊆ FuzzyOpens X` is an open `α`-`Q`-cover of `X` if every fuzzy point `x_α` is
quasi-coincident with at least one member of `𝒰`. -/
@[expose]
def IsOpenAlphaQCover (α : unitInterval) (𝒰 : Set (FuzzyOpens X)) : Prop :=
  ∀ x : X, ∃ u ∈ 𝒰, IsQuasiCoincident (fuzzyPoint x α) ⇑u

lemma isOpenAlphaQCover_def (α : unitInterval) (𝒰 : Set (FuzzyOpens X)) :
    IsOpenAlphaQCover α 𝒰 = ∀ x : X, ∃ u ∈ 𝒰, IsQuasiCoincident (fuzzyPoint x α) ⇑u := rfl

@[grind =] lemma isOpenAlphaQCover_iff {α : unitInterval} {𝒰 : Set (FuzzyOpens X)} :
    IsOpenAlphaQCover α 𝒰 ↔ ∀ x : X, ∃ u ∈ 𝒰, IsQuasiCoincident (fuzzyPoint x α) ⇑u := Iff.rfl

/-- Supremum characterization of open `α`-`Q`-covers: `𝒰` is an open `α`-`Q`-cover of `X` if and
only if `1 - α < ⨆ u ∈ 𝒰, u x` for every `x : X`. -/
theorem isOpenAlphaQCover_iff_iSup {α : unitInterval} {𝒰 : Set (FuzzyOpens X)} :
    IsOpenAlphaQCover α 𝒰 ↔ ∀ x : X, unitInterval.symm α < ⨆ u ∈ 𝒰, u x := by
  simp only [isOpenAlphaQCover_iff, isQuasiCoincident_fuzzyPoint_iff, lt_biSup_unitInterval_iff]

/-- A family `𝒰 ⊆ FuzzyOpens X` is an open `α⁻`-`Q`-cover of `X` if it is an open `β`-`Q`-cover
for some `β ∈ (0, α)`. -/
@[expose]
def IsOpenAlphaMinusQCover (α : unitInterval) (𝒰 : Set (FuzzyOpens X)) : Prop :=
  ∃ β : unitInterval, 0 < β ∧ β < α ∧ IsOpenAlphaQCover β 𝒰

lemma isOpenAlphaMinusQCover_def (α : unitInterval) (𝒰 : Set (FuzzyOpens X)) :
    IsOpenAlphaMinusQCover α 𝒰 = ∃ β : unitInterval, 0 < β ∧ β < α ∧ IsOpenAlphaQCover β 𝒰 := rfl

@[grind =] lemma isOpenAlphaMinusQCover_iff {α : unitInterval} {𝒰 : Set (FuzzyOpens X)} :
    IsOpenAlphaMinusQCover α 𝒰 ↔ ∃ β : unitInterval, 0 < β ∧ β < α ∧ IsOpenAlphaQCover β 𝒰 :=
  Iff.rfl

/-- Supremum characterization of open `α⁻`-`Q`-covers: `𝒰` is an open `α⁻`-`Q`-cover of `X` if and
only if there exists `β ∈ (0, α)` with `1 - β < ⨆ u ∈ 𝒰, u x` for every `x : X`. -/
theorem isOpenAlphaMinusQCover_iff_iSup {α : unitInterval} {𝒰 : Set (FuzzyOpens X)} :
    IsOpenAlphaMinusQCover α 𝒰 ↔
      ∃ β : unitInterval, 0 < β ∧ β < α ∧ ∀ x : X, unitInterval.symm β < ⨆ u ∈ 𝒰, u x := by
  simp only [isOpenAlphaMinusQCover_iff, isOpenAlphaQCover_iff_iSup]

end OpenQCovers

/-- Lowen fuzzy compactness on a stratified Lowen fuzzy topological space: every fuzzy open family
whose pointwise supremum is at least `a ∈ (0, 1]` admits, for each `b ∈ (0, a)`, a finite
subfamily whose pointwise supremum is at least `b`. -/
@[mk_iff]
class IsLowenCompactSpace (X : Type u) [LowenSpace X] : Prop where
  /-- Extraction of a finite `b`-subcover from a fuzzy open `a`-cover for `0 < b < a`. -/
  exists_finset_le :
    ∀ ⦃a b : unitInterval⦄, 0 < a → 0 < b → b < a →
      ∀ ⦃𝒰 : Set (FuzzyOpens X)⦄, (∀ x : X, a ≤ ⨆ u ∈ 𝒰, u x) →
        ∃ 𝒰₀ : Finset (FuzzyOpens X),
          (𝒰₀ : Set (FuzzyOpens X)) ⊆ 𝒰 ∧ ∀ x : X, b ≤ ⨆ u ∈ 𝒰₀, u x

/-- Strong fuzzy compactness on a stratified Lowen fuzzy topological space: for every `a < 1`,
every fuzzy open family whose pointwise supremum strictly exceeds `a` admits a finite subfamily
whose pointwise supremum strictly exceeds `a`. -/
@[mk_iff]
class IsStronglyFuzzyCompactSpace (X : Type u) [LowenSpace X] : Prop where
  /-- Extraction of a finite strict `a`-subcover from a fuzzy open strict `a`-cover for `a < 1`. -/
  exists_finset_lt :
    ∀ ⦃a : unitInterval⦄, a < 1 →
      ∀ ⦃𝒰 : Set (FuzzyOpens X)⦄, (∀ x : X, a < ⨆ u ∈ 𝒰, u x) →
        ∃ 𝒰₀ : Finset (FuzzyOpens X),
          (𝒰₀ : Set (FuzzyOpens X)) ⊆ 𝒰 ∧ ∀ x : X, a < ⨆ u ∈ 𝒰₀, u x

/-- Wang's `N`-compactness (nice fuzzy compactness) on a stratified Lowen fuzzy topological space:
for every `α ∈ (0, 1]`, every open `α`-`Q`-cover admits a finite subfamily that is an open
`α⁻`-`Q`-cover. -/
@[mk_iff]
class IsNCompactSpace (X : Type u) [LowenSpace X] : Prop where
  /-- Extraction of a finite open `α⁻`-`Q`-subcover from an open `α`-`Q`-cover for `0 < α`. -/
  exists_finset_alphaMinus :
    ∀ ⦃α : unitInterval⦄, 0 < α →
      ∀ ⦃𝒰 : Set (FuzzyOpens X)⦄, IsOpenAlphaQCover α 𝒰 →
        ∃ 𝒰₀ : Finset (FuzzyOpens X),
          (𝒰₀ : Set (FuzzyOpens X)) ⊆ 𝒰 ∧ IsOpenAlphaMinusQCover α (𝒰₀ : Set (FuzzyOpens X))

section UnbundledSetCompactness

variable {X : Type u} [LowenSpace X]

private lemma biSup_fuzzyOpens_setOf_eq {S : Set (X → unitInterval)}
    (hS : ∀ u ∈ S, LowenSpace.IsFuzzyOpen u) (x : X) :
    (⨆ u ∈ {v : FuzzyOpens X | ⇑v ∈ S}, u x) = ⨆ u ∈ S, u x :=
  le_antisymm (iSup₂_le fun u hu ↦ le_iSup₂ (f := fun v _ ↦ v x) ⇑u hu)
    (iSup₂_le fun u hu ↦ le_iSup₂ (f := fun (v : FuzzyOpens X) _ ↦ v x) ⟨u, hS u hu⟩ hu)

private lemma biSup_coe_image_eq (𝒰 : Set (FuzzyOpens X)) (x : X) :
    (⨆ u ∈ (DFunLike.coe '' 𝒰 : Set (X → unitInterval)), u x) = ⨆ u ∈ 𝒰, u x := by
  simp only [Set.mem_image, iSup_exists]
  exact le_antisymm
    (iSup_le fun _ ↦ iSup_le fun u ↦ iSup_le fun ⟨hu, h⟩ ↦ h ▸ le_iSup₂ (f := fun v _ ↦ v x) u hu)
    (iSup₂_le fun u hu ↦ le_iSup_of_le ⇑u (le_iSup_of_le u (le_iSup_of_le ⟨hu, rfl⟩ le_rfl)))

private lemma exists_finset_coe_eq_image {𝒰 : Set (FuzzyOpens X)} {S₀ : Finset (X → unitInterval)}
    (hS₀ : (S₀ : Set (X → unitInterval)) ⊆ DFunLike.coe '' 𝒰) :
    ∃ 𝒰₀ : Finset (FuzzyOpens X), (𝒰₀ : Set (FuzzyOpens X)) ⊆ 𝒰 ∧
      (S₀ : Set (X → unitInterval)) = DFunLike.coe '' (𝒰₀ : Set (FuzzyOpens X)) := by
  classical
  choose lift hlift_mem hlift_eq using fun u : S₀ ↦ hS₀ u.2
  refine ⟨S₀.attach.image lift, fun v hv ↦ ?_, Set.ext fun u ↦ ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact hlift_mem u
  · simp only [Finset.mem_coe, Set.mem_image, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    exact ⟨fun hu ↦ ⟨lift ⟨u, hu⟩, ⟨u, hu, rfl⟩, hlift_eq ⟨u, hu⟩⟩,
      by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [hlift_eq ⟨w, hw⟩] using hw⟩

/-- Characterization of `IsLowenCompactSpace` in terms of unbundled families
`S : Set (X → unitInterval)` of fuzzy open functions. -/
theorem isLowenCompactSpace_iff_set :
    IsLowenCompactSpace X ↔
      ∀ ⦃a b : unitInterval⦄, 0 < a → 0 < b → b < a →
        ∀ ⦃S : Set (X → unitInterval)⦄, (∀ u ∈ S, LowenSpace.IsFuzzyOpen u) →
          (∀ x : X, a ≤ ⨆ u ∈ S, u x) →
          ∃ S₀ : Finset (X → unitInterval),
            (S₀ : Set (X → unitInterval)) ⊆ S ∧ ∀ x : X, b ≤ ⨆ u ∈ S₀, u x := by
  classical
  rw [isLowenCompactSpace_iff]
  constructor
  · intro h a b ha hb hba S hS hcov
    obtain ⟨𝒰₀, h𝒰₀, hb_cov⟩ := h ha hb hba (𝒰 := {v | ⇑v ∈ S}) fun x ↦ by
      rw [biSup_fuzzyOpens_setOf_eq hS]; exact hcov x
    refine ⟨𝒰₀.image DFunLike.coe, ?_, fun x ↦ ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨v, hv, rfl⟩; exact h𝒰₀ hv
    · change b ≤ ⨆ u ∈ (↑(𝒰₀.image DFunLike.coe) : Set (X → unitInterval)), u x
      rw [Finset.coe_image, biSup_coe_image_eq]; exact hb_cov x
  · intro h a b ha hb hba 𝒰 hcov
    have hS : ∀ u ∈ (DFunLike.coe '' 𝒰), LowenSpace.IsFuzzyOpen u := by
      rintro _ ⟨v, _, rfl⟩; exact v.isFuzzyOpen
    obtain ⟨S₀, hS₀, hb_cov⟩ := h ha hb hba hS fun x ↦ by rw [biSup_coe_image_eq]; exact hcov x
    obtain ⟨𝒰₀, h𝒰₀, hEq⟩ := exists_finset_coe_eq_image hS₀
    refine ⟨𝒰₀, h𝒰₀, fun x ↦ ?_⟩
    have hb_x : b ≤ ⨆ u ∈ (S₀ : Set (X → unitInterval)), u x := hb_cov x
    rwa [hEq, biSup_coe_image_eq] at hb_x

/-- Characterization of `IsStronglyFuzzyCompactSpace` in terms of unbundled families
`S : Set (X → unitInterval)` of fuzzy open functions. -/
theorem isStronglyFuzzyCompactSpace_iff_set :
    IsStronglyFuzzyCompactSpace X ↔
      ∀ ⦃a : unitInterval⦄, a < 1 →
        ∀ ⦃S : Set (X → unitInterval)⦄, (∀ u ∈ S, LowenSpace.IsFuzzyOpen u) →
          (∀ x : X, a < ⨆ u ∈ S, u x) →
          ∃ S₀ : Finset (X → unitInterval),
            (S₀ : Set (X → unitInterval)) ⊆ S ∧ ∀ x : X, a < ⨆ u ∈ S₀, u x := by
  classical
  rw [isStronglyFuzzyCompactSpace_iff]
  constructor
  · intro h a ha S hS hcov
    obtain ⟨𝒰₀, h𝒰₀, ha_cov⟩ := h ha (𝒰 := {v | ⇑v ∈ S}) fun x ↦ by
      rw [biSup_fuzzyOpens_setOf_eq hS]; exact hcov x
    refine ⟨𝒰₀.image DFunLike.coe, ?_, fun x ↦ ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨v, hv, rfl⟩; exact h𝒰₀ hv
    · change a < ⨆ u ∈ (↑(𝒰₀.image DFunLike.coe) : Set (X → unitInterval)), u x
      rw [Finset.coe_image, biSup_coe_image_eq]; exact ha_cov x
  · intro h a ha 𝒰 hcov
    have hS : ∀ u ∈ (DFunLike.coe '' 𝒰), LowenSpace.IsFuzzyOpen u := by
      rintro _ ⟨v, _, rfl⟩; exact v.isFuzzyOpen
    obtain ⟨S₀, hS₀, ha_cov⟩ := h ha hS fun x ↦ by rw [biSup_coe_image_eq]; exact hcov x
    obtain ⟨𝒰₀, h𝒰₀, hEq⟩ := exists_finset_coe_eq_image hS₀
    refine ⟨𝒰₀, h𝒰₀, fun x ↦ ?_⟩
    have ha_x : a < ⨆ u ∈ (S₀ : Set (X → unitInterval)), u x := ha_cov x
    rwa [hEq, biSup_coe_image_eq] at ha_x

/-- Characterization of `IsNCompactSpace` in terms of unbundled families
`S : Set (X → unitInterval)` of fuzzy open functions. -/
theorem isNCompactSpace_iff_set :
    IsNCompactSpace X ↔
      ∀ ⦃α : unitInterval⦄, 0 < α →
        ∀ ⦃S : Set (X → unitInterval)⦄, (∀ u ∈ S, LowenSpace.IsFuzzyOpen u) →
          (∀ x : X, ∃ u ∈ S, IsQuasiCoincident (fuzzyPoint x α) u) →
          ∃ (S₀ : Finset (X → unitInterval)) (β : unitInterval),
            (S₀ : Set (X → unitInterval)) ⊆ S ∧ 0 < β ∧ β < α ∧
              ∀ x : X, ∃ u ∈ S₀, IsQuasiCoincident (fuzzyPoint x β) u := by
  classical
  rw [isNCompactSpace_iff]
  constructor
  · intro h α hα S hS hcov
    have hcov' : IsOpenAlphaQCover α {v : FuzzyOpens X | ⇑v ∈ S} := fun x ↦
      let ⟨u, huS, hq⟩ := hcov x; ⟨⟨u, hS u huS⟩, huS, hq⟩
    obtain ⟨𝒰₀, h𝒰₀, β, hβ0, hβα, hβcov⟩ := h hα hcov'
    refine ⟨𝒰₀.image DFunLike.coe, β, ?_, hβ0, hβα, fun x ↦ ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨v, hv, rfl⟩; exact h𝒰₀ hv
    · obtain ⟨v, hv, hq⟩ := hβcov x; exact ⟨⇑v, Finset.mem_image_of_mem _ hv, hq⟩
  · intro h α hα 𝒰 hcov
    have hS : ∀ u ∈ (DFunLike.coe '' 𝒰), LowenSpace.IsFuzzyOpen u := by
      rintro _ ⟨v, _, rfl⟩; exact v.isFuzzyOpen
    have hcov' : ∀ x : X, ∃ u ∈ (DFunLike.coe '' 𝒰), IsQuasiCoincident (fuzzyPoint x α) u :=
      fun x ↦ let ⟨v, hv, hq⟩ := hcov x; ⟨⇑v, ⟨v, hv, rfl⟩, hq⟩
    obtain ⟨S₀, β, hS₀, hβ0, hβα, hβcov⟩ := h hα hS hcov'
    obtain ⟨𝒰₀, h𝒰₀, hEq⟩ := exists_finset_coe_eq_image hS₀
    refine ⟨𝒰₀, h𝒰₀, β, hβ0, hβα, fun x ↦ ?_⟩
    obtain ⟨u, hu, hq⟩ := hβcov x
    obtain ⟨v, hv, rfl⟩ : u ∈ DFunLike.coe '' (𝒰₀ : Set (FuzzyOpens X)) :=
      hEq ▸ Finset.mem_coe.mpr hu
    exact ⟨v, hv, hq⟩

end UnbundledSetCompactness

/-! ### Compactness hierarchy and induced classical topological spaces -/

/-- Every `N`-compact stratified Lowen space is strongly fuzzy compact. -/
@[instance 100]
theorem IsNCompactSpace.to_isStronglyFuzzyCompactSpace
    {X : Type u} [LowenSpace X] [IsNCompactSpace X] : IsStronglyFuzzyCompactSpace X where
  exists_finset_lt {a} ha {𝒰} h𝒰 := by
    let α : unitInterval := unitInterval.symm a
    have hcov : IsOpenAlphaQCover α 𝒰 := by
      rw [isOpenAlphaQCover_iff_iSup, unitInterval.symm_symm]; exact h𝒰
    obtain ⟨𝒰₀, h𝒰₀, hminus⟩ :=
      IsNCompactSpace.exists_finset_alphaMinus (lt_one_iff_symm_pos.mp ha) hcov
    obtain ⟨β, _, hβα, hβcov⟩ := isOpenAlphaMinusQCover_iff_iSup.mp hminus
    have haβ : a < unitInterval.symm β := by simpa [α] using unitInterval.symm_lt_symm.mpr hβα
    exact ⟨𝒰₀, h𝒰₀, fun x ↦ haβ.trans (hβcov x)⟩

/-- Every strongly fuzzy compact stratified Lowen space is Lowen fuzzy compact. -/
@[instance 100]
theorem IsStronglyFuzzyCompactSpace.to_isLowenCompactSpace
    {X : Type u} [LowenSpace X] [IsStronglyFuzzyCompactSpace X] : IsLowenCompactSpace X where
  exists_finset_le {a b} _ _ hba {𝒰} h𝒰 := by
    obtain ⟨𝒰₀, h𝒰₀, hb_lt⟩ := IsStronglyFuzzyCompactSpace.exists_finset_lt
      (hba.trans_le (le_one_unitInterval a)) (fun x ↦ hba.trans_le (h𝒰 x))
    exact ⟨𝒰₀, h𝒰₀, fun x ↦ (hb_lt x).le⟩

/-- Every lower semicontinuous `[0, 1]`-valued function on a nonempty compact topological space
attains its global infimum. -/
private lemma exists_eq_iInf_of_lowerSemicontinuous {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {w : X → unitInterval} (hw : LowerSemicontinuous w) :
    ∃ x₀ : X, w x₀ = ⨅ x : X, w x := by
  classical
  let m : unitInterval := ⨅ x : X, w x
  by_contra! hne
  have hlt : ∀ x : X, m < w x := fun x ↦ lt_of_le_of_ne (iInf_le w x) (hne x).symm
  choose r hr_gt hr_lt using fun x : X ↦ exists_between_unitInterval (hlt x)
  have hopen : ∀ x : X, IsOpen {z : X | r x < w z} := fun x ↦ hw.isOpen_preimage (r x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ {z : X | r x < w z}) hopen
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hr_lt x⟩)
  obtain ⟨x₁⟩ := ‹Nonempty X›
  have hs_ne : s.Nonempty := by
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₁)); exact ⟨x, hx⟩
  let c : unitInterval := s.inf' hs_ne r
  have hmc : m < c := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hr_gt x
  have hcw : ∀ z : X, c ≤ w z := fun z ↦ by
    obtain ⟨x, hx, hrx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
    exact (Finset.inf'_le r hx).trans hrx.le
  exact (hmc.trans_le (le_iInf hcw)).false

private lemma isNCompactSpace_inducedFromTop_of_compactSpace {X : Type u} [TopologicalSpace X]
    [CompactSpace X] : @IsNCompactSpace X (LowenSpace.inducedFromTop X) := by
  classical
  let _ : LowenSpace X := LowenSpace.inducedFromTop X
  refine ⟨fun {α} hα {𝒰} h𝒰 ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · obtain ⟨β, hβ0, hβα⟩ := exists_between_unitInterval hα
    exact ⟨∅, by simp, β, hβ0, hβα, fun x ↦ IsEmpty.elim hX x⟩
  · let w : FuzzyOpens X := sSup 𝒰
    have hw_lsc : LowerSemicontinuous ⇑w :=
      LowenSpace.isFuzzyOpen_inducedFromTop_iff.mp w.isFuzzyOpen
    have hw_gt : ∀ x : X, unitInterval.symm α < w x := fun x ↦ by
      rw [FuzzyOpens.sSup_apply]; exact isOpenAlphaQCover_iff_iSup.mp h𝒰 x
    obtain ⟨x_min, hx_min⟩ := exists_eq_iInf_of_lowerSemicontinuous hw_lsc
    let m : unitInterval := ⨅ x : X, w x
    have hm_gt : unitInterval.symm α < m := by
      change unitInterval.symm α < ⨅ x : X, w x; rw [← hx_min]; exact hw_gt x_min
    obtain ⟨β, hβ_gt, hβα⟩ := exists_between_unitInterval (symm_lt_iff_lt_symm.mp hm_gt)
    have hβ0 : 0 < β := (zero_le_unitInterval (unitInterval.symm m)).trans_lt hβ_gt
    have hβ_lt_m : unitInterval.symm β < m := symm_lt_iff_lt_symm.mpr hβ_gt
    have hopen : ∀ u : 𝒰, IsOpen {x : X | unitInterval.symm β < u.1 x} := fun u ↦
      (LowenSpace.isFuzzyOpen_inducedFromTop_iff.mp u.1.isFuzzyOpen).isOpen_preimage
        (unitInterval.symm β)
    have hcov : (Set.univ : Set X) ⊆ ⋃ u : 𝒰, {x : X | unitInterval.symm β < u.1 x} := by
      intro x _
      have hx : unitInterval.symm β < ⨆ u ∈ 𝒰, u x := by
        rw [← FuzzyOpens.sSup_apply]; exact hβ_lt_m.trans_le (iInf_le (⇑w) x)
      obtain ⟨u, hu, hux⟩ := lt_biSup_unitInterval_iff.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hux⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun u : 𝒰 ↦ {x : X | unitInterval.symm β < u.1 x}) hopen hcov
    refine ⟨t.image Subtype.val, fun u hu ↦ ?_, β, hβ0, hβα, isOpenAlphaQCover_iff_iSup.mpr ?_⟩
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu; exact v.2
    · intro x
      obtain ⟨u, hu, hux⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact lt_finset_biSup_unitInterval_iff.mpr ⟨u.1, Finset.mem_image_of_mem _ hu, hux⟩

private lemma compactSpace_of_isLowenCompactSpace_inducedFromTop {X : Type u} [TopologicalSpace X]
    (h : @IsLowenCompactSpace X (LowenSpace.inducedFromTop X)) : CompactSpace X := by
  classical
  let _ : LowenSpace X := LowenSpace.inducedFromTop X
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hU hcov
  let u : ι → FuzzyOpens X := fun i ↦
    ⟨crispFuzzySet (U i), isFuzzyOpen_crispFuzzySet_inducedFromTop_iff.mpr (hU i)⟩
  have h𝒰_cov : ∀ x : X, (1 : unitInterval) ≤ ⨆ v ∈ Set.range u, v x := fun x ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
    refine le_trans ?_ (le_iSup₂ (f := fun (v : FuzzyOpens X) _ ↦ v x) (u i) ⟨i, rfl⟩)
    simp [u, crispFuzzySet_of_mem hxi]
  obtain ⟨𝒰₀, h𝒰₀, hb_cov⟩ :=
    h.exists_finset_le zero_lt_one half_unitInterval_pos half_unitInterval_lt_one h𝒰_cov
  choose idx hidx using fun v : 𝒰₀ ↦ h𝒰₀ v.2
  refine ⟨𝒰₀.attach.image idx, fun x _ ↦ Set.mem_iUnion₂.mpr ?_⟩
  obtain ⟨v, hv, hvx⟩ := lt_finset_biSup_unitInterval_iff.mp
    (half_unitInterval_pos.trans_le (hb_cov x))
  refine ⟨idx ⟨v, hv⟩, Finset.mem_image_of_mem idx (Finset.mem_attach _ ⟨v, hv⟩), ?_⟩
  by_contra hnot
  have hv_eq : v = u (idx ⟨v, hv⟩) := (hidx ⟨v, hv⟩).symm
  exact hvx.ne' (by rw [hv_eq]; simp [u, crispFuzzySet_of_notMem hnot])

/-- `LowenSpace.inducedFromTop X` is `N`-compact if and only if `X` is classically compact. -/
theorem isNCompactSpace_inducedFromTop_iff_compactSpace {X : Type u} [TopologicalSpace X] :
    @IsNCompactSpace X (LowenSpace.inducedFromTop X) ↔ CompactSpace X := by
  refine ⟨fun h ↦ ?_, fun h ↦ @isNCompactSpace_inducedFromTop_of_compactSpace X _ h⟩
  let _ : LowenSpace X := LowenSpace.inducedFromTop X
  have _ : IsNCompactSpace X := h
  exact compactSpace_of_isLowenCompactSpace_inducedFromTop inferInstance

/-- `LowenSpace.inducedFromTop X` is strongly fuzzy compact if and only if `X` is classically
compact. -/
theorem isStronglyFuzzyCompactSpace_inducedFromTop_iff_compactSpace {X : Type u}
    [TopologicalSpace X] :
    @IsStronglyFuzzyCompactSpace X (LowenSpace.inducedFromTop X) ↔ CompactSpace X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let _ : LowenSpace X := LowenSpace.inducedFromTop X
    have _ : IsStronglyFuzzyCompactSpace X := h
    exact compactSpace_of_isLowenCompactSpace_inducedFromTop inferInstance
  · let _ : LowenSpace X := LowenSpace.inducedFromTop X
    have _ : IsNCompactSpace X := @isNCompactSpace_inducedFromTop_of_compactSpace X _ h
    exact inferInstance

/-- `LowenSpace.inducedFromTop X` is Lowen fuzzy compact if and only if `X` is classically
compact. -/
theorem isLowenCompactSpace_inducedFromTop_iff_compactSpace {X : Type u} [TopologicalSpace X] :
    @IsLowenCompactSpace X (LowenSpace.inducedFromTop X) ↔ CompactSpace X := by
  refine ⟨compactSpace_of_isLowenCompactSpace_inducedFromTop, fun h ↦ ?_⟩
  let _ : LowenSpace X := LowenSpace.inducedFromTop X
  have _ : IsNCompactSpace X := @isNCompactSpace_inducedFromTop_of_compactSpace X _ h
  exact inferInstance

/-- `LowenSpace.inducedFromTop X` satisfies Wang's `FT₂` separation axiom if and only if `X` is
classically Hausdorff (`T2Space X`). -/
theorem isFT2Space_inducedFromTop_iff_t2Space {X : Type u} [TopologicalSpace X] :
    @IsFT2Space X (LowenSpace.inducedFromTop X) ↔ T2Space X := by
  let _ : LowenSpace X := LowenSpace.inducedFromTop X
  rw [isFT2Space_iff_lt]
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_⟩
    obtain ⟨u, v, hu, hv, huv⟩ := h hxy half_unitInterval_pos half_unitInterval_pos
    refine ⟨{z | unitInterval.symm half_unitInterval < u z},
      {z | unitInterval.symm half_unitInterval < v z},
      (LowenSpace.isFuzzyOpen_inducedFromTop_iff.mp u.isFuzzyOpen).isOpen_preimage _,
      (LowenSpace.isFuzzyOpen_inducedFromTop_iff.mp v.isFuzzyOpen).isOpen_preimage _,
      hu, hv, Set.disjoint_left.mpr fun z hzG hzH ↦ ?_⟩
    have hz : 0 < (u ⊓ v) z :=
      (lt_one_iff_symm_pos.mp half_unitInterval_lt_one).trans (lt_inf_iff.mpr ⟨hzG, hzH⟩)
    rw [huv] at hz; exact hz.false
  · intro h x y hxy α β hα hβ
    obtain ⟨G, H, hG, hH, hxG, hyH, hGH⟩ := @t2_separation X _ h x y hxy
    refine ⟨⟨crispFuzzySet G, isFuzzyOpen_crispFuzzySet_inducedFromTop_iff.mpr hG⟩,
      ⟨crispFuzzySet H, isFuzzyOpen_crispFuzzySet_inducedFromTop_iff.mpr hH⟩,
      by simpa [crispFuzzySet_of_mem hxG] using pos_iff_symm_lt_one.mp hα,
      by simpa [crispFuzzySet_of_mem hyH] using pos_iff_symm_lt_one.mp hβ, ?_⟩
    ext z
    by_cases hzG : z ∈ G
    · simp [crispFuzzySet_of_mem hzG, crispFuzzySet_of_notMem (Set.disjoint_left.mp hGH hzG)]
    · simp [crispFuzzySet_of_notMem hzG]

section WithInducedLowenInstances

variable {X : Type u} [t : TopologicalSpace X]

private lemma homeomorph_compactSpace_iff {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) : CompactSpace A ↔ CompactSpace B := by
  simp only [← isCompact_univ_iff]
  exact ⟨fun hA ↦ by rw [← h.surjective.range_eq, ← Set.image_univ]; exact hA.image h.continuous,
    fun hB ↦ by
      rw [← h.symm.surjective.range_eq, ← Set.image_univ]; exact hB.image h.symm.continuous⟩

private lemma homeomorph_t2Space_iff {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) : T2Space A ↔ T2Space B := by
  refine ⟨fun hA ↦ ⟨fun x y hxy ↦ ?_⟩, fun hB ↦ ⟨fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
      @t2_separation A _ hA (h.symm x) (h.symm y) (fun heq ↦ hxy (by simpa using congrArg h heq))
    exact ⟨h.symm ⁻¹' U, h.symm ⁻¹' V, hU.preimage h.symm.continuous,
      hV.preimage h.symm.continuous, hxU, hyV,
      Set.disjoint_left.mpr fun _ hzU hzV ↦ Set.disjoint_left.mp hUV hzU hzV⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
      @t2_separation B _ hB (h x) (h y) (fun heq ↦ hxy (h.injective heq))
    exact ⟨h ⁻¹' U, h ⁻¹' V, hU.preimage h.continuous, hV.preimage h.continuous, hxU, hyV,
      Set.disjoint_left.mpr fun _ hzU hzV ↦ Set.disjoint_left.mp hUV hzU hzV⟩

private def homeomorphWithInducedLowen :
    @Homeomorph (WithInducedLowen X) X (TopologicalSpace.induced WithInducedLowen.val t) t :=
  let _ : TopologicalSpace (WithInducedLowen X) := TopologicalSpace.induced WithInducedLowen.val t
  { toEquiv := WithInducedLowen.equiv X
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

private lemma instLowenSpaceWithInducedLowen_eq_inducedFromTop :
    instLowenSpaceWithInducedLowen X =
      @LowenSpace.inducedFromTop (WithInducedLowen X)
        (TopologicalSpace.induced WithInducedLowen.val t) := by
  let tW : TopologicalSpace (WithInducedLowen X) := TopologicalSpace.induced WithInducedLowen.val t
  ext u
  change @LowenSpace.IsFuzzyOpen _ (instLowenSpaceWithInducedLowen X) u ↔
    @LowenSpace.IsFuzzyOpen _ (@LowenSpace.inducedFromTop _ tW) u
  rw [isFuzzyOpen_withInducedLowen_iff, @LowenSpace.isFuzzyOpen_inducedFromTop_iff _ tW,
    lowerSemicontinuous_iff_isOpen_preimage, @lowerSemicontinuous_iff_isOpen_preimage _ _ tW _]
  refine forall_congr' fun r ↦ ⟨fun hr ↦ ⟨u ∘ WithInducedLowen.of ⁻¹' Set.Ioi r, hr, rfl⟩, ?_⟩
  rintro ⟨W, hW, hpre⟩
  have heq : (u ∘ WithInducedLowen.of) ⁻¹' Set.Ioi r = W :=
    Set.ext fun x ↦ (Set.ext_iff.mp hpre (WithInducedLowen.of x)).symm
  rwa [heq]

/-- `WithInducedLowen X` is `N`-compact if and only if `X` is classically compact. -/
theorem isNCompactSpace_withInducedLowen_iff_compactSpace :
    IsNCompactSpace (WithInducedLowen X) ↔ CompactSpace X := by
  let tW : TopologicalSpace (WithInducedLowen X) := TopologicalSpace.induced WithInducedLowen.val t
  change @IsNCompactSpace (WithInducedLowen X) (instLowenSpaceWithInducedLowen X) ↔ CompactSpace X
  rw [instLowenSpaceWithInducedLowen_eq_inducedFromTop,
    @isNCompactSpace_inducedFromTop_iff_compactSpace _ tW]
  exact @homeomorph_compactSpace_iff _ _ tW t homeomorphWithInducedLowen

/-- `WithInducedLowen X` is strongly fuzzy compact if and only if `X` is classically compact. -/
theorem isStronglyFuzzyCompactSpace_withInducedLowen_iff_compactSpace :
    IsStronglyFuzzyCompactSpace (WithInducedLowen X) ↔ CompactSpace X := by
  let tW : TopologicalSpace (WithInducedLowen X) := TopologicalSpace.induced WithInducedLowen.val t
  change @IsStronglyFuzzyCompactSpace (WithInducedLowen X) (instLowenSpaceWithInducedLowen X) ↔
    CompactSpace X
  rw [instLowenSpaceWithInducedLowen_eq_inducedFromTop,
    @isStronglyFuzzyCompactSpace_inducedFromTop_iff_compactSpace _ tW]
  exact @homeomorph_compactSpace_iff _ _ tW t homeomorphWithInducedLowen

/-- `WithInducedLowen X` is Lowen fuzzy compact if and only if `X` is classically compact. -/
theorem isLowenCompactSpace_withInducedLowen_iff_compactSpace :
    IsLowenCompactSpace (WithInducedLowen X) ↔ CompactSpace X := by
  let tW : TopologicalSpace (WithInducedLowen X) := TopologicalSpace.induced WithInducedLowen.val t
  change @IsLowenCompactSpace (WithInducedLowen X) (instLowenSpaceWithInducedLowen X) ↔
    CompactSpace X
  rw [instLowenSpaceWithInducedLowen_eq_inducedFromTop,
    @isLowenCompactSpace_inducedFromTop_iff_compactSpace _ tW]
  exact @homeomorph_compactSpace_iff _ _ tW t homeomorphWithInducedLowen

/-- `WithInducedLowen X` satisfies Wang's `FT₂` axiom if and only if `X` is classically
Hausdorff (`T2Space X`). -/
theorem isFT2Space_withInducedLowen_iff_t2Space :
    IsFT2Space (WithInducedLowen X) ↔ T2Space X := by
  let tW : TopologicalSpace (WithInducedLowen X) := TopologicalSpace.induced WithInducedLowen.val t
  change @IsFT2Space (WithInducedLowen X) (instLowenSpaceWithInducedLowen X) ↔ T2Space X
  rw [instLowenSpaceWithInducedLowen_eq_inducedFromTop,
    @isFT2Space_inducedFromTop_iff_t2Space _ tW]
  exact @homeomorph_t2Space_iff _ _ tW t homeomorphWithInducedLowen

/-- A compact topological space `X` induces an `N`-compact Lowen space `WithInducedLowen X`. -/
instance instIsNCompactSpaceWithInducedLowen [CompactSpace X] :
    IsNCompactSpace (WithInducedLowen X) :=
  isNCompactSpace_withInducedLowen_iff_compactSpace.mpr ‹CompactSpace X›

/-- A Hausdorff topological space `X` induces an `FT₂` Lowen space `WithInducedLowen X`. -/
instance instIsFT2SpaceWithInducedLowen [T2Space X] :
    IsFT2Space (WithInducedLowen X) :=
  isFT2Space_withInducedLowen_iff_t2Space.mpr ‹T2Space X›

end WithInducedLowenInstances

/-! ### Lowen's compact Hausdorff topological generation theorem -/

section FT2TopologicalModification

variable {X : Type u} [LowenSpace X] [IsFT2Space X]

/-- The classical topological modification `LowenSpace.toTopologicalSpace X` of any `FT₂` Lowen
space is Hausdorff (`T2Space`). -/
theorem t2Space_toTopologicalSpace : @T2Space X (LowenSpace.toTopologicalSpace X) := by
  refine @T2Space.mk X (LowenSpace.toTopologicalSpace X) fun x y hxy ↦ ?_
  obtain ⟨u, v, hu, hv, huv⟩ :=
    (isFT2Space_iff_lt.mp ‹IsFT2Space X›) hxy half_unitInterval_pos half_unitInterval_pos
  have hG : IsOpen[LowenSpace.toTopologicalSpace X]
      {z : X | unitInterval.symm half_unitInterval < u z} := by
    rw [LowenSpace.toTopologicalSpace_def]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨u, unitInterval.symm half_unitInterval, rfl⟩
  have hH : IsOpen[LowenSpace.toTopologicalSpace X]
      {z : X | unitInterval.symm half_unitInterval < v z} := by
    rw [LowenSpace.toTopologicalSpace_def]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨v, unitInterval.symm half_unitInterval, rfl⟩
  refine ⟨_, _, hG, hH, hu, hv, Set.disjoint_left.mpr fun z hzG hzH ↦ ?_⟩
  have hz : 0 < (u ⊓ v) z :=
    (lt_one_iff_symm_pos.mp half_unitInterval_lt_one).trans (lt_inf_iff.mpr ⟨hzG, hzH⟩)
  rw [huv] at hz; exact hz.false

end FT2TopologicalModification

section CompactHausdorffGeneration

variable {X : Type u} [LowenSpace X] [IsLowenCompactSpace X] [IsFT2Space X]

private lemma lt_finset_inf_unitInterval {ι : Type*} (s : Finset ι) (f : ι → unitInterval)
    {a : unitInterval} (ha : a < 1) (hf : ∀ i ∈ s, a < f i) : a < s.inf f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ha
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact lt_inf_iff.mpr ⟨hf i (Finset.mem_insert_self i s),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)⟩

private lemma exists_fuzzyOpen_gt_and_eq_zero_outside (u : FuzzyOpens X) (t : unitInterval)
    {x₀ : X} (hx₀ : t < u x₀) {a : unitInterval} (ha : a < 1) :
    ∃ W : FuzzyOpens X, a < W x₀ ∧ ∀ z : X, u z ≤ t → W z = 0 := by
  classical
  obtain ⟨b, htb, hbu⟩ := exists_between_unitInterval hx₀
  obtain ⟨s, hbs, hsu⟩ := exists_between_unitInterval hbu
  have hb0 : 0 < b := (zero_le_unitInterval t).trans_lt htb
  have hs1 : s < 1 := hsu.trans_le (le_one_unitInterval (u x₀))
  let B : Set X := {y : X | u y < s}
  have hsep : ∀ y : B, ∃ U V : FuzzyOpens X, a < U x₀ ∧ s < V y.1 ∧ U ⊓ V = ⊥ := fun y ↦
    (isFT2Space_iff_exists_lt_one.mp ‹IsFT2Space X›)
      (fun h ↦ (y.2.trans hsu).ne (congrArg (⇑u) h.symm)) ha hs1
  choose U V hUx₀ hVy hUV using hsep
  let 𝒱 : Set (FuzzyOpens X) := insert u (Set.range V)
  have h𝒱_cov : ∀ z : X, s ≤ ⨆ w ∈ 𝒱, w z := fun z ↦ by
    rcases lt_or_ge (u z) s with hzs | hsz
    · exact (hVy ⟨z, hzs⟩).le.trans
        (le_iSup₂ (f := fun (w : FuzzyOpens X) _ ↦ w z) (V ⟨z, hzs⟩) (Or.inr ⟨⟨z, hzs⟩, rfl⟩))
    · exact hsz.trans (le_iSup₂ (f := fun (w : FuzzyOpens X) _ ↦ w z) u (Or.inl rfl))
  obtain ⟨𝒱₀, h𝒱₀_sub, h𝒱₀_cov⟩ :=
    IsLowenCompactSpace.exists_finset_le (hb0.trans hbs) hb0 hbs h𝒱_cov
  obtain ⟨idx, hidx⟩ := Classical.axiomOfChoice
    (fun w : {w : FuzzyOpens X // w ∈ 𝒱₀.erase u} ↦
      show ∃ y : B, V y = w.1 from
        (h𝒱₀_sub (Finset.mem_of_mem_erase w.2)).resolve_left (Finset.ne_of_mem_erase w.2))
  let F : Finset B := (𝒱₀.erase u).attach.image idx
  refine ⟨F.inf U, ?_, fun z hzt ↦ ?_⟩
  · rw [FuzzyOpens.finset_inf_apply]
    exact lt_finset_inf_unitInterval F (fun y ↦ U y x₀) ha fun y _ ↦ hUx₀ y
  · have hsup : b ≤ u z ⊔ ⨆ y ∈ F, V y z :=
      (h𝒱₀_cov z).trans (iSup₂_le fun w hw ↦ by
        by_cases hwu : w = u
        · subst hwu; exact le_sup_left
        · have hw' : w ∈ 𝒱₀.erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
          have hw_eq : w = V (idx ⟨w, hw'⟩) := (hidx ⟨w, hw'⟩).symm
          rw [hw_eq]
          exact le_sup_of_le_right (le_iSup₂ (f := fun (y : B) _ ↦ V y z) (idx ⟨w, hw'⟩)
            (Finset.mem_image_of_mem idx (Finset.mem_attach _ ⟨w, hw'⟩))))
    have hbF : b ≤ ⨆ y ∈ F, V y z :=
      (le_sup_iff.mp hsup).resolve_left (not_le_of_gt (hzt.trans_lt htb))
    obtain ⟨y₀, hy₀F, hy₀_pos⟩ := lt_finset_biSup_unitInterval_iff.mp (hb0.trans_le hbF)
    have hinf_zero : U y₀ z ⊓ V y₀ z = 0 := by change (U y₀ ⊓ V y₀) z = 0; rw [hUV y₀]; rfl
    have hUy₀ : U y₀ z = 0 := by
      by_contra hne
      have hpos : 0 < U y₀ z := lt_of_le_of_ne (zero_le_unitInterval _) (Ne.symm hne)
      exact (hinf_zero ▸ (lt_inf_iff.mpr ⟨hpos, hy₀_pos⟩ : 0 < U y₀ z ⊓ V y₀ z)).false
    refine le_antisymm ?_ (zero_le_unitInterval _)
    rw [FuzzyOpens.finset_inf_apply]
    exact (Finset.inf_le hy₀F).trans hUy₀.le

/-- In a Lowen fuzzy compact `FT₂` space, every strict upper level set `{x : X | t < u x}` of a
fuzzy open set `u` has fuzzy open crisp indicator `crispFuzzySet {x : X | t < u x}`. -/
theorem isFuzzyOpen_crispFuzzySet_gt (u : FuzzyOpens X) (t : unitInterval) :
    LowenSpace.IsFuzzyOpen (crispFuzzySet {x : X | t < u x}) := by
  let A : Set X := {x : X | t < u x}
  choose W hWx₀ hWzero using fun p : A × {a : unitInterval // a < 1} ↦
    exists_fuzzyOpen_gt_and_eq_zero_outside u t p.1.2 p.2.2
  have hEq : crispFuzzySet A = ⇑(⨆ p : A × {a : unitInterval // a < 1}, W p) := by
    funext z
    rw [FuzzyOpens.iSup_apply]
    by_cases hz : z ∈ A
    · rw [crispFuzzySet_of_mem hz]
      refine (le_antisymm (le_one_unitInterval _) ?_).symm
      by_contra! hlt
      let p₀ : A × {a : unitInterval // a < 1} := (⟨z, hz⟩, ⟨⨆ p, W p z, hlt⟩)
      exact ((hWx₀ p₀).trans_le
        (le_iSup (fun p : A × {a : unitInterval // a < 1} ↦ W p z) p₀)).false
    · rw [crispFuzzySet_of_notMem hz]
      exact (le_antisymm (iSup_le fun p ↦ (hWzero p z (not_lt.mp hz)).le)
        (zero_le_unitInterval _)).symm
  rw [show {x : X | t < u x} = A from rfl, hEq]
  exact (⨆ p : A × {a : unitInterval // a < 1}, W p).isFuzzyOpen

/-- In a Lowen fuzzy compact `FT₂` space, every open set `G` of the underlying classical topology
`LowenSpace.toTopologicalSpace X` has fuzzy open crisp indicator `crispFuzzySet G`. -/
theorem isFuzzyOpen_crispFuzzySet_of_isOpen_toTopologicalSpace {G : Set X}
    (hG : IsOpen[LowenSpace.toTopologicalSpace X] G) :
    LowenSpace.IsFuzzyOpen (crispFuzzySet G) := by
  rw [LowenSpace.toTopologicalSpace_def] at hG
  induction hG with
  | basic _ h => obtain ⟨u, r, rfl⟩ := h; exact isFuzzyOpen_crispFuzzySet_gt u r
  | univ =>
    rw [show crispFuzzySet (Set.univ : Set X) = 1 from funext fun _ ↦ by simp]
    exact LowenSpace.isFuzzyOpen_one
  | inter s₁ s₂ _ _ ih₁ ih₂ =>
    have hEq : crispFuzzySet (s₁ ∩ s₂) = crispFuzzySet s₁ ⊓ crispFuzzySet s₂ := funext fun x ↦ by
      by_cases hx₁ : x ∈ s₁ <;> by_cases hx₂ : x ∈ s₂ <;> simp [hx₁, hx₂]
    rw [hEq]; exact ih₁.inf ih₂
  | sUnion S _ ih =>
    have hEq : crispFuzzySet (⋃₀ S) = ⨆ s : S, crispFuzzySet s.1 := funext fun x ↦ by
      rw [_root_.iSup_apply]
      by_cases hx : x ∈ ⋃₀ S
      · rw [crispFuzzySet_of_mem hx]
        obtain ⟨s, hs, hxs⟩ := hx
        exact (le_antisymm (le_one_unitInterval _)
          (by simpa [crispFuzzySet_of_mem hxs] using
            le_iSup (fun t : S ↦ crispFuzzySet t.1 x) ⟨s, hs⟩)).symm
      · rw [crispFuzzySet_of_notMem hx]
        refine (le_antisymm (iSup_le fun s ↦ ?_) (zero_le_unitInterval _)).symm
        simp [crispFuzzySet_of_notMem fun hxs ↦ hx ⟨s.1, s.2, hxs⟩]
    rw [hEq]; exact LowenSpace.isFuzzyOpen_iSup fun s ↦ ih s.1 s.2

/-- Lowen's topological generation theorem: every Lowen fuzzy compact `FT₂` space coincides with
`LowenSpace.inducedFromTop` of its underlying classical topology
`LowenSpace.toTopologicalSpace X`. -/
theorem eq_inducedFromTop_toTopologicalSpace :
    ‹LowenSpace X› = @LowenSpace.inducedFromTop X (LowenSpace.toTopologicalSpace X) := by
  refine le_antisymm (LowenSpace.le_inducedFromTop_toTopologicalSpace X) ?_
  let t : TopologicalSpace X := LowenSpace.toTopologicalSpace X
  rw [@LowenSpace.inducedFromTop_eq_generateFrom X t, LowenSpace.generateFrom_le_iff]
  rintro _ ⟨a, U, rfl⟩
  exact (LowenSpace.isFuzzyOpen_const a).inf
    (isFuzzyOpen_crispFuzzySet_of_isOpen_toTopologicalSpace U.isOpen)

/-- For any Lowen fuzzy compact `FT₂` space `X`, the classical topological modification
`LowenSpace.toTopologicalSpace X` is compact. -/
theorem compactSpace_toTopologicalSpace :
    @CompactSpace X (LowenSpace.toTopologicalSpace X) := by
  have hEq := eq_inducedFromTop_toTopologicalSpace (X := X)
  let _ : TopologicalSpace X := LowenSpace.toTopologicalSpace X
  exact isLowenCompactSpace_inducedFromTop_iff_compactSpace.mp (hEq ▸ ‹IsLowenCompactSpace X›)

end CompactHausdorffGeneration

/-! ### Equivalence of fuzzy compactness notions under `FT₂` separation -/

/-- Uniqueness of a classical topology inducing a Lowen space: if `‹LowenSpace X›` equals
`@LowenSpace.inducedFromTop X t`, then `t = LowenSpace.toTopologicalSpace X`. -/
theorem eq_toTopologicalSpace_of_eq_inducedFromTop {X : Type u} [LowenSpace X]
    {t : TopologicalSpace X} (h : ‹LowenSpace X› = @LowenSpace.inducedFromTop X t) :
    t = LowenSpace.toTopologicalSpace X := by
  have hcongr := congrArg (@LowenSpace.toTopologicalSpace X) h
  rwa [@LowenSpace.toTopologicalSpace_inducedFromTop X t, eq_comm] at hcongr

section FT2CompactEquivalence

variable (X : Type u) [LowenSpace X] [IsFT2Space X]

/-- Under Wang's `FT₂` separation axiom, the following four conditions on a stratified Lowen fuzzy
topological space `X` are equivalent:
1. `IsNCompactSpace X`;
2. `IsStronglyFuzzyCompactSpace X`;
3. `IsLowenCompactSpace X`;
4. `X` is induced (`LowenSpace.inducedFromTop`) by a classical compact Hausdorff topology on `X`. -/
theorem isFT2Space_compact_tfae :
    [IsNCompactSpace X,
      IsStronglyFuzzyCompactSpace X,
      IsLowenCompactSpace X,
      ∃ t : TopologicalSpace X,
        @CompactSpace X t ∧ @T2Space X t ∧
          ‹LowenSpace X› = @LowenSpace.inducedFromTop X t].TFAE := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 4 := fun _ ↦
    ⟨LowenSpace.toTopologicalSpace X, compactSpace_toTopologicalSpace,
      t2Space_toTopologicalSpace, eq_inducedFromTop_toTopologicalSpace⟩
  tfae_have 4 → 1 := by
    rintro ⟨t, hcomp, _, hEq⟩; rw [hEq]
    exact (@isNCompactSpace_inducedFromTop_iff_compactSpace X t).mpr hcomp
  tfae_finish

variable {X}

/-- Under `FT₂` separation, `N`-compactness and strong fuzzy compactness are equivalent. -/
theorem isNCompactSpace_iff_isStronglyFuzzyCompactSpace_of_isFT2Space :
    IsNCompactSpace X ↔ IsStronglyFuzzyCompactSpace X :=
  (isFT2Space_compact_tfae X).out 1 2

/-- Under `FT₂` separation, strong fuzzy compactness and Lowen fuzzy compactness are equivalent. -/
theorem isStronglyFuzzyCompactSpace_iff_isLowenCompactSpace_of_isFT2Space :
    IsStronglyFuzzyCompactSpace X ↔ IsLowenCompactSpace X :=
  (isFT2Space_compact_tfae X).out 2 3

/-- Under `FT₂` separation, `N`-compactness and Lowen fuzzy compactness are equivalent. -/
theorem isNCompactSpace_iff_isLowenCompactSpace_of_isFT2Space :
    IsNCompactSpace X ↔ IsLowenCompactSpace X :=
  (isFT2Space_compact_tfae X).out 1 3

/-- Under `FT₂` separation, `X` is Lowen fuzzy compact if and only if `‹LowenSpace X›` is induced
by a classical compact Hausdorff topology on `X`. -/
theorem isLowenCompactSpace_iff_exists_compact_t2_inducedFromTop :
    IsLowenCompactSpace X ↔
      ∃ t : TopologicalSpace X,
        @CompactSpace X t ∧ @T2Space X t ∧ ‹LowenSpace X› = @LowenSpace.inducedFromTop X t :=
  (isFT2Space_compact_tfae X).out 3 4

end FT2CompactEquivalence

/-! ### Strictness counterexamples on `Set.Ioo (0 : ℝ) 1` without `FT₂` separation -/

section StrictnessWitnesses

/-- Canonical order-preserving inclusion `(0, 1) → [0, 1]` from `Set.Ioo (0 : ℝ) 1` into
`unitInterval`. -/
@[expose]
def openUnitIntervalIncl (x : Set.Ioo (0 : ℝ) 1) : unitInterval := ⟨x.1, x.2.1.le, x.2.2.le⟩

lemma openUnitIntervalIncl_def (x : Set.Ioo (0 : ℝ) 1) :
    openUnitIntervalIncl x = ⟨x.1, x.2.1.le, x.2.2.le⟩ := rfl

@[simp, grind =] lemma coe_openUnitIntervalIncl (x : Set.Ioo (0 : ℝ) 1) :
    (openUnitIntervalIncl x : ℝ) = x.1 := rfl

lemma openUnitIntervalIncl_pos (x : Set.Ioo (0 : ℝ) 1) : 0 < openUnitIntervalIncl x :=
  Subtype.mk_lt_mk.mpr x.2.1

/-- Stratified Lowen fuzzy topology on `Set.Ioo (0 : ℝ) 1` generated by the single inclusion map
`openUnitIntervalIncl`. -/
@[expose, instance_reducible]
def LowenSpace.openUnitIntervalId : LowenSpace (Set.Ioo (0 : ℝ) 1) :=
  LowenSpace.generateFrom {openUnitIntervalIncl}

lemma LowenSpace.openUnitIntervalId_def :
    LowenSpace.openUnitIntervalId = LowenSpace.generateFrom {openUnitIntervalIncl} := rfl

private lemma mem_openUnitIntervalId_sugeno {u : Set.Ioo (0 : ℝ) 1 → unitInterval}
    (hu : u ∈ LowenSpace.openUnitIntervalId) :
    ∃ a b : unitInterval, a ≤ b ∧
      ∀ x : Set.Ioo (0 : ℝ) 1, u x = a ⊔ (openUnitIntervalIncl x ⊓ b) := by
  let τS : LowenSpace (Set.Ioo (0 : ℝ) 1) :=
    { opens :=
        {w | ∃ a b : unitInterval, a ≤ b ∧
          ∀ x : Set.Ioo (0 : ℝ) 1, w x = a ⊔ (openUnitIntervalIncl x ⊓ b)}
      const_mem_opens := fun a ↦ ⟨a, a, le_rfl, fun x ↦ by simp⟩
      inf_mem_opens := by
        rintro w₁ w₂ ⟨a₁, b₁, h₁, hw₁⟩ ⟨a₂, b₂, h₂, hw₂⟩
        refine ⟨a₁ ⊓ a₂, b₁ ⊓ b₂, inf_le_inf h₁ h₂, fun x ↦ ?_⟩
        have hsup₁ : a₁ ⊔ (openUnitIntervalIncl x ⊓ b₁) = (a₁ ⊔ openUnitIntervalIncl x) ⊓ b₁ := by
          rw [inf_sup_right, inf_eq_left.mpr h₁]
        have hsup₂ : a₂ ⊔ (openUnitIntervalIncl x ⊓ b₂) = (a₂ ⊔ openUnitIntervalIncl x) ⊓ b₂ := by
          rw [inf_sup_right, inf_eq_left.mpr h₂]
        have hsup₁₂ : (a₁ ⊓ a₂) ⊔ (openUnitIntervalIncl x ⊓ (b₁ ⊓ b₂)) =
            ((a₁ ⊓ a₂) ⊔ openUnitIntervalIncl x) ⊓ (b₁ ⊓ b₂) := by
          rw [inf_sup_right, inf_eq_left.mpr (inf_le_inf h₁ h₂)]
        change w₁ x ⊓ w₂ x = _
        rw [hw₁ x, hw₂ x, hsup₁, hsup₂, hsup₁₂, inf_inf_inf_comm, ← sup_inf_right]
      sSup_mem_opens := fun {S} hS ↦ by
        choose a b hab hw using fun w : S ↦ hS w.1 w.2
        refine ⟨⨆ w : S, a w, ⨆ w : S, b w, iSup_mono hab, fun x ↦ ?_⟩
        rw [_root_.sSup_apply, show (⨆ w : S, w.1 x) =
            ⨆ w : S, (a w ⊔ (openUnitIntervalIncl x ⊓ b w)) from iSup_congr fun w ↦ hw w x,
          iSup_sup_eq, ← inf_iSup_eq] }
  have hle : LowenSpace.openUnitIntervalId ≤ τS := by
    rw [LowenSpace.openUnitIntervalId_def, LowenSpace.generateFrom_le_iff]
    rintro _ rfl
    exact ⟨0, 1, zero_le_one, fun x ↦ by simp [unitInterval.le_one']⟩
  exact hle hu

/-- `Set.Ioo (0 : ℝ) 1` equipped with `LowenSpace.openUnitIntervalId` is strongly fuzzy compact. -/
theorem isStronglyFuzzyCompactSpace_openUnitIntervalId :
    @IsStronglyFuzzyCompactSpace (Set.Ioo (0 : ℝ) 1) LowenSpace.openUnitIntervalId := by
  let _ : LowenSpace (Set.Ioo (0 : ℝ) 1) := LowenSpace.openUnitIntervalId
  refine ⟨fun {c} hc {𝒰} h𝒰 ↦ ?_⟩
  rcases eq_or_lt_of_le (zero_le_unitInterval c) with hc0 | hc0
  · rcases hc0.symm with rfl
    let x₀ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨u, hu, hux₀⟩ := lt_biSup_unitInterval_iff.mp (h𝒰 x₀)
    obtain ⟨a, b, hab, hform⟩ := mem_openUnitIntervalId_sugeno u.isFuzzyOpen
    have hb_pos : 0 < b := hux₀.trans_le (by rw [hform x₀]; exact sup_le hab inf_le_right)
    refine ⟨{u}, by simpa using hu, fun x ↦ ?_⟩
    rw [Finset.iSup_singleton, hform x]
    exact (lt_inf_iff.mpr ⟨openUnitIntervalIncl_pos x, hb_pos⟩).trans_le le_sup_right
  · have hc_real : 0 < (c : ℝ) := hc0
    have hc1_real : (c : ℝ) < 1 := hc
    let x₀ : Set.Ioo (0 : ℝ) 1 := ⟨(c : ℝ) / 2, by linarith, by linarith⟩
    have hx₀_lt : openUnitIntervalIncl x₀ < c :=
      Subtype.mk_lt_mk.mpr (by change (c : ℝ) / 2 < (c : ℝ); linarith)
    obtain ⟨u, hu, hux₀⟩ := lt_biSup_unitInterval_iff.mp (h𝒰 x₀)
    obtain ⟨a, b, _, hform⟩ := mem_openUnitIntervalId_sugeno u.isFuzzyOpen
    have hc_lt_a : c < a := by
      rw [hform x₀] at hux₀
      exact (lt_sup_iff.mp hux₀).resolve_right fun hcb ↦
        ((hcb.trans_le inf_le_left).trans hx₀_lt).false
    refine ⟨{u}, by simpa using hu, fun x ↦ ?_⟩
    rw [Finset.iSup_singleton, hform x]
    exact hc_lt_a.trans_le le_sup_left

/-- `Set.Ioo (0 : ℝ) 1` equipped with `LowenSpace.openUnitIntervalId` is not `N`-compact. -/
theorem not_isNCompactSpace_openUnitIntervalId :
    ¬ @IsNCompactSpace (Set.Ioo (0 : ℝ) 1) LowenSpace.openUnitIntervalId := by
  let _ : LowenSpace (Set.Ioo (0 : ℝ) 1) := LowenSpace.openUnitIntervalId
  intro hN
  let u₀ : FuzzyOpens (Set.Ioo (0 : ℝ) 1) :=
    ⟨openUnitIntervalIncl, LowenSpace.mem_generateFrom_of_mem rfl⟩
  have hcov : IsOpenAlphaQCover 1 ({u₀} : Set (FuzzyOpens (Set.Ioo (0 : ℝ) 1))) :=
    isOpenAlphaQCover_iff_iSup.mpr fun x ↦ by
      simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, unitInterval.symm_one]
      exact openUnitIntervalIncl_pos x
  obtain ⟨𝒰₀, h𝒰₀, hminus⟩ := hN.exists_finset_alphaMinus zero_lt_one hcov
  obtain ⟨β, hβ0, hβ1, hβcov⟩ := isOpenAlphaMinusQCover_iff_iSup.mp hminus
  have hsymm_pos : 0 < (unitInterval.symm β : ℝ) := lt_one_iff_symm_pos.mp hβ1
  have hsymm_lt_one : (unitInterval.symm β : ℝ) < 1 := pos_iff_symm_lt_one.mp hβ0
  let xβ : Set.Ioo (0 : ℝ) 1 := ⟨(unitInterval.symm β : ℝ) / 2, by linarith, by linarith⟩
  have hxβ_le : (⨆ u ∈ 𝒰₀, u xβ) ≤ openUnitIntervalIncl xβ :=
    iSup₂_le fun u hu ↦ by obtain rfl : u = u₀ := h𝒰₀ hu; exact le_rfl
  have hlt : unitInterval.symm β < openUnitIntervalIncl xβ := (hβcov xβ).trans_le hxβ_le
  rw [← Subtype.coe_lt_coe, coe_openUnitIntervalIncl] at hlt
  change (unitInterval.symm β : ℝ) < (unitInterval.symm β : ℝ) / 2 at hlt
  linarith

/-- `Set.Ioo (0 : ℝ) 1` equipped with `LowenSpace.openUnitIntervalId` does not satisfy `FT₂`. -/
theorem not_isFT2Space_openUnitIntervalId :
    ¬ @IsFT2Space (Set.Ioo (0 : ℝ) 1) LowenSpace.openUnitIntervalId := by
  let _ : LowenSpace (Set.Ioo (0 : ℝ) 1) := LowenSpace.openUnitIntervalId
  exact fun h ↦ not_isNCompactSpace_openUnitIntervalId
    ((@isNCompactSpace_iff_isStronglyFuzzyCompactSpace_of_isFT2Space _ _ h).mpr
      isStronglyFuzzyCompactSpace_openUnitIntervalId)

/-- Strictness of `IsNCompactSpace → IsStronglyFuzzyCompactSpace`: there exists a stratified Lowen
fuzzy topology on `Set.Ioo (0 : ℝ) 1` that is strongly fuzzy compact and not `N`-compact. -/
theorem exists_isStronglyFuzzyCompactSpace_and_not_isNCompactSpace :
    ∃ τ : LowenSpace (Set.Ioo (0 : ℝ) 1),
      @IsStronglyFuzzyCompactSpace (Set.Ioo (0 : ℝ) 1) τ ∧
        ¬ @IsNCompactSpace (Set.Ioo (0 : ℝ) 1) τ :=
  ⟨LowenSpace.openUnitIntervalId, isStronglyFuzzyCompactSpace_openUnitIntervalId,
    not_isNCompactSpace_openUnitIntervalId⟩

/-- Truncated generator `h_{n+1} = openUnitIntervalIncl ⊓ crispFuzzySet (1/(n+1), 1)` on
`Set.Ioo (0 : ℝ) 1`. -/
@[expose]
noncomputable def openUnitIntervalTrunc (n : ℕ) : Set.Ioo (0 : ℝ) 1 → unitInterval :=
  openUnitIntervalIncl ⊓ crispFuzzySet {x : Set.Ioo (0 : ℝ) 1 | (1 : ℝ) / ((n : ℝ) + 1) < x.1}

lemma openUnitIntervalTrunc_def (n : ℕ) :
    openUnitIntervalTrunc n =
      openUnitIntervalIncl ⊓
        crispFuzzySet {x : Set.Ioo (0 : ℝ) 1 | (1 : ℝ) / ((n : ℝ) + 1) < x.1} := rfl

/-- Stratified Lowen fuzzy topology on `Set.Ioo (0 : ℝ) 1` generated by the sequence of truncated
inclusions `openUnitIntervalTrunc n` (`n : ℕ`). -/
@[expose, instance_reducible]
noncomputable def LowenSpace.openUnitIntervalTruncated : LowenSpace (Set.Ioo (0 : ℝ) 1) :=
  LowenSpace.generateFrom (Set.range openUnitIntervalTrunc)

lemma LowenSpace.openUnitIntervalTruncated_def :
    LowenSpace.openUnitIntervalTruncated =
      LowenSpace.generateFrom (Set.range openUnitIntervalTrunc) := rfl

private lemma mem_openUnitIntervalTruncated_bounds {u : Set.Ioo (0 : ℝ) 1 → unitInterval}
    (hu : u ∈ LowenSpace.openUnitIntervalTruncated) :
    ∃ c : unitInterval, ∀ x : Set.Ioo (0 : ℝ) 1,
      c ≤ u x ∧ u x ≤ c ⊔ openUnitIntervalIncl x := by
  let τT : LowenSpace (Set.Ioo (0 : ℝ) 1) :=
    { opens :=
        {w | ∃ c : unitInterval, ∀ x : Set.Ioo (0 : ℝ) 1,
          c ≤ w x ∧ w x ≤ c ⊔ openUnitIntervalIncl x}
      const_mem_opens := fun c ↦ ⟨c, fun _ ↦ ⟨le_rfl, le_sup_left⟩⟩
      inf_mem_opens := by
        rintro w₁ w₂ ⟨c₁, hw₁⟩ ⟨c₂, hw₂⟩
        refine ⟨c₁ ⊓ c₂, fun x ↦ ⟨inf_le_inf (hw₁ x).1 (hw₂ x).1, ?_⟩⟩
        change w₁ x ⊓ w₂ x ≤ _
        exact (inf_le_inf (hw₁ x).2 (hw₂ x).2).trans
          (le_of_eq (sup_inf_right c₁ c₂ (openUnitIntervalIncl x)).symm)
      sSup_mem_opens := fun {S} hS ↦ by
        choose c hc using fun w : S ↦ hS w.1 w.2
        refine ⟨⨆ w : S, c w, fun x ↦ ?_⟩
        rw [_root_.sSup_apply]
        exact ⟨iSup_mono fun w ↦ (hc w x).1,
          iSup_le fun w ↦ (hc w x).2.trans (sup_le_sup_right (le_iSup c w) _)⟩ }
  have hle : LowenSpace.openUnitIntervalTruncated ≤ τT := by
    rw [LowenSpace.openUnitIntervalTruncated_def, LowenSpace.generateFrom_le_iff]
    rintro _ ⟨n, rfl⟩
    exact ⟨0, fun x ↦ ⟨zero_le_unitInterval _, by simp [openUnitIntervalTrunc_def]⟩⟩
  exact hle hu

/-- `Set.Ioo (0 : ℝ) 1` equipped with `LowenSpace.openUnitIntervalTruncated` is Lowen fuzzy
compact. -/
theorem isLowenCompactSpace_openUnitIntervalTruncated :
    @IsLowenCompactSpace (Set.Ioo (0 : ℝ) 1) LowenSpace.openUnitIntervalTruncated := by
  let _ : LowenSpace (Set.Ioo (0 : ℝ) 1) := LowenSpace.openUnitIntervalTruncated
  refine ⟨fun {a b} _ hb0 hba {𝒰} h𝒰 ↦ ?_⟩
  have hb_real : 0 < (b : ℝ) := hb0
  have hb1_real : (b : ℝ) ≤ 1 := b.2.2
  let x₀ : Set.Ioo (0 : ℝ) 1 := ⟨(b : ℝ) / 2, by linarith, by linarith⟩
  have hx₀_lt : openUnitIntervalIncl x₀ < b :=
    Subtype.mk_lt_mk.mpr (by change (b : ℝ) / 2 < (b : ℝ); linarith)
  obtain ⟨u, hu, hux₀⟩ := lt_biSup_unitInterval_iff.mp (hba.trans_le (h𝒰 x₀))
  obtain ⟨c, hc⟩ := mem_openUnitIntervalTruncated_bounds u.isFuzzyOpen
  have hb_lt_c : b < c :=
    (lt_sup_iff.mp (hux₀.trans_le (hc x₀).2)).resolve_right fun hbx ↦ (hbx.trans hx₀_lt).false
  refine ⟨{u}, by simpa using hu, fun x ↦ ?_⟩
  rw [Finset.iSup_singleton]
  exact hb_lt_c.le.trans (hc x).1

/-- `Set.Ioo (0 : ℝ) 1` equipped with `LowenSpace.openUnitIntervalTruncated` is not strongly fuzzy
compact. -/
theorem not_isStronglyFuzzyCompactSpace_openUnitIntervalTruncated :
    ¬ @IsStronglyFuzzyCompactSpace (Set.Ioo (0 : ℝ) 1) LowenSpace.openUnitIntervalTruncated := by
  classical
  let _ : LowenSpace (Set.Ioo (0 : ℝ) 1) := LowenSpace.openUnitIntervalTruncated
  intro hS
  let g : ℕ → FuzzyOpens (Set.Ioo (0 : ℝ) 1) := fun n ↦
    ⟨openUnitIntervalTrunc n, LowenSpace.mem_generateFrom_of_mem ⟨n, rfl⟩⟩
  have hcov : ∀ x : Set.Ioo (0 : ℝ) 1, 0 < ⨆ u ∈ Set.range g, u x := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt x.2.1
    have hx_mem : x ∈ {z : Set.Ioo (0 : ℝ) 1 | (1 : ℝ) / ((n : ℝ) + 1) < z.1} := hn
    have hgx : g n x = openUnitIntervalIncl x := by
      change openUnitIntervalIncl x ⊓
        crispFuzzySet {z : Set.Ioo (0 : ℝ) 1 | (1 : ℝ) / ((n : ℝ) + 1) < z.1} x = _
      rw [crispFuzzySet_of_mem hx_mem, inf_eq_left.mpr (le_one_unitInterval _)]
    refine (openUnitIntervalIncl_pos x).trans_le ?_
    rw [← hgx]
    exact le_iSup₂ (f := fun (u : FuzzyOpens (Set.Ioo (0 : ℝ) 1)) _ ↦ u x) (g n) ⟨n, rfl⟩
  obtain ⟨𝒰₀, h𝒰₀, h₀_cov⟩ := hS.exists_finset_lt zero_lt_one hcov
  choose idx hidx using fun u : 𝒰₀ ↦ h𝒰₀ u.2
  let N : ℕ := 2 + 𝒰₀.attach.sup idx
  have h2 : 2 ≤ N := Nat.le_add_right 2 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  let xN : Set.Ioo (0 : ℝ) 1 :=
    ⟨(1 : ℝ) / (N : ℝ), div_pos zero_lt_one hN_pos, (div_lt_one hN_pos).mpr hN_gt_one⟩
  have hzero : (⨆ u ∈ 𝒰₀, u xN) = 0 := by
    refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (zero_le_unitInterval _)
    let n : ℕ := idx ⟨u, hu⟩
    have hn_le : n + 1 ≤ N := by
      have hsup : n ≤ 𝒰₀.attach.sup idx := Finset.le_sup (f := idx) (Finset.mem_attach _ ⟨u, hu⟩)
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : (1 : ℝ) / (N : ℝ) ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hn_pos (by exact_mod_cast hn_le)
    have hxN_notMem : xN ∉ {z : Set.Ioo (0 : ℝ) 1 | (1 : ℝ) / ((n : ℝ) + 1) < z.1} :=
      not_lt.mpr hdiv_le
    have hu_eq' : u = g n := (hidx ⟨u, hu⟩).symm
    have hu_eq : u xN = 0 := by
      rw [hu_eq']
      change openUnitIntervalIncl xN ⊓
        crispFuzzySet {z : Set.Ioo (0 : ℝ) 1 | (1 : ℝ) / ((n : ℝ) + 1) < z.1} xN = 0
      rw [crispFuzzySet_of_notMem hxN_notMem, inf_eq_right.mpr (zero_le_unitInterval _)]
    exact hu_eq.le
  exact (hzero ▸ h₀_cov xN).false

/-- `Set.Ioo (0 : ℝ) 1` equipped with `LowenSpace.openUnitIntervalTruncated` does not satisfy
`FT₂`. -/
theorem not_isFT2Space_openUnitIntervalTruncated :
    ¬ @IsFT2Space (Set.Ioo (0 : ℝ) 1) LowenSpace.openUnitIntervalTruncated := by
  let _ : LowenSpace (Set.Ioo (0 : ℝ) 1) := LowenSpace.openUnitIntervalTruncated
  exact fun h ↦ not_isStronglyFuzzyCompactSpace_openUnitIntervalTruncated
    ((@isStronglyFuzzyCompactSpace_iff_isLowenCompactSpace_of_isFT2Space _ _ h).mpr
      isLowenCompactSpace_openUnitIntervalTruncated)

/-- Strictness of `IsStronglyFuzzyCompactSpace → IsLowenCompactSpace`: there exists a stratified
Lowen fuzzy topology on `Set.Ioo (0 : ℝ) 1` that is Lowen fuzzy compact and not strongly fuzzy
compact. -/
theorem exists_isLowenCompactSpace_and_not_isStronglyFuzzyCompactSpace :
    ∃ τ : LowenSpace (Set.Ioo (0 : ℝ) 1),
      @IsLowenCompactSpace (Set.Ioo (0 : ℝ) 1) τ ∧
        ¬ @IsStronglyFuzzyCompactSpace (Set.Ioo (0 : ℝ) 1) τ :=
  ⟨LowenSpace.openUnitIntervalTruncated, isLowenCompactSpace_openUnitIntervalTruncated,
    not_isStronglyFuzzyCompactSpace_openUnitIntervalTruncated⟩

/-- The Lowen fuzzy Sierpiński space `LowenSierpinski` is `N`-compact. -/
instance instIsNCompactSpaceLowenSierpinski : IsNCompactSpace LowenSierpinski where
  exists_finset_alphaMinus {α} _ {𝒰} h𝒰 := by
    obtain ⟨u, hu, hq⟩ := lt_biSup_unitInterval_iff.mp (isOpenAlphaQCover_iff_iSup.mp h𝒰 0)
    obtain ⟨a, b, _, hform⟩ := isFuzzyOpen_lowenSierpinski_iff.mp u.isFuzzyOpen
    have ha : unitInterval.symm α < a := by
      simpa [hform 0, inf_of_le_left (zero_le_unitInterval b),
        sup_of_le_left (zero_le_unitInterval a)] using hq
    obtain ⟨β, hβ_gt, hβα⟩ := exists_between_unitInterval (symm_lt_iff_lt_symm.mp ha)
    have hβ0 : 0 < β := (zero_le_unitInterval (unitInterval.symm a)).trans_lt hβ_gt
    have hβa : unitInterval.symm β < a := symm_lt_iff_lt_symm.mpr hβ_gt
    refine ⟨{u}, by simpa using hu, β, hβ0, hβα, isOpenAlphaQCover_iff_iSup.mpr fun s ↦ ?_⟩
    refine (hβa.trans_le (le_trans le_sup_left (hform s).ge)).trans_le ?_
    exact le_iSup₂ (f := fun (v : FuzzyOpens LowenSierpinski) _ ↦ v s) u
      (Finset.mem_coe.mpr (Finset.mem_singleton_self u))

/-- `LowenSierpinski` is `N`-compact. -/
theorem isNCompactSpace_lowenSierpinski : IsNCompactSpace LowenSierpinski := inferInstance

/-- `LowenSierpinski` does not satisfy Wang's `FT₂` separation axiom. -/
theorem not_isFT2Space_lowenSierpinski : ¬ IsFT2Space LowenSierpinski := by
  intro hft2
  obtain ⟨u, v, hu, hv, huv⟩ :=
    (isFT2Space_iff_lt.mp hft2) (zero_ne_one : (0 : LowenSierpinski) ≠ 1)
      (zero_lt_one : (0 : unitInterval) < 1) (zero_lt_one : (0 : unitInterval) < 1)
  rw [unitInterval.symm_one] at hu hv
  obtain ⟨a, b, hab, hu_form⟩ := isFuzzyOpen_lowenSierpinski_iff.mp u.isFuzzyOpen
  have hu0 : 0 < u 0 := hu
  have hv1 : 0 < v 1 := hv
  have hu1 : 0 < u 1 := by
    rw [hu_form 0, LowenSierpinski.val_zero, inf_of_le_left (zero_le_unitInterval b),
      sup_of_le_left (zero_le_unitInterval a)] at hu0
    rw [hu_form 1, LowenSierpinski.val_one, inf_of_le_right (le_one_unitInterval b),
      sup_of_le_right hab]
    exact hu0.trans_le hab
  have hpos : 0 < (u ⊓ v) 1 := lt_inf_iff.mpr ⟨hu1, hv1⟩
  rw [huv] at hpos
  exact hpos.false

end StrictnessWitnesses

end PaperLib.Topology
