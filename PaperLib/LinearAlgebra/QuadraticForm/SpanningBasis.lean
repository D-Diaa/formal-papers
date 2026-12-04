module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Anisotropic Spanning and Anisotropic Bases of Quadratic Maps

Over a field `K` of characteristic not `2`, every nondegenerate quadratic form on a
finite-dimensional vector space admits an orthogonal anisotropic basis
(`QuadraticMap.Nondegenerate.exists_orthogonal_basis`). In algebraic and complex geometry,
however, one frequently encounters nonzero quadratic maps `Q : QuadraticMap K V N` that may be
degenerate, vector-valued, defined on infinite-dimensional spaces, or over fields of
characteristic `2`, and still needs a basis consisting entirely of `Q`-anisotropic vectors
(`∀ i, Q (b i) ≠ 0`).

This module establishes the characteristic-free, degeneracy-free anisotropic spanning and basis
theory for arbitrary `K`-quadratic maps `Q : QuadraticMap K V N`:

* **Collinear three-point vanishing**: if `Q v = 0` and `Q (u + a • v) = Q (u + b • v) = 0` for two
  distinct scalars `a ≠ b`, then `Q u = 0` and `polar Q u v = 0`, in all characteristics.
* **Submodule avoidance and anisotropic spanning**: over any field `K` with `3 ≤ ENat.card K` (in
  particular, every infinite field `K`), the anisotropic locus `Q.anisotropicSet = {v | Q v ≠ 0}`
  of any nonzero quadratic map `Q ≠ 0` is not contained in any proper submodule `W ≠ ⊤`, hence
  spans `V` in arbitrary dimension.
* **Anisotropic bases**: over any field `K` with `3 ≤ ENat.card K`, a `K`-quadratic map `Q` admits
  an anisotropic basis if and only if `Subsingleton V ∨ Q ≠ 0` (and in finite dimension, an
  anisotropic basis indexed by `Fin (Module.finrank K V)` if and only if
  `Module.finrank K V = 0 ∨ Q ≠ 0`).
* **Exact sharpness and nontriviality witnesses**: over `ZMod 2` (`ENat.card (ZMod 2) = 2`), the
  nonzero quadratic form `Q(x) = x 0 * x 0 + x 0 * x 1` on `Fin 2 → ZMod 2` has anisotropic locus
  `{![1, 0]}`, which neither spans `Fin 2 → ZMod 2` nor contains a basis; over `ℚ`, the degenerate
  nonzero form `Q(x) = x 0 * x 0` on `Fin 2 → ℚ` is not `Nondegenerate` yet admits the explicit
  anisotropic basis `(![1, 0], ![1, 1])`, whereas the zero form admits no anisotropic basis.

## Main declarations

* `QuadraticMap.anisotropicSet`, `QuadraticMap.IsAnisotropicBasis`: the anisotropic locus
  `{v : M | Q v ≠ 0}` and the anisotropic-basis predicate `∀ i, Q (b i) ≠ 0`.
* `QuadraticMap.eq_zero_of_apply_line_eq_zero`, `QuadraticMap.exists_smul_add_apply_ne_zero`:
  characteristic-free collinear vanishing and anisotropic line selection over fields with at least
  three elements.
* `QuadraticMap.exists_mem_anisotropicSet_notMem_submodule`,
  `QuadraticMap.span_anisotropicSet_eq_top`, `QuadraticMap.span_anisotropicSet_eq_top_iff`:
  proper-submodule avoidance and exact spanning characterization for `Q.anisotropicSet`.
* `QuadraticMap.exists_isAnisotropicBasis_of_three_le_card`,
  `QuadraticMap.exists_isAnisotropicBasis_iff_of_three_le_card`,
  `QuadraticMap.exists_anisotropic_basis_fin`, `QuadraticMap.exists_anisotropic_basis_fin_iff`,
  `QuadraticMap.exists_anisotropic_basis_fin_of_infinite`,
  `QuadraticMap.exists_anisotropic_basis_fin_iff_of_infinite`: arbitrary-dimensional and
  finite-dimensional existence and exact characterizations of anisotropic bases.
* `QuadraticMap.f2DegenerateForm`, `QuadraticMap.anisotropicSet_f2DegenerateForm`,
  `QuadraticMap.span_anisotropicSet_f2DegenerateForm_ne_top`,
  `QuadraticMap.not_exists_isAnisotropicBasis_f2DegenerateForm`: exact sharpness counterexample at
  `ENat.card K = 2`.
* `QuadraticMap.ratDegenerateForm`, `QuadraticMap.ratDegenerateAnisotropicBasis`,
  `QuadraticMap.exists_degenerate_isAnisotropicBasis_rat`,
  `QuadraticMap.exists_not_isAnisotropicBasis_rat`: `[Nontrivial]` positive (degenerate) and
  negative witnesses over `ℚ`.
-/

public section

namespace QuadraticMap

section CommSemiring

variable {R M M' N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N]

/-- The *anisotropic locus* of a quadratic map `Q : QuadraticMap R M N`, consisting of all vectors
`v : M` with `Q v ≠ 0`. -/
def anisotropicSet (Q : QuadraticMap R M N) : Set M := {v : M | Q v ≠ 0}

/-- Definitional formula for `QuadraticMap.anisotropicSet`. -/
theorem anisotropicSet_def (Q : QuadraticMap R M N) :
    Q.anisotropicSet = {v : M | Q v ≠ 0} := by rfl

@[simp, grind =]
theorem mem_anisotropicSet_iff (Q : QuadraticMap R M N) (v : M) :
    v ∈ Q.anisotropicSet ↔ Q v ≠ 0 := by rfl

/-- The zero vector never belongs to `Q.anisotropicSet`. -/
theorem zero_notMem_anisotropicSet (Q : QuadraticMap R M N) : (0 : M) ∉ Q.anisotropicSet := by
  simp [anisotropicSet]

/-- The anisotropic locus of `Q` is empty if and only if `Q = 0`. -/
theorem anisotropicSet_eq_empty_iff (Q : QuadraticMap R M N) : Q.anisotropicSet = ∅ ↔ Q = 0 := by
  constructor
  · intro h
    ext v
    by_contra hv
    have hmem : v ∈ Q.anisotropicSet := hv
    rw [h] at hmem
    exact hmem
  · rintro rfl
    ext v
    simp

/-- The anisotropic locus of `Q` is nonempty if and only if `Q ≠ 0`. -/
theorem anisotropicSet_nonempty_iff (Q : QuadraticMap R M N) :
    Q.anisotropicSet.Nonempty ↔ Q ≠ 0 := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, anisotropicSet_eq_empty_iff]

/-- Pulling back `Q` along a linear map `f` pulls back its anisotropic locus. -/
@[grind =]
theorem mem_anisotropicSet_comp_iff (Q : QuadraticMap R M' N) (f : M →ₗ[R] M') (v : M) :
    v ∈ (Q.comp f).anisotropicSet ↔ f v ∈ Q.anisotropicSet := by rfl

/-- A basis `b : Module.Basis ι R M` is *anisotropic* for `Q : QuadraticMap R M N` when every basis
vector `b i` satisfies `Q (b i) ≠ 0`. -/
def IsAnisotropicBasis {ι : Type*} (Q : QuadraticMap R M N) (b : Module.Basis ι R M) : Prop :=
  ∀ i : ι, Q (b i) ≠ 0

/-- Definitional formula for `QuadraticMap.IsAnisotropicBasis`. -/
theorem isAnisotropicBasis_def {ι : Type*} (Q : QuadraticMap R M N) (b : Module.Basis ι R M) :
    Q.IsAnisotropicBasis b ↔ ∀ i : ι, Q (b i) ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isAnisotropicBasis_iff {ι : Type*} (Q : QuadraticMap R M N) (b : Module.Basis ι R M) :
    Q.IsAnisotropicBasis b ↔ ∀ i : ι, Q (b i) ≠ 0 := Iff.rfl

/-- A basis `b` is anisotropic for `Q` if and only if its range is contained in
`Q.anisotropicSet`. -/
theorem isAnisotropicBasis_iff_range_subset {ι : Type*} (Q : QuadraticMap R M N)
    (b : Module.Basis ι R M) :
    Q.IsAnisotropicBasis b ↔ Set.range b ⊆ Q.anisotropicSet := by
  constructor
  · rintro hb _ ⟨i, rfl⟩
    exact hb i
  · intro h i
    exact h ⟨i, rfl⟩

/-- Reindexing an anisotropic basis along a bijection preserves anisotropy. -/
theorem IsAnisotropicBasis.reindex {ι ι' : Type*} {Q : QuadraticMap R M N}
    {b : Module.Basis ι R M} (hb : Q.IsAnisotropicBasis b) (e : ι ≃ ι') :
    Q.IsAnisotropicBasis (b.reindex e) := fun i ↦ by
  simpa using hb (e.symm i)

/-- Reindexing a basis preserves being anisotropic for `Q`. -/
@[grind =]
theorem isAnisotropicBasis_reindex_iff {ι ι' : Type*} (Q : QuadraticMap R M N)
    (b : Module.Basis ι R M) (e : ι ≃ ι') :
    Q.IsAnisotropicBasis (b.reindex e) ↔ Q.IsAnisotropicBasis b :=
  ⟨fun hb i ↦ by simpa using hb (e i), fun hb ↦ hb.reindex e⟩

/-- Transporting a basis along a linear equivalence `e` preserves anisotropy relative to
`Q.comp e.toLinearMap`. -/
@[grind =]
theorem isAnisotropicBasis_map_iff {ι : Type*} (Q : QuadraticMap R M' N)
    (b : Module.Basis ι R M) (e : M ≃ₗ[R] M') :
    Q.IsAnisotropicBasis (b.map e) ↔ (Q.comp e.toLinearMap).IsAnisotropicBasis b := by
  simp [IsAnisotropicBasis]

/-- If `Q` admits an anisotropic basis, then `Q.anisotropicSet` spans the whole module `M`. -/
theorem IsAnisotropicBasis.span_anisotropicSet_eq_top {ι : Type*} {Q : QuadraticMap R M N}
    {b : Module.Basis ι R M} (hb : Q.IsAnisotropicBasis b) :
    Submodule.span R Q.anisotropicSet = ⊤ := by
  rw [eq_top_iff, ← b.span_eq]
  exact Submodule.span_mono ((isAnisotropicBasis_iff_range_subset Q b).mp hb)

/-- If `Q` admits an anisotropic basis with a nonempty index type, then `Q ≠ 0`. -/
theorem IsAnisotropicBasis.ne_zero_of_nonempty {ι : Type*} [Nonempty ι] {Q : QuadraticMap R M N}
    {b : Module.Basis ι R M} (hb : Q.IsAnisotropicBasis b) : Q ≠ 0 := by
  intro hQ
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hb i (by simp [hQ])

/-- If `Q` is anisotropic and `R` is nontrivial, then every `R`-basis of `M` is an anisotropic
basis for `Q`. -/
theorem IsAnisotropicBasis.of_anisotropic [Nontrivial R] {ι : Type*} {Q : QuadraticMap R M N}
    (hQ : Q.Anisotropic) (b : Module.Basis ι R M) : Q.IsAnisotropicBasis b :=
  fun i hzero ↦ b.ne_zero i (hQ (b i) hzero)

end CommSemiring

private theorem three_le_card_of_infinite {K : Type*} [Infinite K] : 3 ≤ ENat.card K := by
  rw [ENat.card_eq_top_of_infinite]
  exact le_top

section Field

variable {K V N : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]

private theorem exists_two_ne_zero_ne_of_three_le_card (hK : 3 ≤ ENat.card K) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  obtain ⟨c, hc0, hc1⟩ := ENat.exists_ne_ne_of_three_le hK (0 : K) (1 : K)
  exact ⟨1, c, one_ne_zero, hc0, hc1.symm⟩

/-- **Collinear three-point vanishing lemma**: over any field `K` (including characteristic `2`),
if `Q v = 0` and `Q` vanishes at two distinct points `u + a • v` and `u + b • v` (`a ≠ b`) on the
affine line `u + K • v`, then `Q u = 0` and `polar Q u v = 0`. -/
theorem eq_zero_of_apply_line_eq_zero (Q : QuadraticMap K V N) {u v : V}
    {a b : K} (hab : a ≠ b) (hv : Q v = 0)
    (hau : Q (u + a • v) = 0) (hbu : Q (u + b • v) = 0) :
    Q u = 0 ∧ polar Q u v = 0 := by
  have hline : ∀ c : K, Q (u + c • v) = Q u + c • polar Q u v := fun c ↦ by
    rw [QuadraticMap.map_add Q u (c • v), QuadraticMap.map_smul, hv, smul_zero, add_zero,
      polar_smul_right]
  have ha' : Q u + a • polar Q u v = 0 := by rwa [hline] at hau
  have hb' : Q u + b • polar Q u v = 0 := by rwa [hline] at hbu
  have hsub : (b - a) • polar Q u v = 0 := by
    calc (b - a) • polar Q u v
        = (Q u + b • polar Q u v) - (Q u + a • polar Q u v) := by
            rw [sub_smul]; abel
      _ = 0 := by rw [hb', ha', sub_self]
  have hpol : polar Q u v = 0 :=
    (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hab.symm)
  have hu : Q u = 0 := by
    rwa [hpol, smul_zero, add_zero] at ha'
  exact ⟨hu, hpol⟩

/-- Over any field `K` with at least three elements, if `Q u ≠ 0` and `Q v = 0`, then there exists a
nonzero scalar `c : K` such that `Q (u + c • v) ≠ 0`. -/
theorem exists_smul_add_apply_ne_zero (Q : QuadraticMap K V N) (hK : 3 ≤ ENat.card K)
    {u v : V} (hu : Q u ≠ 0) (hv : Q v = 0) :
    ∃ c : K, c ≠ 0 ∧ Q (u + c • v) ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_ne_zero_ne_of_three_le_card hK
  by_cases hau : Q (u + a • v) = 0
  · refine ⟨b, hb, fun hbu ↦ hu (Q.eq_zero_of_apply_line_eq_zero hab hv hau hbu).1⟩
  · exact ⟨a, ha, hau⟩

/-- **Proper-submodule avoidance**: over any field `K` with `3 ≤ ENat.card K`, the anisotropic
locus `Q.anisotropicSet` of any nonzero quadratic map `Q ≠ 0` is not contained in any proper
submodule `W ≠ ⊤` of `V`. -/
theorem exists_mem_anisotropicSet_notMem_submodule (Q : QuadraticMap K V N)
    (hK : 3 ≤ ENat.card K) (hQ : Q ≠ 0) {W : Submodule K V} (hW : W ≠ ⊤) :
    ∃ v ∈ Q.anisotropicSet, v ∉ W := by
  have hexW : ∃ v : V, v ∉ W := by
    by_contra h
    push Not at h
    exact hW (Submodule.eq_top_iff'.mpr h)
  obtain ⟨v, hvW⟩ := hexW
  by_cases hvQ : Q v = 0
  · obtain ⟨u, huQ⟩ := (Q.anisotropicSet_nonempty_iff).mpr hQ
    by_cases huW : u ∈ W
    · obtain ⟨c, hc0, huc⟩ := Q.exists_smul_add_apply_ne_zero hK huQ hvQ
      refine ⟨u + c • v, huc, fun hmem ↦ hvW ?_⟩
      have hcv : c • v ∈ W := by
        simpa using W.sub_mem hmem huW
      simpa [hc0] using W.smul_mem c⁻¹ hcv
    · exact ⟨u, huQ, huW⟩
  · exact ⟨v, hvQ, hvW⟩

/-- Over an infinite field `K`, the anisotropic locus of any nonzero quadratic map `Q ≠ 0` is not
contained in any proper submodule `W ≠ ⊤` of `V`. -/
theorem exists_mem_anisotropicSet_notMem_submodule_of_infinite [Infinite K]
    (Q : QuadraticMap K V N) (hQ : Q ≠ 0) {W : Submodule K V} (hW : W ≠ ⊤) :
    ∃ v ∈ Q.anisotropicSet, v ∉ W :=
  Q.exists_mem_anisotropicSet_notMem_submodule three_le_card_of_infinite hQ hW

/-- **Anisotropic spanning theorem**: over any field `K` with `3 ≤ ENat.card K`, the anisotropic
locus `Q.anisotropicSet` of any nonzero quadratic map `Q ≠ 0` spans `V` (in arbitrary dimension,
without nondegeneracy or characteristic hypotheses). -/
theorem span_anisotropicSet_eq_top (Q : QuadraticMap K V N)
    (hK : 3 ≤ ENat.card K) (hQ : Q ≠ 0) :
    Submodule.span K Q.anisotropicSet = ⊤ := by
  by_contra hW
  obtain ⟨v, hv, hvW⟩ := Q.exists_mem_anisotropicSet_notMem_submodule hK hQ hW
  exact hvW (Submodule.subset_span hv)

/-- Over an infinite field `K`, the anisotropic locus of any nonzero quadratic map `Q ≠ 0` spans
`V`. -/
theorem span_anisotropicSet_eq_top_of_infinite [Infinite K] (Q : QuadraticMap K V N) (hQ : Q ≠ 0) :
    Submodule.span K Q.anisotropicSet = ⊤ :=
  Q.span_anisotropicSet_eq_top three_le_card_of_infinite hQ

/-- Exact characterization of anisotropic spanning over a field `K` with `3 ≤ ENat.card K`:
`Q.anisotropicSet` spans `V` if and only if `V` is subsingleton or `Q ≠ 0`. -/
theorem span_anisotropicSet_eq_top_iff (Q : QuadraticMap K V N) (hK : 3 ≤ ENat.card K) :
    Submodule.span K Q.anisotropicSet = ⊤ ↔ Subsingleton V ∨ Q ≠ 0 := by
  constructor
  · intro hspan
    rw [or_iff_not_imp_right, not_not]
    rintro rfl
    have hempty : (0 : QuadraticMap K V N).anisotropicSet = ∅ :=
      (anisotropicSet_eq_empty_iff (0 : QuadraticMap K V N)).mpr rfl
    have hbot : (⊥ : Submodule K V) = ⊤ := by
      simpa [hempty] using hspan
    exact subsingleton_iff.mpr fun x y ↦ by
      have hx : x ∈ (⊥ : Submodule K V) := hbot.symm ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule K V) := hbot.symm ▸ Submodule.mem_top
      rw [(Submodule.mem_bot K).mp hx, (Submodule.mem_bot K).mp hy]
  · rintro (hV | hQ)
    · exact Subsingleton.elim _ _
    · exact Q.span_anisotropicSet_eq_top hK hQ

/-- Exact characterization of anisotropic spanning over an infinite field `K`. -/
theorem span_anisotropicSet_eq_top_iff_of_infinite [Infinite K] (Q : QuadraticMap K V N) :
    Submodule.span K Q.anisotropicSet = ⊤ ↔ Subsingleton V ∨ Q ≠ 0 :=
  Q.span_anisotropicSet_eq_top_iff three_le_card_of_infinite

/-- Whenever `Q.anisotropicSet` spans `V` over a field `K`, `V` admits an anisotropic basis
extracted as a subset of `Q.anisotropicSet` (in arbitrary dimension). -/
theorem exists_isAnisotropicBasis_of_span_eq_top (Q : QuadraticMap K V N)
    (hspan : Submodule.span K Q.anisotropicSet = ⊤) :
    ∃ (s : Set V) (b : Module.Basis s K V), Q.IsAnisotropicBasis b := by
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K Q.anisotropicSet
  refine ⟨s, Module.Basis.mk hs_li ?_, fun x ↦ ?_⟩
  · rw [Subtype.range_coe, hs_span, hspan]
  · rw [Module.Basis.mk_apply]
    exact hs_sub x.2

/-- **Arbitrary-dimensional anisotropic basis theorem**: over any field `K` with
`3 ≤ ENat.card K`, every nonzero quadratic map `Q : QuadraticMap K V N` admits an anisotropic
basis of `V`. -/
theorem exists_isAnisotropicBasis_of_three_le_card (Q : QuadraticMap K V N)
    (hK : 3 ≤ ENat.card K) (hQ : Q ≠ 0) :
    ∃ (s : Set V) (b : Module.Basis s K V), Q.IsAnisotropicBasis b :=
  Q.exists_isAnisotropicBasis_of_span_eq_top (Q.span_anisotropicSet_eq_top hK hQ)

/-- Exact characterization of the existence of an anisotropic basis over a field `K` with
`3 ≤ ENat.card K`, in arbitrary dimension. -/
theorem exists_isAnisotropicBasis_iff_of_three_le_card (Q : QuadraticMap K V N)
    (hK : 3 ≤ ENat.card K) :
    (∃ (s : Set V) (b : Module.Basis s K V), Q.IsAnisotropicBasis b) ↔
      Subsingleton V ∨ Q ≠ 0 := by
  rw [← Q.span_anisotropicSet_eq_top_iff hK]
  exact ⟨fun ⟨_, _, hb⟩ ↦ hb.span_anisotropicSet_eq_top,
    Q.exists_isAnisotropicBasis_of_span_eq_top⟩

/-- Over an infinite field `K`, every nonzero quadratic map `Q : QuadraticMap K V N` admits an
anisotropic basis of `V` in arbitrary dimension. -/
theorem exists_isAnisotropicBasis_of_infinite [Infinite K] (Q : QuadraticMap K V N) (hQ : Q ≠ 0) :
    ∃ (s : Set V) (b : Module.Basis s K V), Q.IsAnisotropicBasis b :=
  Q.exists_isAnisotropicBasis_of_three_le_card three_le_card_of_infinite hQ

/-- **Finite-dimensional anisotropic basis theorem**: over any field `K` with `3 ≤ ENat.card K`,
every nonzero quadratic map `Q : QuadraticMap K V N` on a finite-dimensional `K`-vector space `V`
admits an anisotropic basis indexed by `Fin (Module.finrank K V)`. -/
theorem exists_anisotropic_basis_fin [FiniteDimensional K V] (Q : QuadraticMap K V N)
    (hK : 3 ≤ ENat.card K) (hQ : Q ≠ 0) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V, Q.IsAnisotropicBasis b := by
  obtain ⟨s, b, hb⟩ := Q.exists_isAnisotropicBasis_of_three_le_card hK hQ
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b
  let e : s ≃ Fin (Module.finrank K V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  exact ⟨b.reindex e, hb.reindex e⟩

/-- Exact characterization of finite-dimensional anisotropic bases over a field `K` with
`3 ≤ ENat.card K`: `V` admits an anisotropic basis indexed by `Fin (Module.finrank K V)` if and
only if `Module.finrank K V = 0 ∨ Q ≠ 0`. -/
theorem exists_anisotropic_basis_fin_iff [FiniteDimensional K V] (Q : QuadraticMap K V N)
    (hK : 3 ≤ ENat.card K) :
    (∃ b : Module.Basis (Fin (Module.finrank K V)) K V, Q.IsAnisotropicBasis b) ↔
      Module.finrank K V = 0 ∨ Q ≠ 0 := by
  constructor
  · rintro ⟨b, hb⟩
    rw [or_iff_not_imp_left]
    intro hdim
    let _ : Nonempty (Fin (Module.finrank K V)) := ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
    exact hb.ne_zero_of_nonempty
  · rintro (hdim | hQ)
    · refine ⟨Module.finBasis K V, fun i ↦ ?_⟩
      exact absurd i.isLt (by omega)
    · exact Q.exists_anisotropic_basis_fin hK hQ

/-- Over an infinite field `K`, every nonzero quadratic map `Q : QuadraticMap K V N` on a
finite-dimensional `K`-vector space `V` admits an anisotropic basis indexed by
`Fin (Module.finrank K V)`. -/
theorem exists_anisotropic_basis_fin_of_infinite [Infinite K] [FiniteDimensional K V]
    (Q : QuadraticMap K V N) (hQ : Q ≠ 0) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V, Q.IsAnisotropicBasis b :=
  Q.exists_anisotropic_basis_fin three_le_card_of_infinite hQ

/-- Exact characterization of finite-dimensional anisotropic bases over an infinite field `K`. -/
theorem exists_anisotropic_basis_fin_iff_of_infinite [Infinite K] [FiniteDimensional K V]
    (Q : QuadraticMap K V N) :
    (∃ b : Module.Basis (Fin (Module.finrank K V)) K V, Q.IsAnisotropicBasis b) ↔
      Module.finrank K V = 0 ∨ Q ≠ 0 :=
  Q.exists_anisotropic_basis_fin_iff three_le_card_of_infinite

end Field

section SharpnessAndWitnesses

/-- The nonzero quadratic form `Q(x) = x 0 * x 0 + x 0 * x 1` on `Fin 2 → ZMod 2`, witnessing the
exact sharpness of the cardinality hypothesis `3 ≤ ENat.card K` for anisotropic spanning and
anisotropic bases. -/
def f2DegenerateForm : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (0 : Fin 2) +
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2)

/-- Definitional formula for `QuadraticMap.f2DegenerateForm`. -/
theorem f2DegenerateForm_def :
    f2DegenerateForm =
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (0 : Fin 2) +
        QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2) := by rfl

@[simp, grind =]
theorem f2DegenerateForm_apply (x : Fin 2 → ZMod 2) :
    f2DegenerateForm x = x 0 * x 0 + x 0 * x 1 := by rfl

/-- `f2DegenerateForm` is nonzero, evaluating to `1` on `![1, 0]`. -/
theorem f2DegenerateForm_ne_zero : f2DegenerateForm ≠ 0 := fun h ↦ by
  have h1 := QuadraticMap.congr_fun h ![1, 0]
  simp at h1

/-- The anisotropic locus of `f2DegenerateForm` on `Fin 2 → ZMod 2` is the singleton `{![1, 0]}`. -/
theorem anisotropicSet_f2DegenerateForm :
    f2DegenerateForm.anisotropicSet = {![1, 0]} := by
  ext x
  simp only [mem_anisotropicSet_iff, f2DegenerateForm_apply, Set.mem_singleton_iff]
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hZ2 (x 0) with h0 | h0 <;> rcases hZ2 (x 1) with h1 | h1
  · constructor
    · intro hne; exfalso; exact hne (by simp [h0, h1])
    · intro hxeq; exfalso
      have h0' := congrFun hxeq 0
      simp [h0] at h0'
  · constructor
    · intro hne; exfalso; exact hne (by simp [h0, h1])
    · intro hxeq; exfalso
      have h0' := congrFun hxeq 0
      simp [h0] at h0'
  · constructor
    · intro _
      ext i
      fin_cases i <;> simp [h0, h1]
    · intro _; rw [h0, h1]; decide
  · constructor
    · intro hne; exfalso; exact hne (by rw [h0, h1]; decide)
    · intro hxeq; exfalso
      have h1' := congrFun hxeq 1
      simp [h1] at h1'

/-- Over `ZMod 2`, the anisotropic locus of `f2DegenerateForm` does not span `Fin 2 → ZMod 2`. -/
theorem span_anisotropicSet_f2DegenerateForm_ne_top :
    Submodule.span (ZMod 2) f2DegenerateForm.anisotropicSet ≠ ⊤ := by
  rw [anisotropicSet_f2DegenerateForm]
  intro htop
  have hmem : (![0, 1] : Fin 2 → ZMod 2) ∈ Submodule.span (ZMod 2) {![1, 0]} := by
    rw [htop]
    trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h1 := congrFun hc 1
  simp at h1

/-- Over `ZMod 2`, `f2DegenerateForm` is nonzero yet admits no anisotropic basis of
`Fin 2 → ZMod 2`, showing that `3 ≤ ENat.card K` is exact and sharp. -/
theorem not_exists_isAnisotropicBasis_f2DegenerateForm :
    ¬ ∃ b : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2),
      f2DegenerateForm.IsAnisotropicBasis b := by
  rintro ⟨b, hb⟩
  exact span_anisotropicSet_f2DegenerateForm_ne_top hb.span_anisotropicSet_eq_top

/-- Combined cardinality-sharpness witness at `ENat.card (ZMod 2) = 2`: `f2DegenerateForm` is
nonzero, yet its anisotropic locus fails to span `Fin 2 → ZMod 2` and no anisotropic basis
exists. -/
theorem f2DegenerateForm_sharpness :
    ENat.card (ZMod 2) = 2 ∧ f2DegenerateForm ≠ 0 ∧
      Submodule.span (ZMod 2) f2DegenerateForm.anisotropicSet ≠ ⊤ ∧
      ¬ ∃ b : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2),
        f2DegenerateForm.IsAnisotropicBasis b :=
  ⟨by simp [ENat.card_eq_coe_fintype_card], f2DegenerateForm_ne_zero,
    span_anisotropicSet_f2DegenerateForm_ne_top, not_exists_isAnisotropicBasis_f2DegenerateForm⟩

/-- The degenerate nonzero quadratic form `Q(x) = x 0 * x 0` on `Fin 2 → ℚ`, demonstrating strict
generality beyond `Nondegenerate` forms. -/
def ratDegenerateForm : QuadraticForm ℚ (Fin 2 → ℚ) :=
  QuadraticMap.proj (R := ℚ) (A := ℚ) (0 : Fin 2) (0 : Fin 2)

/-- Definitional formula for `QuadraticMap.ratDegenerateForm`. -/
theorem ratDegenerateForm_def :
    ratDegenerateForm = QuadraticMap.proj (R := ℚ) (A := ℚ) (0 : Fin 2) (0 : Fin 2) := by rfl

@[simp, grind =]
theorem ratDegenerateForm_apply (x : Fin 2 → ℚ) : ratDegenerateForm x = x 0 * x 0 := by rfl

/-- `ratDegenerateForm` is nonzero. -/
theorem ratDegenerateForm_ne_zero : ratDegenerateForm ≠ 0 := fun h ↦ by
  have h1 := QuadraticMap.congr_fun h ![1, 0]
  simp at h1

/-- `ratDegenerateForm` is not nondegenerate: `![0, 1]` is a nonzero element of its radical. -/
theorem not_nondegenerate_ratDegenerateForm : ¬ ratDegenerateForm.Nondegenerate := by
  intro hnd
  have hrad : (![0, 1] : Fin 2 → ℚ) ∈ ratDegenerateForm.radical := by
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨by simp, fun y ↦ ?_⟩
    simp [Matrix.vecHead]
  rw [hnd.radical_eq_bot, Submodule.mem_bot] at hrad
  have h1 := congrFun hrad 1
  simp at h1

private def ratShearEquiv : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![x 0 + x 1, x 1]
  map_add' x y := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.cons_val_zero]; ring
    · simp
  map_smul' c x := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, RingHom.id_apply]; ring
    · simp
  invFun y := ![y 0 - y 1, y 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

/-- Explicit anisotropic basis `(![1, 0], ![1, 1])` of `Fin 2 → ℚ` for the degenerate quadratic
form `ratDegenerateForm`. -/
noncomputable def ratDegenerateAnisotropicBasis : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) :=
  (Pi.basisFun ℚ (Fin 2)).map ratShearEquiv

/-- Coordinate formula for `QuadraticMap.ratDegenerateAnisotropicBasis`. -/
theorem ratDegenerateAnisotropicBasis_apply (i : Fin 2) :
    ratDegenerateAnisotropicBasis i = if i = 0 then ![1, 0] else ![1, 1] := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [ratDegenerateAnisotropicBasis, ratShearEquiv]

@[simp, grind =]
theorem ratDegenerateAnisotropicBasis_zero :
    ratDegenerateAnisotropicBasis 0 = ![1, 0] := by
  simp [ratDegenerateAnisotropicBasis_apply]

@[simp, grind =]
theorem ratDegenerateAnisotropicBasis_one :
    ratDegenerateAnisotropicBasis 1 = ![1, 1] := by
  simp [ratDegenerateAnisotropicBasis_apply]

/-- `ratDegenerateAnisotropicBasis` is an anisotropic basis for `ratDegenerateForm`. -/
theorem isAnisotropicBasis_ratDegenerateAnisotropicBasis :
    ratDegenerateForm.IsAnisotropicBasis ratDegenerateAnisotropicBasis := by
  intro i
  fin_cases i <;> simp

/-- `[Nontrivial]` positive witness over `ℚ`: there exist a nonzero degenerate quadratic form
`Q : QuadraticForm ℚ (Fin 2 → ℚ)` (`¬ Q.Nondegenerate`) and an explicit anisotropic basis `b`
for `Q`. -/
theorem exists_degenerate_isAnisotropicBasis_rat :
    ∃ (Q : QuadraticForm ℚ (Fin 2 → ℚ)) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      Q ≠ 0 ∧ ¬ Q.Nondegenerate ∧ Q.IsAnisotropicBasis b :=
  ⟨ratDegenerateForm, ratDegenerateAnisotropicBasis, ratDegenerateForm_ne_zero,
    not_nondegenerate_ratDegenerateForm, isAnisotropicBasis_ratDegenerateAnisotropicBasis⟩

/-- The zero quadratic form on `Fin 2 → ℚ` admits no anisotropic basis. -/
theorem not_isAnisotropicBasis_zero_rat (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)) :
    ¬ (0 : QuadraticForm ℚ (Fin 2 → ℚ)).IsAnisotropicBasis b :=
  fun hb ↦ hb 0 (by simp)

/-- `[Nontrivial]` negative witness over `ℚ`: there exist a quadratic form
`Q : QuadraticForm ℚ (Fin 2 → ℚ)` and a basis `b` of `Fin 2 → ℚ` such that
`¬ Q.IsAnisotropicBasis b`. -/
theorem exists_not_isAnisotropicBasis_rat :
    ∃ (Q : QuadraticForm ℚ (Fin 2 → ℚ)) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      ¬ Q.IsAnisotropicBasis b :=
  ⟨0, Pi.basisFun ℚ (Fin 2), not_isAnisotropicBasis_zero_rat (Pi.basisFun ℚ (Fin 2))⟩

end SharpnessAndWitnesses

end QuadraticMap
