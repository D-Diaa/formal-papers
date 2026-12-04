module

public import PaperLib.AlgebraicTopology.Cobordism.CollarAmalgamation.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Basic.Finite.Sum

/-!
# Collar-Singular Locus Additivity and Cobordism Endomorphism Monoid Embeddings

This module defines the collar-singular locus $\mathrm{Sing}_H(X) \subseteq X$ of a topological
space relative to a collar cross-section $H$, proves closedness, isolated-point membership,
open-embedding invariance, and disjoint-union additivity
$\mathrm{Sing}_H(B_1 \circ B_2) \simeq \mathrm{Sing}_H(B_1) \oplus \mathrm{Sing}_H(B_2)$ under
cobordism amalgamation, deduces monoid-embedding criteria (`powersHom` injectivity) in
$\mathrm{End}_{\mathcal{C}\mathrm{ob}}(H)$, and constructs the concrete witness
`PaperLib.CollaredCobordism.boolPuncturedCobordism`. All theorems hold under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Cobordism.collarSingularSet`: points of $X$ lying in no open collar modeled on an open
  subset $U \subseteq H$.
- `PaperLib.Homeomorph.collarSingularEquiv`: restriction of a homeomorphism
  $e \colon X \xrightarrow{\sim} Y$ to a bijection $\mathrm{Sing}_H(X) \simeq \mathrm{Sing}_H(Y)$.
- `PaperLib.CollaredCobordism.collarSingularCompEquiv`: disjoint-union additivity bijection
  $\mathrm{Sing}_H(B_1) \oplus \mathrm{Sing}_H(B_2) \simeq \mathrm{Sing}_H(B_1 \circ B_2)$.
- `PaperLib.CollaredCobordism.boolPuncturedCobordism`: punctured cylinder self-cobordism over
  `Bool` with two isolated singular points.

## Main results

- `PaperLib.Cobordism.mem_collarSingularSet_iff`,
  `PaperLib.Cobordism.notMem_collarSingularSet_iff`,
  `PaperLib.Cobordism.isOpen_compl_collarSingularSet`,
  `PaperLib.Cobordism.isClosed_collarSingularSet`,
  `PaperLib.Cobordism.mem_collarSingularSet_of_isOpen_singleton`,
  `PaperLib.Cobordism.collarSingularSet_prod_openUnitInterval`,
  `PaperLib.Cobordism.collarSingularSet_id_eq_empty`,
  `PaperLib.Cobordism.mem_collarSingularSet_openEmbedding_iff`,
  `PaperLib.Cobordism.preimage_collarSingularSet_of_isOpenEmbedding`
- `PaperLib.OpenCollar.notMem_collarSingularSet_of_isOpen`,
  `PaperLib.OpenCollar.notMem_collarSingularSet`,
  `PaperLib.OpenCollar.disjoint_range_collarSingularSet`
- `PaperLib.Homeomorph.coe_collarSingularEquiv`,
  `PaperLib.Homeomorph.coe_collarSingularEquiv_symm`,
  `PaperLib.Homeomorph.collarSingularEquiv_refl`,
  `PaperLib.Homeomorph.collarSingularEquiv_symm`,
  `PaperLib.Homeomorph.collarSingularEquiv_trans`,
  `PaperLib.Homeomorph.image_collarSingularSet`
- `PaperLib.CollaredCobordismIso.natCard_collarSingularSet_eq`
- `PaperLib.CollaredCobordism.coe_collarSingularCompEquiv_inl`,
  `PaperLib.CollaredCobordism.coe_collarSingularCompEquiv_inr`,
  `PaperLib.CollaredCobordism.collarSingularCompEquiv_symm_inl`,
  `PaperLib.CollaredCobordism.collarSingularCompEquiv_symm_inr`,
  `PaperLib.CollaredCobordism.finite_collarSingularSet_comp_iff`,
  `PaperLib.CollaredCobordism.natCard_collarSingularSet_comp`,
  `PaperLib.CollaredCobordism.finite_collarSingularSet_iterComp`,
  `PaperLib.CollaredCobordism.natCard_collarSingularSet_iterComp`
- `PaperLib.CollaredCobordism.injective_powersHom_of_invariant`,
  `PaperLib.CollaredCobordism.injective_powersHom_of_collarSingularSet`,
  `PaperLib.CollaredCobordism.injective_powersHom_iterComp`
- `PaperLib.CollaredCobordism.inr_mem_collarSingularSet_boolPuncturedCobordism`,
  `PaperLib.CollaredCobordism.collarSingularSet_boolPuncturedCobordism_eq_range_inr`,
  `PaperLib.CollaredCobordism.injective_powersHom_boolPuncturedCobordism`

## References

* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ, Ch.
  2–3, §§16, 18, 22, ISBN 0-13-181629-2.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  0, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

cobordism, open collar, singular locus, pushout amalgamation, endomorphism monoid
-/

public section

namespace PaperLib

universe u v w z

namespace Cobordism

/-- Collar-singular locus $\mathrm{Sing}_H(X) \subseteq X$, consisting of points admitting no open
subset $U \subseteq H$ and open collar $c \colon U \times (0, 1) \to X$ with $x \in \mathrm{im}(c)$.
-/
def collarSingularSet (H : Type u) [TopologicalSpace H] (X : Type v) [TopologicalSpace X] :
    Set X := {x : X | ¬ ∃ U : Set H, IsOpen U ∧ ∃ c : OpenCollar U X, x ∈ Set.range c}

/-- Membership characterization for the collar-singular locus $\mathrm{Sing}_H(X)$. -/
theorem mem_collarSingularSet_iff {H : Type u} {X : Type v} [TopologicalSpace H]
    [TopologicalSpace X] {x : X} : x ∈ collarSingularSet H X ↔
      ¬ ∃ U : Set H, IsOpen U ∧ ∃ c : OpenCollar U X, x ∈ Set.range c := Iff.rfl

/-- Non-membership characterization for the collar-singular locus $\mathrm{Sing}_H(X)$. -/
theorem notMem_collarSingularSet_iff {H : Type u} {X : Type v} [TopologicalSpace H]
    [TopologicalSpace X] {x : X} : x ∉ collarSingularSet H X ↔
      ∃ U : Set H, IsOpen U ∧ ∃ c : OpenCollar U X, x ∈ Set.range c := by
  rw [mem_collarSingularSet_iff, not_not]

end Cobordism

namespace OpenCollar

/-- No point in the image of an open collar modeled on an open subset $U \subseteq H$ belongs to
`PaperLib.Cobordism.collarSingularSet`. -/
theorem notMem_collarSingularSet_of_isOpen {H : Type u} {X : Type v}
    [TopologicalSpace H] [TopologicalSpace X] {U : Set H} (hU : IsOpen U)
    (c : _root_.OpenCollar U X) {x : X} (hx : x ∈ Set.range c) :
    x ∉ Cobordism.collarSingularSet H X :=
  fun hs ↦ (Cobordism.mem_collarSingularSet_iff.mp hs) ⟨U, hU, c, hx⟩

/-- No point in the image of an open collar belongs to `PaperLib.Cobordism.collarSingularSet`. -/
theorem notMem_collarSingularSet {H : Type u} {X : Type v} [TopologicalSpace H]
    [TopologicalSpace X] (c : _root_.OpenCollar H X) {x : X} (hx : x ∈ Set.range c) :
    x ∉ Cobordism.collarSingularSet H X := by
  rcases hx with ⟨⟨h, t⟩, rfl⟩
  let e : (↥(Set.univ : Set H)) × OpenUnitInterval ≃ₜ H × OpenUnitInterval :=
    (Homeomorph.Set.univ H).prodCongr (Homeomorph.refl OpenUnitInterval)
  exact notMem_collarSingularSet_of_isOpen isOpen_univ
    ⟨c ∘ e, c.isOpenEmbedding.comp e.isOpenEmbedding⟩ ⟨(⟨h, trivial⟩, t), rfl⟩

/-- The image of an open collar is disjoint from `PaperLib.Cobordism.collarSingularSet`. -/
theorem disjoint_range_collarSingularSet {H : Type u} {X : Type v}
    [TopologicalSpace H] [TopologicalSpace X] (c : _root_.OpenCollar H X) :
    Disjoint (Set.range c) (Cobordism.collarSingularSet H X) :=
  Set.disjoint_left.mpr fun _ hx ↦ notMem_collarSingularSet c hx

end OpenCollar

namespace Cobordism

/-- The complement of `collarSingularSet H X` is open in $X$. -/
theorem isOpen_compl_collarSingularSet (H : Type u) (X : Type v)
    [TopologicalSpace H] [TopologicalSpace X] :
    IsOpen (collarSingularSet H X)ᶜ := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  rcases notMem_collarSingularSet_iff.mp hx with ⟨U, hU, c, hxc⟩
  exact ⟨Set.range c, fun _ hy ↦ OpenCollar.notMem_collarSingularSet_of_isOpen hU c hy,
    c.isOpen_range, hxc⟩

/-- The collar-singular locus $\mathrm{Sing}_H(X)$ is closed in $X$. -/
theorem isClosed_collarSingularSet (H : Type u) (X : Type v)
    [TopologicalSpace H] [TopologicalSpace X] :
    IsClosed (collarSingularSet H X) :=
  isOpen_compl_iff.mp (isOpen_compl_collarSingularSet H X)

/-- $\mathrm{Sing}_H(H \times (0, 1)) = \emptyset$. -/
@[simp, grind =]
theorem collarSingularSet_prod_openUnitInterval (H : Type u) [TopologicalSpace H] :
    collarSingularSet H (H × OpenUnitInterval) = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  exact OpenCollar.notMem_collarSingularSet (_root_.OpenCollar.id H) ⟨p, rfl⟩

/-- $\mathrm{Sing}_H(H \times (0, 1)) = \emptyset$ on the identity collared cobordism. -/
@[simp, grind =]
theorem collarSingularSet_id_eq_empty (H : Type u) [TopologicalSpace H] :
    collarSingularSet H (_root_.CollaredCobordism.id H).carrier = ∅ :=
  collarSingularSet_prod_openUnitInterval H

private lemma exists_openCollar_pullback_of_isOpenEmbedding {H : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsOpenEmbedding f) {U : Set H} (hU : IsOpen U) (c : _root_.OpenCollar U Y)
    {x : X} {u₀ : U} {t₀ : OpenUnitInterval} (hfx : c (u₀, t₀) = f x) :
    ∃ W : Set H, IsOpen W ∧ ∃ g : _root_.OpenCollar W X, x ∈ Set.range g := by
  -- Step 1: Shrink around `(u₀, t₀)` inside `c ⁻¹' Set.range f` to a product `V × B(t₀, ε)`.
  have hnhds : c ⁻¹' Set.range f ∈ nhds (u₀, t₀) :=
    (hf.isOpen_range.preimage c.continuous).mem_nhds ⟨x, hfx.symm⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨A, hA, B, hB, hAB⟩
  rcases mem_nhds_iff.mp hA with ⟨V, hVA, hVopen, hu₀V⟩
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hB
  rcases hB with ⟨B', hB', hB'sub⟩
  rcases Metric.mem_nhds_iff.mp hB' with ⟨ε, hε, hball⟩
  -- Step 2: Restrict `(0, 1)` to `(t₀ - δ, t₀ + δ) ⊆ (0, 1)` and `U` to `W := Subtype.val '' V`.
  let δ : ℝ := min (min ((t₀ : ℝ) / 2) ((1 - (t₀ : ℝ)) / 2)) (ε / 2)
  have hδ : 0 < δ :=
    lt_min (lt_min (half_pos t₀.2.1) (half_pos (sub_pos.mpr t₀.2.2))) (half_pos hε)
  let α : ℝ := (t₀ : ℝ) - δ
  let β : ℝ := (t₀ : ℝ) + δ
  have hα : 0 ≤ α := by
    have : δ ≤ (t₀ : ℝ) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp [α]; linarith [t₀.2.1]
  have hβ : β ≤ 1 := by
    have : δ ≤ (1 - (t₀ : ℝ)) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [β]; linarith [t₀.2.2]
  have hαβ : α < β := by dsimp [α, β]; linarith
  let W : Set H := Subtype.val '' V
  have hWopen : IsOpen W := hU.isOpenMap_subtype_val V hVopen
  have hWU : W ⊆ U := by rintro _ ⟨v, _, rfl⟩; exact v.2
  have hembV : Topology.IsOpenEmbedding (Set.inclusion hWU) :=
    Topology.IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
      hWopen.isOpenEmbedding_subtypeVal
  let σ := OpenUnitInterval.subintervalHomeomorph α β hα hαβ hβ
  let φ : W × OpenUnitInterval → U × OpenUnitInterval :=
    fun q ↦ (Set.inclusion hWU q.1, (σ q.2 : OpenUnitInterval))
  have hφ : Topology.IsOpenEmbedding φ :=
    hembV.prodMap (OpenUnitInterval.isOpenEmbedding_subinterval α β hα hαβ hβ)
  have hsub_rf : ∀ q : W × OpenUnitInterval, c (φ q) ∈ Set.range f := fun q ↦ by
    refine hAB ⟨?_, hB'sub (hball ?_)⟩
    · rcases q.1.2 with ⟨v, hvV, hvw⟩
      dsimp [φ]
      rw [show Set.inclusion hWU q.1 = v from Subtype.ext hvw.symm]
      exact hVA hvV
    · have ht := (σ q.2).2
      have hδe : δ ≤ ε / 2 := min_le_right _ _
      have hφ2 : ((φ q).2 : ℝ) = ((σ q.2 : OpenUnitInterval) : ℝ) := rfl
      rw [Metric.mem_ball, Real.dist_eq, abs_lt, hφ2]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Step 3: Lift `c ∘ φ : W × (0, 1) → Set.range f` back to `X` along the open embedding `f`.
  classical
  let g : W × OpenUnitInterval → X := fun q ↦ Classical.choose (hsub_rf q)
  have hfg : ∀ q, f (g q) = c (φ q) := fun q ↦ Classical.choose_spec (hsub_rf q)
  have hg_emb : Topology.IsOpenEmbedding g := by
    refine Topology.IsOpenEmbedding.of_comp g hf ?_
    rw [show f ∘ g = c ∘ φ from funext hfg]
    exact c.isOpenEmbedding.comp hφ
  let w₀ : W := ⟨u₀.1, ⟨u₀, hu₀V, rfl⟩⟩
  let t₀' : {t : OpenUnitInterval // α < (t : ℝ) ∧ (t : ℝ) < β} :=
    ⟨t₀, ⟨by dsimp [α]; linarith, by dsimp [β]; linarith⟩⟩
  let s₀ : OpenUnitInterval := σ.symm t₀'
  refine ⟨W, hWopen, ⟨g, hg_emb⟩, (w₀, s₀), hf.injective ((hfg (w₀, s₀)).trans ?_)⟩
  have hw₀ : Set.inclusion hWU w₀ = u₀ := Subtype.ext rfl
  have hs₀ : (σ s₀ : OpenUnitInterval) = t₀ := congrArg Subtype.val (σ.apply_symm_apply t₀')
  dsimp [φ]
  rw [hw₀, hs₀, hfx]

/-- Open topological embeddings preserve and reflect membership in `collarSingularSet`. -/
theorem mem_collarSingularSet_openEmbedding_iff {H : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsOpenEmbedding f) (x : X) :
    f x ∈ collarSingularSet H Y ↔ x ∈ collarSingularSet H X := by
  rw [mem_collarSingularSet_iff, mem_collarSingularSet_iff]
  refine not_congr ⟨?_, fun ⟨U, hU, c, p, hp⟩ ↦ ⟨U, hU, c.postcomp hf, p, congrArg f hp⟩⟩
  rintro ⟨U, hU, c, ⟨u₀, t₀⟩, hfx⟩
  exact exists_openCollar_pullback_of_isOpenEmbedding hf hU c hfx

/-- The preimage of `collarSingularSet H Y` under an open topological embedding $f \colon X \to Y$
equals `collarSingularSet H X`. -/
@[simp, grind =]
theorem preimage_collarSingularSet_of_isOpenEmbedding {H : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsOpenEmbedding f) :
    f ⁻¹' collarSingularSet H Y = collarSingularSet H X := by
  ext x
  exact mem_collarSingularSet_openEmbedding_iff hf x

private lemma not_isOpen_singleton_openUnitInterval (t : OpenUnitInterval) :
    ¬ IsOpen ({t} : Set OpenUnitInterval) := by
  intro hopen
  rcases Metric.isOpen_iff.mp (OpenUnitInterval.isOpenEmbedding_coe.isOpenMap {t} hopen)
      (t : ℝ) ⟨t, rfl, rfl⟩ with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) ((1 - (t : ℝ)) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr t.2.2))
  let t' : OpenUnitInterval := ⟨(t : ℝ) + δ,
    by linarith [t.2.1], by dsimp [δ]; linarith [min_le_right (ε / 2) ((1 - (t : ℝ)) / 2)]⟩
  have hmem : (t' : ℝ) ∈ Subtype.val '' ({t} : Set OpenUnitInterval) := by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, show (t' : ℝ) - (t : ℝ) = δ by ring, abs_of_pos hδ]
    linarith [min_le_left (ε / 2) ((1 - (t : ℝ)) / 2)]
  simp only [Set.image_singleton, Set.mem_singleton_iff] at hmem
  linarith [show (t' : ℝ) = (t : ℝ) + δ from rfl]

/-- Every isolated point of $X$ belongs to `collarSingularSet H X`. -/
theorem mem_collarSingularSet_of_isOpen_singleton {H : Type u} {X : Type v}
    [TopologicalSpace H] [TopologicalSpace X] {x : X} (hx : IsOpen ({x} : Set X)) :
    x ∈ collarSingularSet H X := by
  rw [mem_collarSingularSet_iff]
  rintro ⟨U, _, c, ⟨u, t⟩, hct⟩
  have hpre : IsOpen ((fun s : OpenUnitInterval ↦ c (u, s)) ⁻¹' {x}) :=
    hx.preimage (c.continuous.comp (continuous_const.prodMk continuous_id))
  have hsub : ((fun s : OpenUnitInterval ↦ c (u, s)) ⁻¹' {x}) = {t} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hs ↦ (Prod.mk.inj (c.injective (hs.trans hct.symm))).2, fun hs ↦ hs ▸ hct⟩
  rw [hsub] at hpre
  exact not_isOpen_singleton_openUnitInterval t hpre

end Cobordism

namespace Homeomorph

/-- Every homeomorphism $e \colon X \xrightarrow{\sim} Y$ restricts to a bijection
$\mathrm{Sing}_H(X) \xrightarrow{\sim} \mathrm{Sing}_H(Y)$. -/
def collarSingularEquiv (H : Type u) [TopologicalSpace H] {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cobordism.collarSingularSet H X ≃ Cobordism.collarSingularSet H Y where
  toFun x :=
    ⟨e x.1, (Cobordism.mem_collarSingularSet_openEmbedding_iff e.isOpenEmbedding x.1).mpr x.2⟩
  invFun y :=
    ⟨e.symm y.1,
      (Cobordism.mem_collarSingularSet_openEmbedding_iff e.symm.isOpenEmbedding y.1).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Forward evaluation of `PaperLib.Homeomorph.collarSingularEquiv` agrees with the underlying
homeomorphism. -/
@[simp, grind =]
theorem coe_collarSingularEquiv {H : Type u} {X : Type v} {Y : Type w} [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (x : Cobordism.collarSingularSet H X) :
    (collarSingularEquiv H e x : Y) = e x.1 := by
  unfold collarSingularEquiv
  rfl

/-- Inverse evaluation of `PaperLib.Homeomorph.collarSingularEquiv` agrees with the inverse
homeomorphism. -/
@[simp, grind =]
theorem coe_collarSingularEquiv_symm {H : Type u} {X : Type v} {Y : Type w} [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (y : Cobordism.collarSingularSet H Y) :
    ((collarSingularEquiv H e).symm y : X) = e.symm y.1 := by
  unfold collarSingularEquiv
  rfl

/-- `PaperLib.Homeomorph.collarSingularEquiv` sends the identity homeomorphism to `Equiv.refl`. -/
@[simp]
theorem collarSingularEquiv_refl (H : Type u) [TopologicalSpace H] (X : Type v)
    [TopologicalSpace X] :
    collarSingularEquiv H (_root_.Homeomorph.refl X) =
      Equiv.refl (Cobordism.collarSingularSet H X) := by
  ext x
  rfl

/-- Inverse of `PaperLib.Homeomorph.collarSingularEquiv` equals `collarSingularEquiv` of the
inverse homeomorphism. -/
theorem collarSingularEquiv_symm {H : Type u} {X : Type v} {Y : Type w} [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (collarSingularEquiv H e).symm = collarSingularEquiv H e.symm := by
  ext y
  rfl

/-- `PaperLib.Homeomorph.collarSingularEquiv` respects homeomorphism composition. -/
theorem collarSingularEquiv_trans {H : Type u} {X : Type v} {Y : Type w} {Z : Type z}
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    (collarSingularEquiv H e₁).trans (collarSingularEquiv H e₂) =
      collarSingularEquiv H (e₁.trans e₂) := by
  ext x
  rfl

/-- A homeomorphism $e \colon X \xrightarrow{\sim} Y$ maps $\mathrm{Sing}_H(X)$ onto
$\mathrm{Sing}_H(Y)$. -/
@[simp, grind =]
theorem image_collarSingularSet (H : Type u) [TopologicalSpace H] {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    e '' Cobordism.collarSingularSet H X = Cobordism.collarSingularSet H Y := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y,
    (Cobordism.mem_collarSingularSet_openEmbedding_iff e.symm.isOpenEmbedding y).mpr hy,
    e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact (Cobordism.mem_collarSingularSet_openEmbedding_iff e.isOpenEmbedding x).mpr hx

end Homeomorph

namespace CollaredCobordismIso

/-- A collar-preserving isomorphism $B_1 \xrightarrow{\sim} B_2$ preserves the cardinality of the
collar-singular locus relative to any cross-section space $H_0$. -/
theorem natCard_collarSingularSet_eq (H₀ : Type v) [TopologicalSpace H₀] {H₁ H₂ : Type u}
    [TopologicalSpace H₁] [TopologicalSpace H₂] {B₁ B₂ : _root_.CollaredCobordism H₁ H₂}
    (e : _root_.CollaredCobordismIso B₁ B₂) :
    Nat.card (Cobordism.collarSingularSet H₀ B₁.carrier) =
      Nat.card (Cobordism.collarSingularSet H₀ B₂.carrier) :=
  Nat.card_congr (Homeomorph.collarSingularEquiv H₀ e.toHomeomorph)

end CollaredCobordismIso

namespace CollaredCobordism
open CategoryTheory

/-- Disjoint-union additivity $\mathrm{Sing}_H(B_1) \oplus \mathrm{Sing}_H(B_2) \xrightarrow{\sim}
\mathrm{Sing}_H(B_1 \circ B_2)$ under cobordism amalgamation. -/
noncomputable def collarSingularCompEquiv {H : Type u} [TopologicalSpace H]
    (B₁ B₂ : _root_.CollaredCobordism H H) :
    Cobordism.collarSingularSet H B₁.carrier ⊕ Cobordism.collarSingularSet H B₂.carrier ≃
      Cobordism.collarSingularSet H (B₁.comp B₂).carrier := by
  have hi₁ := CollarAmalgamation.isOpenEmbedding_inl B₁.rightCollar B₂.leftCollar
  have hi₂ := CollarAmalgamation.isOpenEmbedding_inr B₁.rightCollar B₂.leftCollar
  let fwd : Cobordism.collarSingularSet H B₁.carrier ⊕ Cobordism.collarSingularSet H B₂.carrier →
      Cobordism.collarSingularSet H (B₁.comp B₂).carrier
    | .inl x => ⟨CollarAmalgamation.inl _ _ x.1,
        (Cobordism.mem_collarSingularSet_openEmbedding_iff hi₁ x.1).mpr x.2⟩
    | .inr y => ⟨CollarAmalgamation.inr _ _ y.1,
        (Cobordism.mem_collarSingularSet_openEmbedding_iff hi₂ y.1).mpr y.2⟩
  refine Equiv.ofBijective fwd ⟨?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rintro (x₁ | y₁) (x₂ | y₂) h
    · exact congrArg Sum.inl (Subtype.ext (CollarAmalgamation.injective_inl _ _ (Subtype.mk.inj h)))
    · rcases (CollarAmalgamation.inl_eq_inr_iff _ _).mp (Subtype.mk.inj h) with ⟨p, hp₁, _⟩
      exact False.elim (OpenCollar.notMem_collarSingularSet B₁.rightCollar ⟨p, hp₁⟩ x₁.2)
    · rcases (CollarAmalgamation.inl_eq_inr_iff _ _).mp (Subtype.mk.inj h).symm with ⟨p, hp₁, _⟩
      exact False.elim (OpenCollar.notMem_collarSingularSet B₁.rightCollar ⟨p, hp₁⟩ x₂.2)
    · exact congrArg Sum.inr (Subtype.ext (CollarAmalgamation.injective_inr _ _ (Subtype.mk.inj h)))
  · induction z using Quotient.ind with
    | _ s =>
      rcases s with x | y
      · exact ⟨.inl ⟨x, (Cobordism.mem_collarSingularSet_openEmbedding_iff hi₁ x).mp hz⟩, rfl⟩
      · exact ⟨.inr ⟨y, (Cobordism.mem_collarSingularSet_openEmbedding_iff hi₂ y).mp hz⟩, rfl⟩

/-- On the left summand, `collarSingularCompEquiv` evaluates via `CollarAmalgamation.inl`. -/
@[simp, grind =]
theorem coe_collarSingularCompEquiv_inl {H : Type u} [TopologicalSpace H]
    (B₁ B₂ : _root_.CollaredCobordism H H) (x : Cobordism.collarSingularSet H B₁.carrier) :
    (collarSingularCompEquiv B₁ B₂ (.inl x) : (B₁.comp B₂).carrier) =
      CollarAmalgamation.inl B₁.rightCollar B₂.leftCollar x.1 := by
  unfold collarSingularCompEquiv
  rfl

/-- On the right summand, `collarSingularCompEquiv` evaluates via `CollarAmalgamation.inr`. -/
@[simp, grind =]
theorem coe_collarSingularCompEquiv_inr {H : Type u} [TopologicalSpace H]
    (B₁ B₂ : _root_.CollaredCobordism H H) (y : Cobordism.collarSingularSet H B₂.carrier) :
    (collarSingularCompEquiv B₁ B₂ (.inr y) : (B₁.comp B₂).carrier) =
      CollarAmalgamation.inr B₁.rightCollar B₂.leftCollar y.1 := by
  unfold collarSingularCompEquiv
  rfl

/-- On a left-summand singular point, `(collarSingularCompEquiv B₁ B₂).symm` recovers `.inl x`. -/
@[simp]
theorem collarSingularCompEquiv_symm_inl {H : Type u} [TopologicalSpace H]
    (B₁ B₂ : _root_.CollaredCobordism H H) (x : Cobordism.collarSingularSet H B₁.carrier)
    (hx : CollarAmalgamation.inl B₁.rightCollar B₂.leftCollar x.1 ∈
      Cobordism.collarSingularSet H (B₁.comp B₂).carrier) :
    (collarSingularCompEquiv B₁ B₂).symm ⟨_, hx⟩ = .inl x :=
  (collarSingularCompEquiv B₁ B₂).symm_apply_eq.mpr (Subtype.ext rfl)

/-- On a right-summand singular point, `(collarSingularCompEquiv B₁ B₂).symm` recovers `.inr y`. -/
@[simp]
theorem collarSingularCompEquiv_symm_inr {H : Type u} [TopologicalSpace H]
    (B₁ B₂ : _root_.CollaredCobordism H H) (y : Cobordism.collarSingularSet H B₂.carrier)
    (hy : CollarAmalgamation.inr B₁.rightCollar B₂.leftCollar y.1 ∈
      Cobordism.collarSingularSet H (B₁.comp B₂).carrier) :
    (collarSingularCompEquiv B₁ B₂).symm ⟨_, hy⟩ = .inr y :=
  (collarSingularCompEquiv B₁ B₂).symm_apply_eq.mpr (Subtype.ext rfl)

/-- The collar-singular locus of $B_1 \circ B_2$ is finite if and only if both
$\mathrm{Sing}_H(B_1)$ and $\mathrm{Sing}_H(B_2)$ are finite. -/
theorem finite_collarSingularSet_comp_iff {H : Type u} [TopologicalSpace H]
    (B₁ B₂ : _root_.CollaredCobordism H H) :
    Finite (Cobordism.collarSingularSet H (B₁.comp B₂).carrier) ↔
      Finite (Cobordism.collarSingularSet H B₁.carrier) ∧
        Finite (Cobordism.collarSingularSet H B₂.carrier) := by
  rw [← Equiv.finite_iff (collarSingularCompEquiv B₁ B₂)]
  exact ⟨fun h ↦ ⟨@Finite.of_injective _ _ h Sum.inl Sum.inl_injective,
      @Finite.of_injective _ _ h Sum.inr Sum.inr_injective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Finite cardinality of `Cobordism.collarSingularSet` is additive under cobordism amalgamation.
-/
theorem natCard_collarSingularSet_comp {H : Type u} [TopologicalSpace H]
    (B₁ B₂ : _root_.CollaredCobordism H H)
    (h₁ : Finite (Cobordism.collarSingularSet H B₁.carrier))
    (h₂ : Finite (Cobordism.collarSingularSet H B₂.carrier)) :
    Nat.card (Cobordism.collarSingularSet H (B₁.comp B₂).carrier) =
      Nat.card (Cobordism.collarSingularSet H B₁.carrier) +
        Nat.card (Cobordism.collarSingularSet H B₂.carrier) := by
  have : Finite (Cobordism.collarSingularSet H B₁.carrier) := h₁
  have : Finite (Cobordism.collarSingularSet H B₂.carrier) := h₂
  rw [← Nat.card_congr (collarSingularCompEquiv B₁ B₂), Nat.card_sum]

/-- Iterated cobordism amalgamation preserves finiteness of the collar-singular locus. -/
theorem finite_collarSingularSet_iterComp {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H)
    (hfin : Finite (Cobordism.collarSingularSet H B.carrier)) (n : ℕ) :
    Finite (Cobordism.collarSingularSet H (B.iterComp n).carrier) := by
  induction n with
  | zero =>
    rw [_root_.CollaredCobordism.iterComp_zero, Cobordism.collarSingularSet_id_eq_empty]
    infer_instance
  | succ n ih =>
    have : Finite (Cobordism.collarSingularSet H (B.iterComp n).carrier) := ih
    rw [_root_.CollaredCobordism.iterComp_succ]
    exact (finite_collarSingularSet_comp_iff (B.iterComp n) B).mpr ⟨ih, hfin⟩

/-- Finite cardinality of the collar-singular locus scales linearly under iterated amalgamation:
$|\mathrm{Sing}_H(B^{\circ n})| = n \, |\mathrm{Sing}_H(B)|$. -/
theorem natCard_collarSingularSet_iterComp {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H)
    (hfin : Finite (Cobordism.collarSingularSet H B.carrier)) (n : ℕ) :
    Nat.card (Cobordism.collarSingularSet H (B.iterComp n).carrier) =
      n * Nat.card (Cobordism.collarSingularSet H B.carrier) := by
  induction n with
  | zero =>
    rw [_root_.CollaredCobordism.iterComp_zero, Cobordism.collarSingularSet_id_eq_empty]
    simp
  | succ n ih =>
    have hfin_n := finite_collarSingularSet_iterComp B hfin n
    rw [_root_.CollaredCobordism.iterComp_succ,
      natCard_collarSingularSet_comp (B.iterComp n) B hfin_n hfin, ih]
    ring

/-- Monoid-embedding criterion for an isomorphism-invariant additive functional $\mu$ with
$\mu(B) > 0$. -/
theorem injective_powersHom_of_invariant {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) (μ : _root_.CollaredCobordism H H → ℕ)
    (hiso : ∀ {B₁ B₂ : _root_.CollaredCobordism H H},
      _root_.CollaredCobordismIso B₁ B₂ → μ B₁ = μ B₂)
    (hadd : ∀ B₁ B₂ : _root_.CollaredCobordism H H, μ (B₁.comp B₂) = μ B₁ + μ B₂)
    (hpos : 0 < μ B) :
    Function.Injective (powersHom (CategoryTheory.End (CollaredCobordismCat.of H)) B.toEnd) := by
  have hid : μ (.id H) = 0 := by
    have h1 : μ (.id H) + μ B = μ B := by rw [← hadd, hiso B.idCompIso]
    omega
  have hiter : ∀ n : ℕ, μ (B.iterComp n) = n * μ B := fun n ↦ by
    induction n with
    | zero => simp [hid]
    | succ n ih => rw [_root_.CollaredCobordism.iterComp_succ, hadd, ih]; ring
  intro a b hab
  simp only [powersHom_apply, ← _root_.CollaredCobordism.toEnd_iterComp] at hab
  rcases _root_.CollaredCobordism.toEnd_eq_iff.mp hab with ⟨e⟩
  have heq : a.toAdd * μ B = b.toAdd * μ B := by
    rw [← hiter a.toAdd, ← hiter b.toAdd]
    exact hiso e
  exact Multiplicative.toAdd.injective (Nat.eq_of_mul_eq_mul_right hpos heq)

/-- Collar-singular count monoid-embedding theorem: if $\mathrm{Sing}_H(B)$ is finite and nonempty,
then `powersHom` of `[B]` is injective. -/
theorem injective_powersHom_of_collarSingularSet {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H)
    (hfin : Finite (Cobordism.collarSingularSet H B.carrier))
    (hne : (Cobordism.collarSingularSet H B.carrier).Nonempty) :
    Function.Injective (powersHom (CategoryTheory.End (CollaredCobordismCat.of H)) B.toEnd) := by
  have hk_pos : 0 < Nat.card (Cobordism.collarSingularSet H B.carrier) :=
    @Nat.card_pos _ hne.to_subtype hfin
  intro a b hab
  simp only [powersHom_apply, ← _root_.CollaredCobordism.toEnd_iterComp] at hab
  rcases _root_.CollaredCobordism.toEnd_eq_iff.mp hab with ⟨e⟩
  have hcard := CollaredCobordismIso.natCard_collarSingularSet_eq H e
  rw [natCard_collarSingularSet_iterComp B hfin a.toAdd,
    natCard_collarSingularSet_iterComp B hfin b.toAdd] at hcard
  exact Multiplicative.toAdd.injective (Nat.eq_of_mul_eq_mul_right hk_pos hcard)

/-- If $m \mapsto [B]^m$ is injective in $\mathrm{End}_{\mathcal{C}\mathrm{ob}}(H)$, so is
$m \mapsto [B^{\circ n}]^m$ for every $n > 0$. -/
theorem injective_powersHom_iterComp {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H)
    (hinj : Function.Injective
      (powersHom (CategoryTheory.End (CollaredCobordismCat.of H)) B.toEnd))
    {n : ℕ} (hn : 0 < n) : Function.Injective
      (powersHom (CategoryTheory.End (CollaredCobordismCat.of H)) (B.iterComp n).toEnd) := by
  intro a b hab
  simp only [powersHom_apply, _root_.CollaredCobordism.toEnd_iterComp, ← pow_mul] at hab
  have hmul : n * a.toAdd = n * b.toAdd :=
    Multiplicative.ofAdd.injective (hinj (by simpa using hab))
  exact Multiplicative.toAdd.injective (Nat.eq_of_mul_eq_mul_left hn hmul)

/-- Self-cobordism over `Bool` adjoining two isolated singular points to the open cylinder. -/
@[expose]
def boolPuncturedCobordism : _root_.CollaredCobordism Bool Bool where
  carrier := (Bool × OpenUnitInterval) ⊕ Bool
  leftCollar := (_root_.OpenCollar.id Bool).postcomp Topology.IsOpenEmbedding.inl
  rightCollar := (_root_.OpenCollar.id Bool).postcomp Topology.IsOpenEmbedding.inl

/-- Every isolated `Bool` summand point `.inr b` lies in
`PaperLib.Cobordism.collarSingularSet Bool`. -/
theorem inr_mem_collarSingularSet_boolPuncturedCobordism (b : Bool) :
    Sum.inr b ∈ Cobordism.collarSingularSet Bool boolPuncturedCobordism.carrier := by
  refine Cobordism.mem_collarSingularSet_of_isOpen_singleton ?_
  rw [← Set.image_singleton]
  exact Topology.IsOpenEmbedding.inr.isOpenMap {b} (isOpen_discrete {b})

/-- The collar-singular locus of `boolPuncturedCobordism` consists precisely of the right-summand
points `Set.range Sum.inr`. -/
theorem collarSingularSet_boolPuncturedCobordism_eq_range_inr :
    Cobordism.collarSingularSet Bool boolPuncturedCobordism.carrier =
      Set.range (Sum.inr : Bool → (Bool × OpenUnitInterval) ⊕ Bool) := by
  ext (p | b)
  · refine ⟨fun hp ↦ False.elim
      (OpenCollar.notMem_collarSingularSet boolPuncturedCobordism.leftCollar ⟨p, rfl⟩ hp), ?_⟩
    rintro ⟨b, h⟩
    cases h
  · exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ inr_mem_collarSingularSet_boolPuncturedCobordism b⟩

/-- `collarSingularSet` of `boolPuncturedCobordism` is finite and nonempty, so `powersHom` is
injective on `boolPuncturedCobordism.toEnd`. -/
theorem injective_powersHom_boolPuncturedCobordism :
    Function.Injective
      (powersHom (CategoryTheory.End (CollaredCobordismCat.of Bool))
        boolPuncturedCobordism.toEnd) := by
  have hfin : Finite (Cobordism.collarSingularSet Bool boolPuncturedCobordism.carrier) := by
    rw [collarSingularSet_boolPuncturedCobordism_eq_range_inr]
    exact Set.finite_range Sum.inr
  exact injective_powersHom_of_collarSingularSet boolPuncturedCobordism hfin
    ⟨Sum.inr false, inr_mem_collarSingularSet_boolPuncturedCobordism false⟩

-- Sanity and sharpness checks: `boolPuncturedCobordism` has exactly 2 singular points, whereas
-- `CollaredCobordism.id Bool` has empty singular locus and non-injective `powersHom`.
example : Nat.card (Cobordism.collarSingularSet Bool boolPuncturedCobordism.carrier) = 2 := by
  have h := collarSingularSet_boolPuncturedCobordism_eq_range_inr
  dsimp only [boolPuncturedCobordism] at h ⊢
  rw [h, Nat.card_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
    Fintype.card_bool]

example : ¬ Function.Injective
    (powersHom (CategoryTheory.End (CollaredCobordismCat.of Bool))
      (_root_.CollaredCobordism.id Bool).toEnd) := by
  intro hinj
  have h01 : powersHom (CategoryTheory.End (CollaredCobordismCat.of Bool))
      (_root_.CollaredCobordism.id Bool).toEnd (Multiplicative.ofAdd 0) =
      powersHom (CategoryTheory.End (CollaredCobordismCat.of Bool))
      (_root_.CollaredCobordism.id Bool).toEnd (Multiplicative.ofAdd 1) := by
    simp only [powersHom_apply, toAdd_ofAdd, pow_zero, pow_one]
    ext
    rfl
  have hne : (0 : ℕ) = 1 := Multiplicative.ofAdd.injective (hinj h01)
  omega

end CollaredCobordism

end PaperLib
