module

public import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
public import PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Sequences

/-!
# Ultralimit Isometry Groups and Permanence Theorems

This module constructs the ultralimit isometry subgroup
$\Gamma_\omega \le (X_\omega \simeqᵢ X_\omega)$ induced by admissible sequences of isometries along
an ultrafilter $\omega$, together with (pointed) equivariant isometric equivalences and the core
structural permanence theorems for $\Gamma_\omega$: compact-open closedness, $D_0$-cocompactness,
normality of subgroups, basepoint invariance under uniform cocompactness, $\ell^2$-product
commutation, and bounded subgroup index.

## Main declarations

* `IsometryEquiv.firstCountableTopology_of_separableSpace`: `FirstCountableTopology (X ≃ᵢ Y)` when
  `X` is a separable pseudometric space.
* `Subgroup.withLpProdIsom`, `Subgroup.mem_withLpProdIsom_iff`: coordinatewise $\ell^p$-product
  isometry subgroup $\Gamma \times \Gamma' \le (\mathrm{WithLp}\, p\, (X \times X') \simeqᵢ
  \mathrm{WithLp}\, p\, (X \times X'))$.
* `Metric.IsBoundedIsomSeq`, `Metric.IsAdmissibleSeq`, `Metric.ultralimitIsom`,
  `Metric.ultralimitIsomGroup`: bounded and $\Gamma$-admissible sequences of isometries, induced
  limit isometries $g_\omega : X_\omega \simeqᵢ X_\omega$, and the ultralimit isometry subgroup
  $\Gamma_\omega$.
* `Metric.IsEquivIsometry`, `Metric.IsPointedEquivIsometry`, `Metric.IsEquivIsometry.mulEquiv`:
  (pointed) equivariant isometries identifying two subgroups via conjugation, with induced group
  isomorphism $\Gamma \simeq* \Lambda$.
* `Metric.isClosed_ultralimitIsomGroup_of_separableSpace`, `Metric.isClosed_ultralimitIsomGroup`:
  compact-open closedness of `Metric.ultralimitIsomGroup` along free ultrafilters on $\mathbb{N}$.
* `Metric.isCocompactWith_ultralimitIsomGroup`, `Metric.normal_ultralimitIsomGroup`:
  permanence of $D_0$-cocompactness and subgroup normality under ultralimits.
* `Metric.exists_isEquivIsometry_metricUltralimit_changeBasepoint`: basepoint invariance of
  $(\Gamma_\omega, X_\omega)$ under eventual $D_0$-cocompactness.
* `Metric.ultralimitProdWithLpIsometryEquiv`,
  `Metric.isPointedEquivIsometry_ultralimitProdWithLpIsometryEquiv`: pointed equivariant
  isometric commutation of ultralimits with `WithLp 2` products.
* `Metric.enatCard_quotient_ultralimitIsomGroup_le`, `Metric.relIndex_ultralimitIsomGroup_le`,
  `Metric.finite_quotient_ultralimitIsomGroup`: bounded subgroup index under ultralimits.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal Topology

/-! ### First Countability of Isometry Spaces and Product Isometry Subgroups -/

namespace IsometryEquiv

/-- If `X` is a separable pseudometric space and `Y` is a pseudometric space, then `X ≃ᵢ Y` with
the compact-open (pointwise) topology is first countable. -/
theorem firstCountableTopology_of_separableSpace {X Y : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [PseudoMetricSpace Y] : FirstCountableTopology (X ≃ᵢ Y) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : Subsingleton (X ≃ᵢ Y) := ⟨fun f g ↦ ext fun x ↦ hX.elim x⟩
    infer_instance
  · let q : ℕ → X := denseSeq X
    have hq : DenseRange q := denseRange_denseSeq X
    let res : (X ≃ᵢ Y) → (ℕ → Y) := fun f k ↦ f (q k)
    have hind : Topology.IsInducing res := by
      rw [Topology.isInducing_iff_nhds]
      intro f₀
      refine le_antisymm
        ((continuous_pi fun k ↦ continuous_id.eval continuous_const).tendsto f₀).le_comap ?_
      suffices h : Tendsto (id : (X ≃ᵢ Y) → (X ≃ᵢ Y)) (comap res (𝓝 (res f₀))) (𝓝 f₀) by
        intro s hs
        exact h hs
      rw [IsometryEquiv.tendsto_nhds_iff]
      intro z
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨k, hk⟩ : ∃ k : ℕ, dist z (q k) < ε / 3 := by
        simpa [dist_comm] using Metric.mem_closure_iff.mp (hq z) (ε / 3) (by positivity)
      have hmem : {g : ℕ → Y | dist (g k) (f₀ (q k)) < ε / 3} ∈ 𝓝 (res f₀) :=
        ((continuous_apply k).tendsto (res f₀)).eventually (Metric.ball_mem_nhds _ (by positivity))
      filter_upwards [Filter.mem_comap.mpr ⟨_, hmem, Subset.rfl⟩] with f hf
      change dist (f (q k)) (f₀ (q k)) < ε / 3 at hf
      calc dist (f z) (f₀ z)
          ≤ dist (f z) (f (q k)) + dist (f (q k)) (f₀ z) := dist_triangle _ _ _
        _ ≤ dist (f z) (f (q k)) + (dist (f (q k)) (f₀ (q k)) + dist (f₀ (q k)) (f₀ z)) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ = dist z (q k) + dist (f (q k)) (f₀ (q k)) + dist (q k) z := by
            rw [f.dist_eq, f₀.dist_eq, add_assoc]
        _ < ε := by rw [dist_comm (q k) z]; linarith
    exact hind.firstCountableTopology

end IsometryEquiv

namespace Subgroup

/-- Coordinatewise $\ell^p$-product subgroup $\Gamma \times \Gamma'$ inside
`WithLp p (X × X') ≃ᵢ WithLp p (X × X')`. -/
def withLpProdIsom (p : ℝ≥0∞) [Fact (1 ≤ p)] {X X' : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace X'] (Γ : Subgroup (X ≃ᵢ X)) (Γ' : Subgroup (X' ≃ᵢ X')) :
    Subgroup (WithLp p (X × X') ≃ᵢ WithLp p (X × X')) where
  carrier := {F | ∃ g ∈ Γ, ∃ g' ∈ Γ', F = IsometryEquiv.withLpProdCongr p g g'}
  one_mem' := ⟨1, Γ.one_mem, 1, Γ'.one_mem, by ext z; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, g₁', hg₁', rfl⟩ ⟨g₂, hg₂, g₂', hg₂', rfl⟩
    refine ⟨g₁ * g₂, Γ.mul_mem hg₁ hg₂, g₁' * g₂', Γ'.mul_mem hg₁' hg₂', ?_⟩
    ext z; rfl
  inv_mem' := by
    rintro _ ⟨g, hg, g', hg', rfl⟩
    refine ⟨g⁻¹, Γ.inv_mem hg, g'⁻¹, Γ'.inv_mem hg', ?_⟩
    ext z; rfl

@[simp, grind =]
theorem mem_withLpProdIsom_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {X X' : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace X'] {Γ : Subgroup (X ≃ᵢ X)} {Γ' : Subgroup (X' ≃ᵢ X')}
    {F : WithLp p (X × X') ≃ᵢ WithLp p (X × X')} :
    F ∈ withLpProdIsom p Γ Γ' ↔
      ∃ g ∈ Γ, ∃ g' ∈ Γ', F = IsometryEquiv.withLpProdCongr p g g' :=
  Iff.rfl

end Subgroup

/-! ### Admissible Isometry Sequences, Ultralimit Isometry Groups, and Equivariant Isometries -/

namespace Metric

section UltralimitIsomGroupDefs

variable {ι : Type*} {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)]
variable (Γ : ∀ j, Subgroup (X j ≃ᵢ X j)) (x : ∀ j, X j) (ω : Ultrafilter ι)

/-- A family of isometries `g : ∀ j, X j ≃ᵢ X j` is **$\omega$-bounded** relative to basepoints `x`
if `dist (x j) (g j (x j))` is bounded above on an $\omega$-large set. -/
def IsBoundedIsomSeq (g : ∀ j, X j ≃ᵢ X j) : Prop :=
  ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (x j) (g j (x j)) ≤ M

/-- Definitional equality for `Metric.IsBoundedIsomSeq`. -/
theorem isBoundedIsomSeq_def (g : ∀ j, X j ≃ᵢ X j) :
    IsBoundedIsomSeq x ω g = ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (x j) (g j (x j)) ≤ M :=
  rfl

@[simp, grind =]
theorem isBoundedIsomSeq_iff {g : ∀ j, X j ≃ᵢ X j} :
    IsBoundedIsomSeq x ω g ↔ ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (x j) (g j (x j)) ≤ M :=
  Iff.rfl

/-- A sequence of isometries `g : ∀ j, X j ≃ᵢ X j` is **$\Gamma$-admissible** along `ω` if
`g j ∈ Γ j` for every `j` and `g` has $\omega$-bounded basepoint displacement. -/
def IsAdmissibleSeq (g : ∀ j, X j ≃ᵢ X j) : Prop :=
  (∀ j, g j ∈ Γ j) ∧ IsBoundedIsomSeq x ω g

/-- Definitional equality for `Metric.IsAdmissibleSeq`. -/
theorem isAdmissibleSeq_def (g : ∀ j, X j ≃ᵢ X j) :
    IsAdmissibleSeq Γ x ω g = ((∀ j, g j ∈ Γ j) ∧ IsBoundedIsomSeq x ω g) :=
  rfl

@[simp, grind =]
theorem isAdmissibleSeq_iff {g : ∀ j, X j ≃ᵢ X j} :
    IsAdmissibleSeq Γ x ω g ↔
      (∀ j, g j ∈ Γ j) ∧ ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (x j) (g j (x j)) ≤ M :=
  Iff.rfl

variable {Γ x ω}

theorem IsAdmissibleSeq.isBoundedIsomSeq {g : ∀ j, X j ≃ᵢ X j} (hg : IsAdmissibleSeq Γ x ω g) :
    IsBoundedIsomSeq x ω g :=
  hg.2

theorem isBoundedIsomSeq_one : IsBoundedIsomSeq x ω (fun j ↦ (1 : X j ≃ᵢ X j)) :=
  ⟨0, Eventually.of_forall fun _ ↦ by simp⟩

theorem isBoundedIsomSeq_mul {g₁ g₂ : ∀ j, X j ≃ᵢ X j} (hg₁ : IsBoundedIsomSeq x ω g₁)
    (hg₂ : IsBoundedIsomSeq x ω g₂) :
    IsBoundedIsomSeq x ω (fun j ↦ g₁ j * g₂ j) := by
  obtain ⟨M₁, hM₁⟩ := hg₁
  obtain ⟨M₂, hM₂⟩ := hg₂
  refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with j hj₁ hj₂
  calc dist (x j) ((g₁ j * g₂ j) (x j))
      ≤ dist (x j) (g₁ j (x j)) + dist (g₁ j (x j)) (g₁ j (g₂ j (x j))) := dist_triangle _ _ _
    _ = dist (x j) (g₁ j (x j)) + dist (x j) (g₂ j (x j)) := by rw [(g₁ j).dist_eq]
    _ ≤ M₁ + M₂ := add_le_add hj₁ hj₂

theorem isBoundedIsomSeq_inv {g : ∀ j, X j ≃ᵢ X j} (hg : IsBoundedIsomSeq x ω g) :
    IsBoundedIsomSeq x ω (fun j ↦ (g j)⁻¹) := by
  obtain ⟨M, hM⟩ := hg
  refine ⟨M, ?_⟩
  filter_upwards [hM] with j hj
  have hd : dist (x j) ((g j)⁻¹ (x j)) = dist (g j (x j)) (x j) := by
    change dist (x j) ((g j).symm (x j)) = dist (g j (x j)) (x j)
    rw [← (g j).dist_eq (x j) ((g j).symm (x j)), (g j).apply_symm_apply]
  rw [hd, dist_comm]
  exact hj

theorem isAdmissibleSeq_one : IsAdmissibleSeq Γ x ω (fun j ↦ (1 : X j ≃ᵢ X j)) :=
  ⟨fun j ↦ (Γ j).one_mem, isBoundedIsomSeq_one⟩

theorem isAdmissibleSeq_mul {g₁ g₂ : ∀ j, X j ≃ᵢ X j} (hg₁ : IsAdmissibleSeq Γ x ω g₁)
    (hg₂ : IsAdmissibleSeq Γ x ω g₂) :
    IsAdmissibleSeq Γ x ω (fun j ↦ g₁ j * g₂ j) :=
  ⟨fun j ↦ (Γ j).mul_mem (hg₁.1 j) (hg₂.1 j), isBoundedIsomSeq_mul hg₁.2 hg₂.2⟩

theorem isAdmissibleSeq_inv {g : ∀ j, X j ≃ᵢ X j} (hg : IsAdmissibleSeq Γ x ω g) :
    IsAdmissibleSeq Γ x ω (fun j ↦ (g j)⁻¹) :=
  ⟨fun j ↦ (Γ j).inv_mem (hg.1 j), isBoundedIsomSeq_inv hg.2⟩

lemma isBoundedIsomSeq_apply_bdd {g : ∀ j, X j ≃ᵢ X j} (hg : IsBoundedIsomSeq x ω g)
    {y : ∀ j, X j} (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M) :
    ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (g j (y j)) (x j) ≤ M := by
  obtain ⟨M₁, hM₁⟩ := hg
  obtain ⟨M₂, hM₂⟩ := hy
  refine ⟨M₂ + M₁, ?_⟩
  filter_upwards [hM₁, hM₂] with j hj₁ hj₂
  calc dist (g j (y j)) (x j)
      ≤ dist (g j (y j)) (g j (x j)) + dist (g j (x j)) (x j) := dist_triangle _ _ _
    _ = dist (y j) (x j) + dist (x j) (g j (x j)) := by rw [(g j).dist_eq, dist_comm (g j (x j))]
    _ ≤ M₂ + M₁ := add_le_add hj₂ hj₁

/-- The limit isometry $g_\omega : X_\omega \simeqᵢ X_\omega$ induced by an $\omega$-bounded
sequence of isometries `g : ∀ j, X j ≃ᵢ X j`. -/
noncomputable def ultralimitIsom (g : ∀ j, X j ≃ᵢ X j) (hg : IsBoundedIsomSeq x ω g) :
    MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω where
  toFun := Quotient.lift (fun y ↦ ultralimitMk (fun j ↦ g j (y.1 j))
      (isBoundedIsomSeq_apply_bdd hg y.2)) fun y z hyz ↦ by
    rw [ultralimitMk_eq_iff]
    have h0 : ((ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j)) = 0 := hyz
    have hlim := tendsto_dist_ultralimitBoundedSeq y z
    rw [h0] at hlim
    refine hlim.congr fun j ↦ ((g j).dist_eq (y.1 j) (z.1 j)).symm
  invFun := Quotient.lift (fun y ↦ ultralimitMk (fun j ↦ (g j)⁻¹ (y.1 j))
      (isBoundedIsomSeq_apply_bdd (isBoundedIsomSeq_inv hg) y.2)) fun y z hyz ↦ by
    rw [ultralimitMk_eq_iff]
    have h0 : ((ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j)) = 0 := hyz
    have hlim := tendsto_dist_ultralimitBoundedSeq y z
    rw [h0] at hlim
    refine hlim.congr fun j ↦ (((g j)⁻¹).dist_eq (y.1 j) (z.1 j)).symm
  left_inv u := Quotient.inductionOn u fun y ↦ ultralimitMk_congr _ y.2
    (Eventually.of_forall fun j ↦ (g j).symm_apply_apply (y.1 j))
  right_inv u := Quotient.inductionOn u fun y ↦ ultralimitMk_congr _ y.2
    (Eventually.of_forall fun j ↦ (g j).apply_symm_apply (y.1 j))
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ Quotient.inductionOn₂ u v fun y z ↦ by
    change ((ω : Filter ι).limUnder fun j ↦ dist (g j (y.1 j)) (g j (z.1 j))) =
      (ω : Filter ι).limUnder fun j ↦ dist (y.1 j) (z.1 j)
    simp_rw [IsometryEquiv.dist_eq]

@[simp, grind =]
theorem ultralimitIsom_mk (g : ∀ j, X j ≃ᵢ X j) (hg : IsBoundedIsomSeq x ω g) (y : ∀ j, X j)
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M) :
    ultralimitIsom g hg (ultralimitMk y hy) =
      ultralimitMk (fun j ↦ g j (y j)) (isBoundedIsomSeq_apply_bdd hg hy) :=
  rfl

/-- Two $\omega$-bounded isometry sequences agree in
`MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω` whenever their pointwise distances vanish along
`ω` on every $\omega$-bounded sequence. -/
theorem ultralimitIsom_eq_of_tendsto {g₁ g₂ : ∀ j, X j ≃ᵢ X j} (hg₁ : IsBoundedIsomSeq x ω g₁)
    (hg₂ : IsBoundedIsomSeq x ω g₂)
    (h : ∀ y : ∀ j, X j, (∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M) →
      Tendsto (fun j ↦ dist (g₁ j (y j)) (g₂ j (y j))) (ω : Filter ι) (𝓝 0)) :
    ultralimitIsom g₁ hg₁ = ultralimitIsom g₂ hg₂ := by
  ext u
  refine Quotient.inductionOn u fun y ↦ ?_
  change ultralimitIsom g₁ hg₁ (ultralimitMk y.1 y.2) =
    ultralimitIsom g₂ hg₂ (ultralimitMk y.1 y.2)
  rw [ultralimitIsom_mk, ultralimitIsom_mk, ultralimitMk_eq_iff]
  exact h y.1 y.2

theorem ultralimitIsom_congr {g₁ g₂ : ∀ j, X j ≃ᵢ X j} (hg₁ : IsBoundedIsomSeq x ω g₁)
    (hg₂ : IsBoundedIsomSeq x ω g₂) (h : ∀ᶠ j in (ω : Filter ι), g₁ j = g₂ j) :
    ultralimitIsom g₁ hg₁ = ultralimitIsom g₂ hg₂ := by
  refine ultralimitIsom_eq_of_tendsto hg₁ hg₂ fun y _ ↦
    (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [h] with j hj
  simp [hj]

@[simp, grind =]
theorem ultralimitIsom_one :
    ultralimitIsom (x := x) (ω := ω) (fun j ↦ (1 : X j ≃ᵢ X j)) isBoundedIsomSeq_one = 1 := by
  ext u
  refine Quotient.inductionOn u fun y ↦ ?_
  exact ultralimitMk_congr _ y.2 (Eventually.of_forall fun _ ↦ rfl)

theorem ultralimitIsom_mul {g₁ g₂ : ∀ j, X j ≃ᵢ X j} (hg₁ : IsBoundedIsomSeq x ω g₁)
    (hg₂ : IsBoundedIsomSeq x ω g₂) :
    ultralimitIsom (fun j ↦ g₁ j * g₂ j) (isBoundedIsomSeq_mul hg₁ hg₂) =
      ultralimitIsom g₁ hg₁ * ultralimitIsom g₂ hg₂ := by
  ext u
  refine Quotient.inductionOn u fun y ↦ ?_
  exact ultralimitMk_congr _ _ (Eventually.of_forall fun _ ↦ rfl)

theorem ultralimitIsom_inv {g : ∀ j, X j ≃ᵢ X j} (hg : IsBoundedIsomSeq x ω g) :
    ultralimitIsom (fun j ↦ (g j)⁻¹) (isBoundedIsomSeq_inv hg) = (ultralimitIsom g hg)⁻¹ := by
  ext u
  refine Quotient.inductionOn u fun _ ↦ rfl

variable (Γ x ω) in
/-- The **ultralimit isometry subgroup** $\Gamma_\omega \le (X_\omega \simeqᵢ X_\omega)$ consisting
of limit isometries `ultralimitIsom g hg` arising from $\Gamma$-admissible sequences `g`. -/
def ultralimitIsomGroup : Subgroup (MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω) where
  carrier := {F | ∃ (g : ∀ j, X j ≃ᵢ X j) (hg : IsAdmissibleSeq Γ x ω g),
    F = ultralimitIsom g hg.2}
  one_mem' := ⟨fun _ ↦ 1, isAdmissibleSeq_one, ultralimitIsom_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    exact ⟨fun j ↦ g₁ j * g₂ j, isAdmissibleSeq_mul hg₁ hg₂, (ultralimitIsom_mul hg₁.2 hg₂.2).symm⟩
  inv_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨fun j ↦ (g j)⁻¹, isAdmissibleSeq_inv hg, (ultralimitIsom_inv hg.2).symm⟩

@[simp, grind =]
theorem mem_ultralimitIsomGroup_iff {F : MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω} :
    F ∈ ultralimitIsomGroup Γ x ω ↔
      ∃ (g : ∀ j, X j ≃ᵢ X j) (hg : IsAdmissibleSeq Γ x ω g), F = ultralimitIsom g hg.2 :=
  Iff.rfl

/-- Characterization of `Metric.ultralimitIsomGroup` using eventual membership `g j ∈ Γ j` along
`ω`: one may reset `g j := 1` outside the $\omega$-large set without changing `ultralimitIsom`. -/
theorem mem_ultralimitIsomGroup_iff_eventually
    {F : MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω} :
    F ∈ ultralimitIsomGroup Γ x ω ↔
      ∃ (g : ∀ j, X j ≃ᵢ X j) (hg : IsBoundedIsomSeq x ω g),
        (∀ᶠ j in (ω : Filter ι), g j ∈ Γ j) ∧ F = ultralimitIsom g hg := by
  classical
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg.2, Eventually.of_forall hg.1, rfl⟩
  · rintro ⟨g, hg, hmem, rfl⟩
    let g' : ∀ j, X j ≃ᵢ X j := fun j ↦ if g j ∈ Γ j then g j else 1
    have hcongr : ∀ᶠ j in (ω : Filter ι), g' j = g j := by
      filter_upwards [hmem] with j hj
      exact ite_eq_left hj
    have hg'_bdd : IsBoundedIsomSeq x ω g' := by
      obtain ⟨M, hM⟩ := hg
      refine ⟨max M 0, ?_⟩
      filter_upwards [hM, hcongr] with j hj heq
      rw [heq]
      exact hj.trans (le_max_left M 0)
    have hg'_adm : IsAdmissibleSeq Γ x ω g' := ⟨fun j ↦ by
      dsimp only [g']
      split_ifs with hj
      · exact hj
      · exact (Γ j).one_mem, hg'_bdd⟩
    exact ⟨g', hg'_adm, (ultralimitIsom_congr hg'_bdd hg hcongr).symm⟩

/-- Every element `F ∈ ultralimitIsomGroup Γ x ω` admits a $\Gamma$-admissible representative `g`
satisfying the uniform displacement bound
`dist (x j) (g j (x j)) ≤ dist (ultralimitBasepoint X x ω) (F (ultralimitBasepoint X x ω)) + 1`
for **all** `j : ι`. -/
theorem exists_admissible_rep_forall_dist_le
    {F : MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω} (hF : F ∈ ultralimitIsomGroup Γ x ω) :
    ∃ (g : ∀ j, X j ≃ᵢ X j) (hg : IsAdmissibleSeq Γ x ω g),
      F = ultralimitIsom g hg.2 ∧
      ∀ j : ι, dist (x j) (g j (x j)) ≤
        dist (ultralimitBasepoint X x ω) (F (ultralimitBasepoint X x ω)) + 1 := by
  classical
  obtain ⟨g₀, hg₀, rfl⟩ := hF
  set D : ℝ :=
    dist (ultralimitBasepoint X x ω) (ultralimitIsom g₀ hg₀.2 (ultralimitBasepoint X x ω))
  have hx₀ : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (x j) (x j) ≤ M :=
    ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
  have hlt : ∀ᶠ j in (ω : Filter ι), dist (x j) (g₀ j (x j)) < D + 1 :=
    (tendsto_dist_ultralimitMk x (fun j ↦ g₀ j (x j)) hx₀
      (isBoundedIsomSeq_apply_bdd hg₀.2 hx₀)).eventually
      (gt_mem_nhds (lt_add_of_pos_right D one_pos))
  let g : ∀ j, X j ≃ᵢ X j := fun j ↦ if dist (x j) (g₀ j (x j)) ≤ D + 1 then g₀ j else 1
  have hall : ∀ j : ι, dist (x j) (g j (x j)) ≤ D + 1 := fun j ↦ by
    dsimp only [g]
    split_ifs with hj
    · exact hj
    · change dist (x j) (x j) ≤ D + 1
      rw [dist_self]
      linarith [dist_nonneg (x := ultralimitBasepoint X x ω)
        (y := ultralimitIsom g₀ hg₀.2 (ultralimitBasepoint X x ω))]
  have hg_adm : IsAdmissibleSeq Γ x ω g := ⟨fun j ↦ by
    dsimp only [g]
    split_ifs
    · exact hg₀.1 j
    · exact (Γ j).one_mem, ⟨D + 1, Eventually.of_forall hall⟩⟩
  refine ⟨g, hg_adm, (ultralimitIsom_congr hg_adm.2 hg₀.2 ?_).symm, hall⟩
  filter_upwards [hlt] with j hj
  exact ite_eq_left hj.le

end UltralimitIsomGroupDefs

section EquivIsometry

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- An isometric equivalence `F : X ≃ᵢ Y` is an **equivariant isometry** from `(Γ, X)` to `(Λ, Y)`
if conjugation by `F` maps `Γ` bijectively onto `Λ`. -/
def IsEquivIsometry (Γ : Subgroup (X ≃ᵢ X)) (Λ : Subgroup (Y ≃ᵢ Y)) (F : X ≃ᵢ Y) : Prop :=
  ∀ g : X ≃ᵢ X, IsometryEquiv.conjMulEquiv F g ∈ Λ ↔ g ∈ Γ

/-- Definitional equality for `Metric.IsEquivIsometry`. -/
theorem isEquivIsometry_def (Γ : Subgroup (X ≃ᵢ X)) (Λ : Subgroup (Y ≃ᵢ Y)) (F : X ≃ᵢ Y) :
    IsEquivIsometry Γ Λ F = ∀ g : X ≃ᵢ X, IsometryEquiv.conjMulEquiv F g ∈ Λ ↔ g ∈ Γ :=
  rfl

@[simp, grind =]
theorem isEquivIsometry_iff {Γ : Subgroup (X ≃ᵢ X)} {Λ : Subgroup (Y ≃ᵢ Y)} {F : X ≃ᵢ Y} :
    IsEquivIsometry Γ Λ F ↔ ∀ g : X ≃ᵢ X, IsometryEquiv.conjMulEquiv F g ∈ Λ ↔ g ∈ Γ :=
  Iff.rfl

/-- A **pointed equivariant isometry** between `(Γ, X, x)` and `(Λ, Y, y)` is an equivariant
isometry `F : X ≃ᵢ Y` sending `x` to `y`. -/
def IsPointedEquivIsometry (Γ : Subgroup (X ≃ᵢ X)) (x : X) (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y)
    (F : X ≃ᵢ Y) : Prop :=
  F x = y ∧ IsEquivIsometry Γ Λ F

/-- Definitional equality for `Metric.IsPointedEquivIsometry`. -/
theorem isPointedEquivIsometry_def (Γ : Subgroup (X ≃ᵢ X)) (x : X) (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y)
    (F : X ≃ᵢ Y) :
    IsPointedEquivIsometry Γ x Λ y F = (F x = y ∧ IsEquivIsometry Γ Λ F) :=
  rfl

@[simp, grind =]
theorem isPointedEquivIsometry_iff {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y}
    {F : X ≃ᵢ Y} :
    IsPointedEquivIsometry Γ x Λ y F ↔ F x = y ∧ IsEquivIsometry Γ Λ F :=
  Iff.rfl

theorem IsEquivIsometry.refl (Γ : Subgroup (X ≃ᵢ X)) :
    IsEquivIsometry Γ Γ (IsometryEquiv.refl X) := by
  intro g
  have heq : IsometryEquiv.conjMulEquiv (IsometryEquiv.refl X) g = g := by ext z; rfl
  rw [heq]

theorem IsEquivIsometry.symm {Γ : Subgroup (X ≃ᵢ X)} {Λ : Subgroup (Y ≃ᵢ Y)} {F : X ≃ᵢ Y}
    (hF : IsEquivIsometry Γ Λ F) : IsEquivIsometry Λ Γ F.symm := by
  intro h
  have h1 := hF (IsometryEquiv.conjMulEquiv F.symm h)
  have h2 : IsometryEquiv.conjMulEquiv F (IsometryEquiv.conjMulEquiv F.symm h) = h := by
    ext z; simp
  rw [h2] at h1
  exact h1.symm

theorem IsEquivIsometry.trans {Γ : Subgroup (X ≃ᵢ X)} {Λ : Subgroup (Y ≃ᵢ Y)}
    {Ξ : Subgroup (Z ≃ᵢ Z)} {F₁ : X ≃ᵢ Y} {F₂ : Y ≃ᵢ Z} (h₁ : IsEquivIsometry Γ Λ F₁)
    (h₂ : IsEquivIsometry Λ Ξ F₂) : IsEquivIsometry Γ Ξ (F₁.trans F₂) := by
  intro g
  have hcomp : IsometryEquiv.conjMulEquiv (F₁.trans F₂) g =
      IsometryEquiv.conjMulEquiv F₂ (IsometryEquiv.conjMulEquiv F₁ g) := by
    ext z; rfl
  rw [hcomp, h₂, h₁]

theorem IsPointedEquivIsometry.refl (Γ : Subgroup (X ≃ᵢ X)) (x : X) :
    IsPointedEquivIsometry Γ x Γ x (IsometryEquiv.refl X) :=
  ⟨rfl, IsEquivIsometry.refl Γ⟩

theorem IsPointedEquivIsometry.symm {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y}
    {F : X ≃ᵢ Y} (hF : IsPointedEquivIsometry Γ x Λ y F) :
    IsPointedEquivIsometry Λ y Γ x F.symm :=
  ⟨by rw [← hF.1, F.symm_apply_apply], hF.2.symm⟩

theorem IsPointedEquivIsometry.trans {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)}
    {y : Y} {Ξ : Subgroup (Z ≃ᵢ Z)} {z : Z} {F₁ : X ≃ᵢ Y} {F₂ : Y ≃ᵢ Z}
    (h₁ : IsPointedEquivIsometry Γ x Λ y F₁) (h₂ : IsPointedEquivIsometry Λ y Ξ z F₂) :
    IsPointedEquivIsometry Γ x Ξ z (F₁.trans F₂) :=
  ⟨by simp [h₁.1, h₂.1], h₁.2.trans h₂.2⟩

/-- The canonical group isomorphism $\Gamma \simeq* \Lambda$ induced by an equivariant isometry `F`.
-/
def IsEquivIsometry.mulEquiv {Γ : Subgroup (X ≃ᵢ X)} {Λ : Subgroup (Y ≃ᵢ Y)} {F : X ≃ᵢ Y}
    (hF : IsEquivIsometry Γ Λ F) : Γ ≃* Λ where
  toFun g := ⟨IsometryEquiv.conjMulEquiv F g.1, (hF g.1).mpr g.2⟩
  invFun h := ⟨IsometryEquiv.conjMulEquiv F.symm h.1, (hF.symm h.1).mpr h.2⟩
  left_inv g := Subtype.ext (by ext z; simp)
  right_inv h := Subtype.ext (by ext z; simp)
  map_mul' g₁ g₂ := Subtype.ext (map_mul (IsometryEquiv.conjMulEquiv F) g₁.1 g₂.1)

@[grind =]
theorem IsEquivIsometry.mulEquiv_apply_smul {Γ : Subgroup (X ≃ᵢ X)} {Λ : Subgroup (Y ≃ᵢ Y)}
    {F : X ≃ᵢ Y} (hF : IsEquivIsometry Γ Λ F) (g : Γ) (z : X) :
    hF.mulEquiv g • F z = F (g • z) := by
  change F (g.1 (F.symm (F z))) = F (g.1 z)
  rw [F.symm_apply_apply]

end EquivIsometry

/-! ### Closedness, Cocompactness, Normality, Basepoint Invariance, Products, and Index -/

section UltralimitIsomPermanence

/-- Along any free ultrafilter `ω` on `ℕ`, if `MetricUltralimit X x ω` is separable, then
`Metric.ultralimitIsomGroup Γ x ω` is closed in the compact-open topology on
`MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω`. -/
theorem isClosed_ultralimitIsomGroup_of_separableSpace {X : ℕ → Type*}
    [∀ j, PseudoMetricSpace (X j)] (Γ : ∀ j, Subgroup (X j ≃ᵢ X j)) (x : ∀ j, X j)
    {ω : Ultrafilter ℕ} (hω : ω.IsFree) [SeparableSpace (MetricUltralimit X x ω)] :
    IsClosed (ultralimitIsomGroup Γ x ω :
      Set (MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω)) := by
  classical
  have : FirstCountableTopology (MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω) :=
    IsometryEquiv.firstCountableTopology_of_separableSpace
  rw [← isSeqClosed_iff_isClosed]
  intro u F hu hF_lim
  let qSeq : ℕ → MetricUltralimit X x ω := fun k ↦
    match k with
    | 0 => ultralimitBasepoint X x ω
    | k + 1 => denseSeq (MetricUltralimit X x ω) k
  have hq0 : qSeq 0 = ultralimitBasepoint X x ω := rfl
  have hq_dense : DenseRange qSeq := by
    intro z
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨w, ⟨k, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp
      (denseRange_denseSeq (MetricUltralimit X x ω) z) ε hε
    exact ⟨qSeq (k + 1), ⟨k + 1, rfl⟩, hzw⟩
  choose y hy hy_eq hy_bdd using fun k ↦
    exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) (qSeq k)
  choose z hz hz_eq _ using fun k ↦
    exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) (F (qSeq k))
  choose g hg hu_eq _ using fun n ↦ exists_admissible_rep_forall_dist_le (hu n)
  have hpt_lim : ∀ k : ℕ, Tendsto (fun n ↦ u n (qSeq k)) atTop (𝓝 (F (qSeq k))) := fun k ↦
    (IsometryEquiv.tendsto_nhds_iff.mp hF_lim) (qSeq k)
  let N : ℕ → ℕ := fun m ↦
    let h_ev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (m + 1),
        dist (u n (qSeq k)) (F (qSeq k)) < 1 / (2 * ((m : ℝ) + 1)) :=
      (Finset.range (m + 1)).finite_toSet.eventually_all.mpr fun k _ ↦
        (Metric.tendsto_nhds.mp (hpt_lim k)) _ (by positivity)
    (eventually_atTop.mp h_ev).choose
  have hN_dist : ∀ m : ℕ, ∀ k ≤ m,
      dist (u (N m) (qSeq k)) (F (qSeq k)) < 1 / (2 * ((m : ℝ) + 1)) := fun m k hk ↦
    let h_ev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (m + 1),
        dist (u n (qSeq k)) (F (qSeq k)) < 1 / (2 * ((m : ℝ) + 1)) :=
      (Finset.range (m + 1)).finite_toSet.eventually_all.mpr fun k _ ↦
        (Metric.tendsto_nhds.mp (hpt_lim k)) _ (by positivity)
    (eventually_atTop.mp h_ev).choose_spec (N m) le_rfl k (Finset.mem_range.mpr (by omega))
  let A : ℕ → Set ℕ := fun m ↦
    {j : ℕ | m ≤ j ∧ ∀ k ∈ Finset.range (m + 1),
      dist (g (N m) j (y k j)) (z k j) < 1 / ((m : ℝ) + 1)}
  have hA_mem : ∀ m : ℕ, A m ∈ (ω : Filter ℕ) := fun m ↦ by
    have hge : {j : ℕ | m ≤ j} ∈ (ω : Filter ℕ) := hω.le_atTop (eventually_ge_atTop m)
    have hall : ∀ᶠ j in (ω : Filter ℕ), ∀ k ∈ Finset.range (m + 1),
        dist (g (N m) j (y k j)) (z k j) < 1 / ((m : ℝ) + 1) := by
      refine (Finset.range (m + 1)).finite_toSet.eventually_all.mpr fun k hk ↦ ?_
      have hk_le : k ≤ m := by have := Finset.mem_range.mp hk; omega
      have hlim_d := tendsto_dist_ultralimitMk (fun j ↦ g (N m) j (y k j)) (z k)
        (isBoundedIsomSeq_apply_bdd (hg (N m)).2 (hy k)) (hz k)
      have heq_lim : dist (ultralimitMk (fun j ↦ g (N m) j (y k j))
          (isBoundedIsomSeq_apply_bdd (hg (N m)).2 (hy k))) (ultralimitMk (z k) (hz k)) =
          dist (u (N m) (qSeq k)) (F (qSeq k)) := by
        rw [← ultralimitIsom_mk (g (N m)) (hg (N m)).2 (y k) (hy k), hy_eq k, hz_eq k,
          ← hu_eq (N m)]
      rw [heq_lim] at hlim_d
      have hlt_lim : dist (u (N m) (qSeq k)) (F (qSeq k)) < 1 / ((m : ℝ) + 1) :=
        (hN_dist m k hk_le).trans (by
          have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          exact div_lt_div_of_pos_left one_pos this (by linarith))
      exact hlim_d.eventually (gt_mem_nhds hlt_lim)
    filter_upwards [hge, hall] with j hj₁ hj₂
    exact ⟨hj₁, hj₂⟩
  let S : ℕ → Finset ℕ := fun j ↦ (Finset.range (j + 1)).filter (fun m ↦ j ∈ A m)
  have hS_ne : ∀ {j : ℕ}, j ∈ A 0 → (S j).Nonempty := fun {j} hj ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩⟩
  let mIdx : ℕ → ℕ := fun j ↦ if hj : j ∈ A 0 then (S j).max' (hS_ne hj) else 0
  have hmIdx_mem : ∀ {j : ℕ}, j ∈ A 0 → j ∈ A (mIdx j) := fun {j} hj ↦ by
    have hmax := Finset.max'_mem (S j) (hS_ne hj)
    simpa only [mIdx, dite_eq_left hj] using (Finset.mem_filter.mp hmax).2
  have hmIdx_ge : ∀ {M j : ℕ}, j ∈ A M → j ∈ A 0 → M ≤ mIdx j := fun {M j} hjM hj0 ↦ by
    have hmem : M ∈ S j :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hjM.1; omega), hjM⟩
    simpa only [mIdx, dite_eq_left hj0] using Finset.le_max' (S j) M hmem
  let gDiag : ∀ j, X j ≃ᵢ X j := fun j ↦ g (N (mIdx j)) j
  have hgDiag_mem : ∀ j : ℕ, gDiag j ∈ Γ j := fun j ↦ (hg (N (mIdx j))).1 j
  have hy0_dist : Tendsto (fun j ↦ dist (y 0 j) (x j)) (ω : Filter ℕ) (𝓝 0) :=
    (ultralimitMk_eq_iff (y 0) x (hy 0) ⟨0, Eventually.of_forall fun _ ↦ by simp⟩).mp
      ((hy_eq 0).trans hq0)
  obtain ⟨Mz0, hMz0⟩ := hz 0
  have hgDiag_bdd : IsBoundedIsomSeq x ω gDiag := by
    refine ⟨Mz0 + 2, ?_⟩
    filter_upwards [hA_mem 0, hMz0, hy0_dist.eventually (gt_mem_nhds one_pos)] with j hj0 hjz hjy
    have hjm : j ∈ A (mIdx j) := hmIdx_mem hj0
    have hd_yz : dist (gDiag j (y 0 j)) (z 0 j) < 1 / ((mIdx j : ℝ) + 1) :=
      hjm.2 0 (Finset.mem_range.mpr (Nat.succ_pos _))
    have h1_le : 1 / ((mIdx j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    change dist (y 0 j) (x j) < 1 at hjy
    calc dist (x j) (gDiag j (x j))
        ≤ dist (x j) (z 0 j) + dist (z 0 j) (gDiag j (x j)) := dist_triangle _ _ _
      _ ≤ dist (z 0 j) (x j) +
            (dist (z 0 j) (gDiag j (y 0 j)) + dist (gDiag j (y 0 j)) (gDiag j (x j))) := by
          rw [dist_comm (x j) (z 0 j)]
          exact add_le_add le_rfl (dist_triangle _ _ _)
      _ = dist (z 0 j) (x j) + dist (gDiag j (y 0 j)) (z 0 j) + dist (y 0 j) (x j) := by
          rw [dist_comm (z 0 j) (gDiag j (y 0 j)), (gDiag j).dist_eq, add_assoc]
      _ ≤ Mz0 + 2 := by linarith
  have hagree_q : ∀ k : ℕ, ultralimitIsom gDiag hgDiag_bdd (qSeq k) = F (qSeq k) := fun k ↦ by
    rw [← hz_eq k]
    nth_rw 1 [← hy_eq k]
    rw [ultralimitIsom_mk, ultralimitMk_eq_iff, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / δ) k)
    have hk_le : k ≤ M := by
      have : (k : ℝ) < M := (le_max_right (1 / δ) k).trans_lt hM
      exact_mod_cast this.le
    filter_upwards [hA_mem 0, hA_mem M] with j hj0 hjM
    have hle_m : M ≤ mIdx j := hmIdx_ge hjM hj0
    have hjm : j ∈ A (mIdx j) := hmIdx_mem hj0
    have hd_lt : dist (gDiag j (y k j)) (z k j) < 1 / ((mIdx j : ℝ) + 1) :=
      hjm.2 k (Finset.mem_range.mpr (by omega))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hgt : 1 / δ < (mIdx j : ℝ) + 1 := by
      have h1 : 1 / δ < (M : ℝ) := (le_max_left (1 / δ) k).trans_lt hM
      have h2 : (M : ℝ) ≤ mIdx j := Nat.cast_le.mpr hle_m
      linarith
    have hpos : (0 : ℝ) < (mIdx j : ℝ) + 1 := by positivity
    exact hd_lt.trans ((div_lt_iff₀ hpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hgt))
  have hF_eq : F = ultralimitIsom gDiag hgDiag_bdd := by
    ext w
    have hcont₁ : Continuous (F : MetricUltralimit X x ω → MetricUltralimit X x ω) := F.continuous
    have hcont₂ : Continuous (ultralimitIsom gDiag hgDiag_bdd :
        MetricUltralimit X x ω → MetricUltralimit X x ω) :=
      (ultralimitIsom gDiag hgDiag_bdd).continuous
    exact congr_fun (hq_dense.equalizer hcont₁ hcont₂ (funext fun k ↦ (hagree_q k).symm)) w
  exact ⟨gDiag, ⟨hgDiag_mem, hgDiag_bdd⟩, hF_eq⟩

/-- Along any free ultrafilter `ω` on `ℕ`, if `MetricUltralimit X x ω` is a proper metric space,
then `Metric.ultralimitIsomGroup Γ x ω` is closed in the compact-open topology. -/
theorem isClosed_ultralimitIsomGroup {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)]
    (Γ : ∀ j, Subgroup (X j ≃ᵢ X j)) (x : ∀ j, X j) {ω : Ultrafilter ℕ} (hω : ω.IsFree)
    [ProperSpace (MetricUltralimit X x ω)] :
    IsClosed (ultralimitIsomGroup Γ x ω :
      Set (MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x ω)) :=
  isClosed_ultralimitIsomGroup_of_separableSpace Γ x hω

/-- Permanence of $D_0$-cocompactness under ultralimits: if
`MulAction.IsCocompactWith D₀ (Γ j) (X j)` holds eventually along `ω`, then
`MulAction.IsCocompactWith D₀ (ultralimitIsomGroup Γ x ω) (MetricUltralimit X x ω)`. -/
theorem isCocompactWith_ultralimitIsomGroup {ι : Type*} {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} {x : ∀ j, X j}
    {ω : Ultrafilter ι} {D₀ : ℝ}
    (hcoc : ∀ᶠ j in (ω : Filter ι), MulAction.IsCocompactWith D₀ (Γ j) (X j)) :
    MulAction.IsCocompactWith D₀ (ultralimitIsomGroup Γ x ω) (MetricUltralimit X x ω) := by
  classical
  intro u v
  obtain ⟨y, hy, rfl, hy_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) u
  obtain ⟨z, hz, rfl, hz_bdd⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) v
  let S : Set ι := {j : ι | MulAction.IsCocompactWith D₀ (Γ j) (X j)}
  have hS : S ∈ (ω : Filter ι) := hcoc
  have hex : ∀ j : ι, ∃ g : X j ≃ᵢ X j, g ∈ Γ j ∧ (j ∈ S → dist (g (y j)) (z j) ≤ D₀) :=
      fun j ↦ by
    by_cases hj : j ∈ S
    · obtain ⟨γ, hγ⟩ := hj (y j) (z j)
      exact ⟨γ.1, γ.2, fun _ ↦ hγ⟩
    · exact ⟨1, (Γ j).one_mem, fun h ↦ False.elim (hj h)⟩
  choose g hg_mem hg_dist using hex
  set My : ℝ := dist (ultralimitMk y hy) (ultralimitBasepoint X x ω) + 1
  set Mz : ℝ := dist (ultralimitMk z hz) (ultralimitBasepoint X x ω) + 1
  have hg_bdd : IsBoundedIsomSeq x ω g := by
    refine ⟨My + D₀ + Mz, ?_⟩
    filter_upwards [hS] with j hj
    calc dist (x j) (g j (x j))
        ≤ dist (x j) (z j) + dist (z j) (g j (x j)) := dist_triangle _ _ _
      _ ≤ dist (z j) (x j) + (dist (z j) (g j (y j)) + dist (g j (y j)) (g j (x j))) := by
          rw [dist_comm (x j) (z j)]
          exact add_le_add le_rfl (dist_triangle _ _ _)
      _ = dist (z j) (x j) + dist (g j (y j)) (z j) + dist (y j) (x j) := by
          rw [dist_comm (z j) (g j (y j)), (g j).dist_eq, add_assoc]
      _ ≤ My + D₀ + Mz := by linarith [hy_bdd j, hz_bdd j, hg_dist j hj]
  refine ⟨⟨ultralimitIsom g hg_bdd, g, ⟨hg_mem, hg_bdd⟩, rfl⟩, ?_⟩
  change dist (ultralimitIsom g hg_bdd (ultralimitMk y hy)) (ultralimitMk z hz) ≤ D₀
  rw [ultralimitIsom_mk]
  exact dist_ultralimitMk_le_of_eventually _ hz
    (by filter_upwards [hS] with j hj; exact hg_dist j hj)

/-- Monotonicity of `Metric.ultralimitIsomGroup` with respect to eventual subgroup inclusion. -/
theorem ultralimitIsomGroup_mono {ι : Type*} {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)]
    {H Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} {x : ∀ j, X j} {ω : Ultrafilter ι}
    (hle : ∀ᶠ j in (ω : Filter ι), H j ≤ Γ j) :
    ultralimitIsomGroup H x ω ≤ ultralimitIsomGroup Γ x ω := by
  intro F hF
  obtain ⟨g, hg, rfl⟩ := hF
  refine mem_ultralimitIsomGroup_iff_eventually.mpr ⟨g, hg.2, ?_, rfl⟩
  filter_upwards [hle] with j hj
  exact hj (hg.1 j)

/-- Permanence of normal subgroups under ultralimits: if `H j ≤ Γ j` and `(H j).subgroupOf (Γ j)` is
normal in `Γ j` eventually along `ω`, then
`(ultralimitIsomGroup H x ω).subgroupOf (ultralimitIsomGroup Γ x ω)` is normal in
`ultralimitIsomGroup Γ x ω`. -/
theorem normal_ultralimitIsomGroup {ι : Type*} {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)]
    {H Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} {x : ∀ j, X j} {ω : Ultrafilter ι}
    (hnorm : ∀ᶠ j in (ω : Filter ι), H j ≤ Γ j ∧ ((H j).subgroupOf (Γ j)).Normal) :
    ((ultralimitIsomGroup H x ω).subgroupOf (ultralimitIsomGroup Γ x ω)).Normal where
  conj_mem := by
    rintro ⟨F, hF_mem⟩ hF_in ⟨G, hG_mem⟩
    change G * F * G⁻¹ ∈ ultralimitIsomGroup H x ω
    obtain ⟨h, hh, rfl⟩ := hF_in
    obtain ⟨g, hg, rfl⟩ := hG_mem
    have hconj_bdd : IsBoundedIsomSeq x ω (fun j ↦ g j * h j * (g j)⁻¹) :=
      isBoundedIsomSeq_mul (isBoundedIsomSeq_mul hg.2 hh.2) (isBoundedIsomSeq_inv hg.2)
    have heq : ultralimitIsom g hg.2 * ultralimitIsom h hh.2 * (ultralimitIsom g hg.2)⁻¹ =
        ultralimitIsom (fun j ↦ g j * h j * (g j)⁻¹) hconj_bdd := by
      rw [← ultralimitIsom_inv, ← ultralimitIsom_mul, ← ultralimitIsom_mul]
    rw [heq]
    refine mem_ultralimitIsomGroup_iff_eventually.mpr ⟨_, hconj_bdd, ?_, rfl⟩
    filter_upwards [hnorm] with j ⟨hj_le, hj_norm⟩
    have hh_sub : (⟨h j, hj_le (hh.1 j)⟩ : Γ j) ∈ (H j).subgroupOf (Γ j) := hh.1 j
    exact hj_norm.conj_mem _ hh_sub ⟨g j, hg.1 j⟩

/-- **Basepoint invariance under uniform cocompactness**: if `Γ j` acts $D_0$-cocompactly on `X j`
eventually along `ω`, then for any second basepoint family `x' : ∀ j, X j`, there exists an
equivariant isometry between `(ultralimitIsomGroup Γ x ω, MetricUltralimit X x ω)` and
`(ultralimitIsomGroup Γ x' ω, MetricUltralimit X x' ω)`. -/
theorem exists_isEquivIsometry_metricUltralimit_changeBasepoint {ι : Type*} {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} (x x' : ∀ j, X j)
    {ω : Ultrafilter ι} {D₀ : ℝ}
    (hcoc : ∀ᶠ j in (ω : Filter ι), MulAction.IsCocompactWith D₀ (Γ j) (X j)) :
    ∃ F : MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x' ω,
      IsEquivIsometry (ultralimitIsomGroup Γ x ω) (ultralimitIsomGroup Γ x' ω) F := by
  classical
  let S : Set ι := {j : ι | MulAction.IsCocompactWith D₀ (Γ j) (X j)}
  have hS : S ∈ (ω : Filter ι) := hcoc
  have hex : ∀ j : ι, ∃ γ : X j ≃ᵢ X j, γ ∈ Γ j ∧ (j ∈ S → dist (γ (x j)) (x' j) ≤ D₀) := fun j ↦ by
    by_cases hj : j ∈ S
    · obtain ⟨g, hg⟩ := hj (x j) (x' j)
      exact ⟨g.1, g.2, fun _ ↦ hg⟩
    · exact ⟨1, (Γ j).one_mem, fun h ↦ False.elim (hj h)⟩
  choose γ hγ_mem hγ_dist using hex
  have hfwd_bdd : ∀ {y : ∀ j, X j},
      (∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M) →
      ∃ M' : ℝ, ∀ᶠ j in (ω : Filter ι), dist (γ j (y j)) (x' j) ≤ M' := fun {y} ⟨M, hM⟩ ↦ by
    refine ⟨M + D₀, ?_⟩
    filter_upwards [hM, hS] with j hjM hjS
    calc dist (γ j (y j)) (x' j)
        ≤ dist (γ j (y j)) (γ j (x j)) + dist (γ j (x j)) (x' j) := dist_triangle _ _ _
      _ = dist (y j) (x j) + dist (γ j (x j)) (x' j) := by rw [(γ j).dist_eq]
      _ ≤ M + D₀ := add_le_add hjM (hγ_dist j hjS)
  have hbwd_bdd : ∀ {z : ∀ j, X j},
      (∃ M' : ℝ, ∀ᶠ j in (ω : Filter ι), dist (z j) (x' j) ≤ M') →
      ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist ((γ j).symm (z j)) (x j) ≤ M := fun {z} ⟨M', hM'⟩ ↦ by
    refine ⟨M' + D₀, ?_⟩
    filter_upwards [hM', hS] with j hjM hjS
    calc dist ((γ j).symm (z j)) (x j)
        ≤ dist ((γ j).symm (z j)) ((γ j).symm (x' j)) + dist ((γ j).symm (x' j)) (x j) :=
          dist_triangle _ _ _
      _ = dist (z j) (x' j) + dist (x' j) (γ j (x j)) := by
          rw [(γ j).symm.dist_eq, ← (γ j).dist_eq ((γ j).symm (x' j)) (x j), (γ j).apply_symm_apply]
      _ ≤ M' + D₀ := by rw [dist_comm (x' j)]; exact add_le_add hjM (hγ_dist j hjS)
  let F : MetricUltralimit X x ω ≃ᵢ MetricUltralimit X x' ω :=
    { toFun := Quotient.lift (fun y ↦ ultralimitMk (fun j ↦ γ j (y.1 j)) (hfwd_bdd y.2))
        fun y₁ y₂ hy ↦ by
          rw [ultralimitMk_eq_iff]
          have h0 : ((ω : Filter ι).limUnder fun j ↦ dist (y₁.1 j) (y₂.1 j)) = 0 := hy
          have hlim := tendsto_dist_ultralimitBoundedSeq y₁ y₂
          rw [h0] at hlim
          exact hlim.congr fun j ↦ ((γ j).dist_eq (y₁.1 j) (y₂.1 j)).symm
      invFun := Quotient.lift (fun z ↦ ultralimitMk (fun j ↦ (γ j).symm (z.1 j)) (hbwd_bdd z.2))
        fun z₁ z₂ hz ↦ by
          rw [ultralimitMk_eq_iff]
          have h0 : ((ω : Filter ι).limUnder fun j ↦ dist (z₁.1 j) (z₂.1 j)) = 0 := hz
          have hlim := tendsto_dist_ultralimitBoundedSeq z₁ z₂
          rw [h0] at hlim
          exact hlim.congr fun j ↦ ((γ j).symm.dist_eq (z₁.1 j) (z₂.1 j)).symm
      left_inv := fun u ↦ Quotient.inductionOn u fun y ↦ ultralimitMk_congr _ y.2
        (Eventually.of_forall fun j ↦ (γ j).symm_apply_apply (y.1 j))
      right_inv := fun v ↦ Quotient.inductionOn v fun z ↦ ultralimitMk_congr _ z.2
        (Eventually.of_forall fun j ↦ (γ j).apply_symm_apply (z.1 j))
      isometry_toFun := Isometry.of_dist_eq fun u v ↦ Quotient.inductionOn₂ u v fun y₁ y₂ ↦ by
        change ((ω : Filter ι).limUnder fun j ↦ dist (γ j (y₁.1 j)) (γ j (y₂.1 j))) =
          (ω : Filter ι).limUnder fun j ↦ dist (y₁.1 j) (y₂.1 j)
        simp_rw [IsometryEquiv.dist_eq] }
  refine ⟨F, fun G ↦ ⟨fun hconj ↦ ?_, fun hG ↦ ?_⟩⟩
  · obtain ⟨g', hg', hconj_eq⟩ := hconj
    let g : ∀ j, X j ≃ᵢ X j := fun j ↦ (γ j)⁻¹ * g' j * γ j
    have hg_mem : ∀ j, g j ∈ Γ j := fun j ↦
      (Γ j).mul_mem ((Γ j).mul_mem ((Γ j).inv_mem (hγ_mem j)) (hg'.1 j)) (hγ_mem j)
    have hg_bdd : IsBoundedIsomSeq x ω g := by
      obtain ⟨M', hM'⟩ := hg'.2
      refine ⟨2 * D₀ + M', ?_⟩
      filter_upwards [hM', hS] with j hjM hjS
      have h1 : dist (x j) (g j (x j)) = dist (γ j (x j)) (g' j (γ j (x j))) := by
        change dist (x j) ((γ j).symm (g' j (γ j (x j)))) = _
        rw [← (γ j).dist_eq (x j) ((γ j).symm _), (γ j).apply_symm_apply]
      rw [h1]
      calc dist (γ j (x j)) (g' j (γ j (x j)))
          ≤ dist (γ j (x j)) (x' j) + dist (x' j) (g' j (γ j (x j))) := dist_triangle _ _ _
        _ ≤ dist (γ j (x j)) (x' j) +
              (dist (x' j) (g' j (x' j)) + dist (g' j (x' j)) (g' j (γ j (x j)))) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ = 2 * dist (γ j (x j)) (x' j) + dist (x' j) (g' j (x' j)) := by
            rw [(g' j).dist_eq, dist_comm (x' j) (γ j (x j))]
            ring
        _ ≤ 2 * D₀ + M' := by linarith [hγ_dist j hjS]
    refine ⟨g, ⟨hg_mem, hg_bdd⟩, ?_⟩
    have hconj_g : IsometryEquiv.conjMulEquiv F (ultralimitIsom g hg_bdd) =
        ultralimitIsom g' hg'.2 := by
      ext v
      refine Quotient.inductionOn v fun z ↦ ultralimitMk_congr _ _ (Eventually.of_forall fun j ↦ ?_)
      change γ j ((γ j).symm (g' j (γ j ((γ j).symm (z.1 j))))) = g' j (z.1 j)
      simp
    exact (IsometryEquiv.conjMulEquiv F).injective (hconj_eq.trans hconj_g.symm)
  · obtain ⟨g, hg, rfl⟩ := hG
    let g' : ∀ j, X j ≃ᵢ X j := fun j ↦ γ j * g j * (γ j)⁻¹
    have hg'_mem : ∀ j, g' j ∈ Γ j := fun j ↦
      (Γ j).mul_mem ((Γ j).mul_mem (hγ_mem j) (hg.1 j)) ((Γ j).inv_mem (hγ_mem j))
    have hg'_bdd : IsBoundedIsomSeq x' ω g' := by
      obtain ⟨M, hM⟩ := hg.2
      refine ⟨2 * D₀ + M, ?_⟩
      filter_upwards [hM, hS] with j hjM hjS
      calc dist (x' j) (g' j (x' j))
          ≤ dist (x' j) (γ j (x j)) + dist (γ j (x j)) (g' j (x' j)) := dist_triangle _ _ _
        _ ≤ dist (x' j) (γ j (x j)) +
              (dist (γ j (x j)) (γ j (g j (x j))) + dist (γ j (g j (x j))) (g' j (x' j))) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ = 2 * dist (γ j (x j)) (x' j) + dist (x j) (g j (x j)) := by
            have hstep : dist (γ j (g j (x j))) (g' j (x' j)) = dist (γ j (x j)) (x' j) := by
              change dist (γ j (g j (x j))) (γ j (g j ((γ j).symm (x' j)))) = _
              rw [(γ j).dist_eq, (g j).dist_eq, ← (γ j).dist_eq (x j) ((γ j).symm (x' j)),
                (γ j).apply_symm_apply]
            rw [(γ j).dist_eq, hstep, dist_comm (x' j) (γ j (x j))]
            ring
        _ ≤ 2 * D₀ + M := by linarith [hγ_dist j hjS]
    refine ⟨g', ⟨hg'_mem, hg'_bdd⟩, ?_⟩
    ext v
    refine Quotient.inductionOn v fun z ↦ ultralimitMk_congr _ _ (Eventually.of_forall fun j ↦ ?_)
    change γ j (g j ((γ j).symm (z.1 j))) = (γ j * g j * (γ j)⁻¹) (z.1 j)
    rfl

end UltralimitIsomPermanence

section UltralimitProductAndIndex

section Product

variable {ι : Type*} {X X' : ι → Type*} [∀ j, PseudoMetricSpace (X j)]
variable [∀ j, PseudoMetricSpace (X' j)]

lemma prodWithLp_fst_bdd {x : ∀ j, X j} {x' : ∀ j, X' j} {ω : Ultrafilter ι}
    {p : ∀ j, WithLp 2 (X j × X' j)}
    (hp : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (p j) (WithLp.toLp 2 (x j, x' j)) ≤ M) :
    ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (p j).fst (x j) ≤ M := by
  obtain ⟨M, hM⟩ := hp
  refine ⟨M, ?_⟩
  filter_upwards [hM] with j hj
  exact (WithLp.dist_fst_le (p j) (WithLp.toLp 2 (x j, x' j))).trans hj

lemma prodWithLp_snd_bdd {x : ∀ j, X j} {x' : ∀ j, X' j} {ω : Ultrafilter ι}
    {p : ∀ j, WithLp 2 (X j × X' j)}
    (hp : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (p j) (WithLp.toLp 2 (x j, x' j)) ≤ M) :
    ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (p j).snd (x' j) ≤ M := by
  obtain ⟨M, hM⟩ := hp
  refine ⟨M, ?_⟩
  filter_upwards [hM] with j hj
  exact (WithLp.dist_snd_le (p j) (WithLp.toLp 2 (x j, x' j))).trans hj

lemma prodWithLp_pair_bdd {x : ∀ j, X j} {x' : ∀ j, X' j} {ω : Ultrafilter ι}
    {y : ∀ j, X j} {y' : ∀ j, X' j}
    (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y j) (x j) ≤ M)
    (hy' : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (y' j) (x' j) ≤ M) :
    ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι),
      dist (WithLp.toLp 2 (y j, y' j)) (WithLp.toLp 2 (x j, x' j)) ≤ M := by
  obtain ⟨M₁, hM₁⟩ := hy
  obtain ⟨M₂, hM₂⟩ := hy'
  refine ⟨max M₁ 0 + max M₂ 0, ?_⟩
  filter_upwards [hM₁, hM₂] with j hj₁ hj₂
  have hsq : dist (WithLp.toLp 2 (y j, y' j)) (WithLp.toLp 2 (x j, x' j)) ^ 2 ≤
      (max M₁ 0 + max M₂ 0) ^ 2 := by
    rw [PaperLib.WithLp.prod_dist_sq_eq]
    have hd₁ : dist (y j) (x j) ≤ max M₁ 0 := hj₁.trans (le_max_left _ _)
    have hd₂ : dist (y' j) (x' j) ≤ max M₂ 0 := hj₂.trans (le_max_left _ _)
    have hpos₁ : 0 ≤ max M₁ 0 := le_max_right _ _
    have hpos₂ : 0 ≤ max M₂ 0 := le_max_right _ _
    have hs₁ : dist (y j) (x j) ^ 2 ≤ max M₁ 0 ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hd₁ 2
    have hs₂ : dist (y' j) (x' j) ^ 2 ≤ max M₂ 0 ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hd₂ 2
    change dist (y j) (x j) ^ 2 + dist (y' j) (x' j) ^ 2 ≤ (max M₁ 0 + max M₂ 0) ^ 2
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by rwa [← sq, ← sq])

/-- Canonical $\ell^2$-isometric equivalence between the ultralimit of
`WithLp 2 (X j × X' j)` and `WithLp 2 (MetricUltralimit X x ω × MetricUltralimit X' x' ω)`. -/
noncomputable def ultralimitProdWithLpIsometryEquiv (x : ∀ j, X j) (x' : ∀ j, X' j)
    (ω : Ultrafilter ι) :
    MetricUltralimit (fun j ↦ WithLp 2 (X j × X' j)) (fun j ↦ WithLp.toLp 2 (x j, x' j)) ω ≃ᵢ
      WithLp 2 (MetricUltralimit X x ω × MetricUltralimit X' x' ω) := by
  let toFun : MetricUltralimit (fun j ↦ WithLp 2 (X j × X' j))
      (fun j ↦ WithLp.toLp 2 (x j, x' j)) ω →
      WithLp 2 (MetricUltralimit X x ω × MetricUltralimit X' x' ω) :=
    Quotient.lift (fun p ↦ WithLp.toLp 2
      (ultralimitMk (fun j ↦ (p.1 j).fst) (prodWithLp_fst_bdd p.2),
       ultralimitMk (fun j ↦ (p.1 j).snd) (prodWithLp_snd_bdd p.2))) fun p q hpq ↦ by
      have h0 : ((ω : Filter ι).limUnder fun j ↦ dist (p.1 j) (q.1 j)) = 0 := hpq
      have hlim := tendsto_dist_ultralimitBoundedSeq p q
      rw [h0] at hlim
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · rw [ultralimitMk_eq_iff]
        exact squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ WithLp.dist_fst_le (p.1 j) (q.1 j)) hlim
      · rw [ultralimitMk_eq_iff]
        exact squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ WithLp.dist_snd_le (p.1 j) (q.1 j)) hlim
  let invFun : WithLp 2 (MetricUltralimit X x ω × MetricUltralimit X' x' ω) →
      MetricUltralimit (fun j ↦ WithLp 2 (X j × X' j)) (fun j ↦ WithLp.toLp 2 (x j, x' j)) ω :=
    fun w ↦ Quotient.lift₂
      (fun (y : UltralimitBoundedSeq X x ω) (y' : UltralimitBoundedSeq X' x' ω) ↦
        ultralimitMk (fun j ↦ WithLp.toLp 2 (y.1 j, y'.1 j))
          (prodWithLp_pair_bdd y.2 y'.2))
      (fun y₁ y₁' y₂ y₂' hy hy' ↦ by
        rw [ultralimitMk_eq_iff]
        have h1 : Tendsto (fun j ↦ dist (y₁.1 j) (y₂.1 j)) (ω : Filter ι) (𝓝 0) := by
          have h0 : ((ω : Filter ι).limUnder fun j ↦ dist (y₁.1 j) (y₂.1 j)) = 0 := hy
          simpa [h0] using tendsto_dist_ultralimitBoundedSeq y₁ y₂
        have h2 : Tendsto (fun j ↦ dist (y₁'.1 j) (y₂'.1 j)) (ω : Filter ι) (𝓝 0) := by
          have h0 : ((ω : Filter ι).limUnder fun j ↦ dist (y₁'.1 j) (y₂'.1 j)) = 0 := hy'
          simpa [h0] using tendsto_dist_ultralimitBoundedSeq y₁' y₂'
        have hsq : Tendsto (fun j ↦ dist (WithLp.toLp 2 (y₁.1 j, y₁'.1 j))
            (WithLp.toLp 2 (y₂.1 j, y₂'.1 j)) ^ 2) (ω : Filter ι) (𝓝 0) := by
          have hadd : Tendsto (fun j ↦ dist (y₁.1 j) (y₂.1 j) ^ 2 + dist (y₁'.1 j) (y₂'.1 j) ^ 2)
              (ω : Filter ι) (𝓝 0) := by
            simpa using (h1.pow 2).add (h2.pow 2)
          exact hadd.congr fun j ↦ (PaperLib.WithLp.prod_dist_sq_eq _ _).symm
        simpa [Real.sqrt_sq dist_nonneg] using hsq.sqrt) w.fst w.snd
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦ Quotient.inductionOn u fun p ↦ ultralimitMk_congr _ p.2
        (Eventually.of_forall fun _ ↦ rfl)
      right_inv := fun w ↦ by
        rcases w with ⟨u, u'⟩
        refine Quotient.inductionOn₂ u u' fun y y' ↦ ?_
        exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
      isometry_toFun := Isometry.of_dist_eq fun u v ↦ Quotient.inductionOn₂ u v fun p q ↦ by
        change dist (toFun (ultralimitMk p.1 p.2)) (toFun (ultralimitMk q.1 q.2)) =
          dist (ultralimitMk p.1 p.2) (ultralimitMk q.1 q.2)
        have hsq_eq : dist (toFun (ultralimitMk p.1 p.2)) (toFun (ultralimitMk q.1 q.2)) ^ 2 =
            dist (ultralimitMk p.1 p.2) (ultralimitMk q.1 q.2) ^ 2 := by
          rw [PaperLib.WithLp.prod_dist_sq_eq]
          have h_lhs := ((tendsto_dist_ultralimitMk (fun j ↦ (p.1 j).fst) (fun j ↦ (q.1 j).fst)
            (prodWithLp_fst_bdd p.2) (prodWithLp_fst_bdd q.2)).pow 2).add
            ((tendsto_dist_ultralimitMk (fun j ↦ (p.1 j).snd) (fun j ↦ (q.1 j).snd)
              (prodWithLp_snd_bdd p.2) (prodWithLp_snd_bdd q.2)).pow 2)
          have h_rhs : Tendsto (fun j ↦ dist (p.1 j).fst (q.1 j).fst ^ 2 +
              dist (p.1 j).snd (q.1 j).snd ^ 2) (ω : Filter ι)
              (𝓝 (dist (ultralimitMk p.1 p.2) (ultralimitMk q.1 q.2) ^ 2)) :=
            ((tendsto_dist_ultralimitBoundedSeq p q).pow 2).congr fun j ↦
              PaperLib.WithLp.prod_dist_sq_eq (p.1 j) (q.1 j)
          exact tendsto_nhds_unique h_lhs h_rhs
        nlinarith [dist_nonneg (x := toFun (ultralimitMk p.1 p.2))
          (y := toFun (ultralimitMk q.1 q.2)),
          dist_nonneg (x := ultralimitMk p.1 p.2) (y := ultralimitMk q.1 q.2)] }

@[simp, grind =]
theorem ultralimitProdWithLpIsometryEquiv_basepoint (x : ∀ j, X j) (x' : ∀ j, X' j)
    (ω : Ultrafilter ι) :
    ultralimitProdWithLpIsometryEquiv x x' ω
      (ultralimitBasepoint (fun j ↦ WithLp 2 (X j × X' j))
        (fun j ↦ WithLp.toLp 2 (x j, x' j)) ω) =
      WithLp.toLp 2 (ultralimitBasepoint X x ω, ultralimitBasepoint X' x' ω) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change ultralimitMk x _ = ultralimitMk x _
    exact ultralimitMk_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
  · change ultralimitMk x' _ = ultralimitMk x' _
    exact ultralimitMk_congr _ _ (Eventually.of_forall fun _ ↦ rfl)

/-- **Product equivariant commutation**: `Metric.ultralimitProdWithLpIsometryEquiv` is a pointed
equivariant isometry between the ultralimit of `Subgroup.withLpProdIsom 2 (Γ j) (Γ' j)` on
`WithLp 2 (X j × X' j)` and
`Subgroup.withLpProdIsom 2 (ultralimitIsomGroup Γ x ω) (ultralimitIsomGroup Γ' x' ω)` on
`WithLp 2 (MetricUltralimit X x ω × MetricUltralimit X' x' ω)`. -/
theorem isPointedEquivIsometry_ultralimitProdWithLpIsometryEquiv
    (Γ : ∀ j, Subgroup (X j ≃ᵢ X j)) (Γ' : ∀ j, Subgroup (X' j ≃ᵢ X' j))
    (x : ∀ j, X j) (x' : ∀ j, X' j) (ω : Ultrafilter ι) :
    IsPointedEquivIsometry
      (ultralimitIsomGroup (fun j ↦ Subgroup.withLpProdIsom 2 (Γ j) (Γ' j))
        (fun j ↦ WithLp.toLp 2 (x j, x' j)) ω)
      (ultralimitBasepoint (fun j ↦ WithLp 2 (X j × X' j))
        (fun j ↦ WithLp.toLp 2 (x j, x' j)) ω)
      (Subgroup.withLpProdIsom 2 (ultralimitIsomGroup Γ x ω) (ultralimitIsomGroup Γ' x' ω))
      (WithLp.toLp 2 (ultralimitBasepoint X x ω, ultralimitBasepoint X' x' ω))
      (ultralimitProdWithLpIsometryEquiv x x' ω) := by
  refine ⟨ultralimitProdWithLpIsometryEquiv_basepoint x x' ω,
    fun G ↦ ⟨fun hconj ↦ ?_, fun hG ↦ ?_⟩⟩
  · rcases hconj with ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, hconj_eq⟩
    let gp : ∀ j, WithLp 2 (X j × X' j) ≃ᵢ WithLp 2 (X j × X' j) :=
      fun j ↦ IsometryEquiv.withLpProdCongr 2 (g j) (g' j)
    have hgp_mem : ∀ j, gp j ∈ Subgroup.withLpProdIsom 2 (Γ j) (Γ' j) :=
      fun j ↦ ⟨g j, hg.1 j, g' j, hg'.1 j, rfl⟩
    have hgp_bdd : IsBoundedIsomSeq (fun j ↦ WithLp.toLp 2 (x j, x' j)) ω gp := by
      obtain ⟨M₁, hM₁⟩ := hg.2
      obtain ⟨M₂, hM₂⟩ := hg'.2
      refine ⟨max M₁ 0 + max M₂ 0, ?_⟩
      filter_upwards [hM₁, hM₂] with j hj₁ hj₂
      have hsq : dist (WithLp.toLp 2 (x j, x' j)) (gp j (WithLp.toLp 2 (x j, x' j))) ^ 2 ≤
          (max M₁ 0 + max M₂ 0) ^ 2 := by
        rw [PaperLib.WithLp.prod_dist_sq_eq]
        have hd₁ : dist (x j) (g j (x j)) ≤ max M₁ 0 := hj₁.trans (le_max_left _ _)
        have hd₂ : dist (x' j) (g' j (x' j)) ≤ max M₂ 0 := hj₂.trans (le_max_left _ _)
        have hs₁ : dist (x j) (g j (x j)) ^ 2 ≤ max M₁ 0 ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hd₁ 2
        have hs₂ : dist (x' j) (g' j (x' j)) ^ 2 ≤ max M₂ 0 ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hd₂ 2
        change dist (x j) (g j (x j)) ^ 2 + dist (x' j) (g' j (x' j)) ^ 2 ≤
          (max M₁ 0 + max M₂ 0) ^ 2
        nlinarith [le_max_right M₁ 0, le_max_right M₂ 0]
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by rwa [← sq, ← sq])
    refine ⟨gp, ⟨hgp_mem, hgp_bdd⟩, ?_⟩
    have hconj_gp : IsometryEquiv.conjMulEquiv (ultralimitProdWithLpIsometryEquiv x x' ω)
        (ultralimitIsom gp hgp_bdd) =
        IsometryEquiv.withLpProdCongr 2 (ultralimitIsom g hg.2) (ultralimitIsom g' hg'.2) := by
      ext w
      rcases w with ⟨u, u'⟩
      refine Quotient.inductionOn₂ u u' fun y y' ↦ ?_
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change ultralimitMk (fun j ↦ g j (y.1 j)) _ = ultralimitMk (fun j ↦ g j (y.1 j)) _
        exact ultralimitMk_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
      · change ultralimitMk (fun j ↦ g' j (y'.1 j)) _ = ultralimitMk (fun j ↦ g' j (y'.1 j)) _
        exact ultralimitMk_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
    exact (IsometryEquiv.conjMulEquiv (ultralimitProdWithLpIsometryEquiv x x' ω)).injective
      (hconj_eq.trans hconj_gp.symm)
  · obtain ⟨gp, hgp, rfl⟩ := hG
    have hex_pair : ∀ j : ι, ∃ (gj : X j ≃ᵢ X j) (gj' : X' j ≃ᵢ X' j),
        gj ∈ Γ j ∧ gj' ∈ Γ' j ∧ gp j = IsometryEquiv.withLpProdCongr 2 gj gj' := fun j ↦ by
      obtain ⟨gj, hgj, gj', hgj', heq⟩ := hgp.1 j
      exact ⟨gj, gj', hgj, hgj', heq⟩
    choose g g' hg_mem hg'_mem hgp_eq using hex_pair
    obtain ⟨M, hM⟩ := hgp.2
    have hg_bdd : IsBoundedIsomSeq x ω g := by
      refine ⟨M, ?_⟩
      filter_upwards [hM] with j hj
      have hle := WithLp.dist_fst_le (WithLp.toLp 2 (x j, x' j))
        (gp j (WithLp.toLp 2 (x j, x' j)))
      rw [hgp_eq j] at hle hj
      exact hle.trans hj
    have hg'_bdd : IsBoundedIsomSeq x' ω g' := by
      refine ⟨M, ?_⟩
      filter_upwards [hM] with j hj
      have hle := WithLp.dist_snd_le (WithLp.toLp 2 (x j, x' j))
        (gp j (WithLp.toLp 2 (x j, x' j)))
      rw [hgp_eq j] at hle hj
      exact hle.trans hj
    refine ⟨ultralimitIsom g hg_bdd, ⟨g, ⟨hg_mem, hg_bdd⟩, rfl⟩,
      ultralimitIsom g' hg'_bdd, ⟨g', ⟨hg'_mem, hg'_bdd⟩, rfl⟩, ?_⟩
    ext w
    rcases w with ⟨u, u'⟩
    refine Quotient.inductionOn₂ u u' fun y y' ↦ ?_
    have hgp_congr : ultralimitIsom gp hgp.2
        (ultralimitMk (fun j ↦ WithLp.toLp 2 (y.1 j, y'.1 j))
          (prodWithLp_pair_bdd y.2 y'.2)) =
        ultralimitMk (fun j ↦ WithLp.toLp 2 (g j (y.1 j), g' j (y'.1 j)))
          (prodWithLp_pair_bdd (isBoundedIsomSeq_apply_bdd hg_bdd y.2)
            (isBoundedIsomSeq_apply_bdd hg'_bdd y'.2)) :=
      ultralimitMk_congr _ _ (Eventually.of_forall fun j ↦ by rw [hgp_eq j]; rfl)
    rw [IsometryEquiv.conjMulEquiv_apply]
    have hsymm : (ultralimitProdWithLpIsometryEquiv x x' ω).symm
        (WithLp.toLp 2 (Quotient.mk _ y, Quotient.mk _ y')) =
        ultralimitMk (fun j ↦ WithLp.toLp 2 (y.1 j, y'.1 j)) (prodWithLp_pair_bdd y.2 y'.2) := rfl
    rw [hsymm, hgp_congr]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change ultralimitMk (fun j ↦ g j (y.1 j)) _ = ultralimitMk (fun j ↦ g j (y.1 j)) _
      exact ultralimitMk_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
    · change ultralimitMk (fun j ↦ g' j (y'.1 j)) _ = ultralimitMk (fun j ↦ g' j (y'.1 j)) _
      exact ultralimitMk_congr _ _ (Eventually.of_forall fun _ ↦ rfl)

end Product

section BoundedIndex

private lemma exists_fin_injective_of_lt_enatCard {Q : Type*} {I : ℕ}
    (h : (I : ℕ∞) < ENat.card Q) : ∃ f : Fin (I + 1) → Q, Function.Injective f := by
  classical
  rcases finite_or_infinite Q with hfin | hinf
  · have : Fintype Q := Fintype.ofFinite Q
    have hcard : I + 1 ≤ (Finset.univ : Finset Q).card := by
      rw [Finset.card_univ]
      rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at h
      omega
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq hcard
    let e : Fin (I + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs])).symm
    exact ⟨fun a ↦ (e a).1, Subtype.val_injective.comp e.injective⟩
  · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Q (I + 1)
    let e : Fin (I + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs])).symm
    exact ⟨fun a ↦ (e a).1, Subtype.val_injective.comp e.injective⟩

/-- **Bounded subgroup index under ultralimits** (`ENat.card` form, free of infinite-index zero
defaults): if the quotient cardinality `ENat.card (Γ j ⧸ (H j).subgroupOf (Γ j)) ≤ I` eventually
along `ω`, then the ultralimit coset quotient has `ENat.card` at most `I`. -/
theorem enatCard_quotient_ultralimitIsomGroup_le {ι : Type*} {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] {H Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} (x : ∀ j, X j)
    {ω : Ultrafilter ι} {I : ℕ}
    (hidx : ∀ᶠ j in (ω : Filter ι), ENat.card (Γ j ⧸ (H j).subgroupOf (Γ j)) ≤ I) :
    ENat.card (ultralimitIsomGroup Γ x ω ⧸
      (ultralimitIsomGroup H x ω).subgroupOf (ultralimitIsomGroup Γ x ω)) ≤ I := by
  classical
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨q, hq_inj⟩ := exists_fin_injective_of_lt_enatCard hgt
  choose F hF_mk using fun a ↦ Quotient.exists_rep (q a)
  choose g hg hF_eq using fun a ↦ (F a).2
  let P : Set (Fin (I + 1) × Fin (I + 1)) := {p | p.1 ≠ p.2}
  let S : (Fin (I + 1) × Fin (I + 1)) → Set ι := fun p ↦
    {j : ι | (⟨g p.1 j, (hg p.1).1 j⟩ : Γ j)⁻¹ * ⟨g p.2 j, (hg p.2).1 j⟩ ∈
      (H j).subgroupOf (Γ j)}
  have hunion : (⋃ p ∈ P, S p) ∈ ω := by
    refine Filter.mem_of_superset hidx fun j hj ↦ ?_
    let ψ : Fin (I + 1) → Γ j ⧸ (H j).subgroupOf (Γ j) :=
      fun a ↦ QuotientGroup.mk ⟨g a j, (hg a).1 j⟩
    have hnot_inj : ¬ Function.Injective ψ := fun hinj ↦ by
      have hle := ENat.card_le_card_of_injective hinj
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
      exact not_lt_of_ge (hle.trans hj) (by exact_mod_cast Nat.lt_succ_self I)
    obtain ⟨a, b, hab_eq, hab_ne⟩ := Function.not_injective_iff.mp hnot_inj
    have hpP : (a, b) ∈ P := hab_ne
    have hjS : j ∈ S (a, b) := (@QuotientGroup.eq _ _ ((H j).subgroupOf (Γ j))
      ⟨g a j, (hg a).1 j⟩ ⟨g b j, (hg b).1 j⟩).mp hab_eq
    exact Set.mem_biUnion hpP hjS
  obtain ⟨⟨a, b⟩, hab_ne : a ≠ b, hab_mem⟩ :=
    (ω.finite_biUnion_mem_iff P.toFinite).mp hunion
  have hprod_in_H : ((F a)⁻¹ * F b : ultralimitIsomGroup Γ x ω) ∈
      (ultralimitIsomGroup H x ω).subgroupOf (ultralimitIsomGroup Γ x ω) := by
    change ((F a).1)⁻¹ * (F b).1 ∈ ultralimitIsomGroup H x ω
    have hbdd : IsBoundedIsomSeq x ω (fun j ↦ (g a j)⁻¹ * g b j) :=
      isBoundedIsomSeq_mul (isBoundedIsomSeq_inv (hg a).2) (hg b).2
    have heq : ((F a).1)⁻¹ * (F b).1 = ultralimitIsom (fun j ↦ (g a j)⁻¹ * g b j) hbdd := by
      rw [hF_eq a, hF_eq b, ← ultralimitIsom_inv, ← ultralimitIsom_mul]
    rw [heq]
    refine mem_ultralimitIsomGroup_iff_eventually.mpr ⟨_, hbdd, ?_, rfl⟩
    filter_upwards [hab_mem] with j hj
    exact hj
  have hq_eq : q a = q b := by
    rw [← hF_mk a, ← hF_mk b]
    exact QuotientGroup.eq.mpr hprod_in_H
  exact hab_ne (hq_inj hq_eq)

/-- If `(H j).relIndex (Γ j)` is finite and bounded by `I` eventually along `ω`, then the quotient
`ultralimitIsomGroup Γ x ω ⧸ (ultralimitIsomGroup H x ω).subgroupOf (ultralimitIsomGroup Γ x ω)` is
finite. -/
theorem finite_quotient_ultralimitIsomGroup {ι : Type*} {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] {H Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} (x : ∀ j, X j)
    {ω : Ultrafilter ι} {I : ℕ}
    (hidx : ∀ᶠ j in (ω : Filter ι),
      Finite (Γ j ⧸ (H j).subgroupOf (Γ j)) ∧ (H j).relIndex (Γ j) ≤ I) :
    Finite (ultralimitIsomGroup Γ x ω ⧸
      (ultralimitIsomGroup H x ω).subgroupOf (ultralimitIsomGroup Γ x ω)) := by
  have henat : ∀ᶠ j in (ω : Filter ι), ENat.card (Γ j ⧸ (H j).subgroupOf (Γ j)) ≤ I := by
    filter_upwards [hidx] with j ⟨hfin, hle⟩
    have : Fintype (Γ j ⧸ (H j).subgroupOf (Γ j)) := Fintype.ofFinite _
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le]
    simpa [Subgroup.relIndex, Subgroup.index_eq_card] using hle
  exact ENat.card_lt_top.mp
    ((enatCard_quotient_ultralimitIsomGroup_le x henat).trans_lt (ENat.natCast_lt_top I))

/-- **Bounded relative subgroup index under ultralimits**: if `Γ j ⧸ (H j).subgroupOf (Γ j)` is
finite and `(H j).relIndex (Γ j) ≤ I` eventually along `ω`, then
`(ultralimitIsomGroup H x ω).relIndex (ultralimitIsomGroup Γ x ω) ≤ I` (with genuine finiteness of
the ultralimit coset quotient via `finite_quotient_ultralimitIsomGroup`). -/
theorem relIndex_ultralimitIsomGroup_le {ι : Type*} {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] {H Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} (x : ∀ j, X j)
    {ω : Ultrafilter ι} {I : ℕ}
    (hidx : ∀ᶠ j in (ω : Filter ι),
      Finite (Γ j ⧸ (H j).subgroupOf (Γ j)) ∧ (H j).relIndex (Γ j) ≤ I) :
    (ultralimitIsomGroup H x ω).relIndex (ultralimitIsomGroup Γ x ω) ≤ I := by
  classical
  have hfin : Finite (ultralimitIsomGroup Γ x ω ⧸
      (ultralimitIsomGroup H x ω).subgroupOf (ultralimitIsomGroup Γ x ω)) :=
    finite_quotient_ultralimitIsomGroup x hidx
  have : Fintype (ultralimitIsomGroup Γ x ω ⧸
      (ultralimitIsomGroup H x ω).subgroupOf (ultralimitIsomGroup Γ x ω)) :=
    Fintype.ofFinite _
  have henat : ∀ᶠ j in (ω : Filter ι), ENat.card (Γ j ⧸ (H j).subgroupOf (Γ j)) ≤ I := by
    filter_upwards [hidx] with j ⟨hfj, hle⟩
    have : Fintype (Γ j ⧸ (H j).subgroupOf (Γ j)) := Fintype.ofFinite _
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le]
    simpa [Subgroup.relIndex, Subgroup.index_eq_card] using hle
  have hle := enatCard_quotient_ultralimitIsomGroup_le x henat
  rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hle
  simpa [Subgroup.relIndex, Subgroup.index_eq_card] using hle

end BoundedIndex

end UltralimitProductAndIndex

end Metric
