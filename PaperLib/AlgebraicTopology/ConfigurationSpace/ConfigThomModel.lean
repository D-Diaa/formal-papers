module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.LabeledConfigModel
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.Notation

import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# Balanced-Product Model for Labeled Configuration Subquotients

This module constructs the balanced-product model for the labeled configuration subquotient
$\mathrm{D}_k \mathrm{C}(M; S^n)$ and establishes its covering-space and homeomorphism properties
strictly under standard Lean axioms:

1. **Configuration nonemptiness on manifolds** (`nonempty_orderedConfig_of_manifold`): every
   connected manifold $M$ of dimension $d \ge 1$ admits $k$ pairwise distinct points for every
   $k \in \mathbb{N}$.
2. **Balanced-product model** (`BalancedTotal`, `balancedSub`, `BalancedSubquotient`) and quotient
   covering maps (`isQuotientCoveringMap_balancedTotal`, `isQuotientCoveringMap_balancedSub`) for
   the free $\mathfrak{S}_k$-actions on $(S^n)^k \times \mathrm{F}(M, k)$ and
   $\mathrm{FW}_k(S^n) \times \mathrm{F}(M, k)$.
3. **Subquotient homeomorphism** (`labeledConfigSubquotientHomeomorphBalanced`):
   $\mathrm{D}_k \mathrm{C}(M; S^n) \simeq_t
   ((S^n)^k \times_{\mathfrak{S}_k} \mathrm{F}(M, k)) /
   (\mathrm{FW}_k(S^n) \times_{\mathfrak{S}_k} \mathrm{F}(M, k))$.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.LabeledConfigThom

open _root_.Topology PaperLib.Topology TauCeti
open scoped Manifold

/-! ### 1. Nonemptiness of Ordered Configuration Spaces on Manifolds -/

/-- Every connected manifold `M` of dimension `d ≥ 1` has `k` pairwise distinct points. -/
theorem nonempty_orderedConfig_of_manifold (M : Type) [TopologicalSpace M] [ConnectedSpace M]
    {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (hd : 1 ≤ d) (k : ℕ) :
    Nonempty (OrderedConfigurationSpace M (Fin k)) := by
  obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x
  have hmem : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) hmem
  let i₀ : Fin d := ⟨0, by omega⟩
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  let pts : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ e x + ((r / (2 * (k + 1 : ℝ))) * (j.1 : ℝ)) • u
  have hpts_mem : ∀ j : Fin k, pts j ∈ e.target := fun j ↦ by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]
    have hj : (j.1 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt j.2
    have hpos : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith
  have hpts_inj : Function.Injective pts := by
    intro j₁ j₂ h
    have h1 : ((r / (2 * (k + 1 : ℝ))) * (j₁.1 : ℝ)) • u =
        ((r / (2 * (k + 1 : ℝ))) * (j₂.1 : ℝ)) • u := add_left_cancel h
    have h2 : (r / (2 * (k + 1 : ℝ))) * (j₁.1 : ℝ) =
        (r / (2 * (k + 1 : ℝ))) * (j₂.1 : ℝ) := by
      have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
      exact smul_left_injective ℝ hu0 h1
    have hc : r / (2 * (k + 1 : ℝ)) ≠ 0 := by positivity
    have h3 : (j₁.1 : ℝ) = (j₂.1 : ℝ) := mul_left_cancel₀ hc h2
    exact Fin.ext (Nat.cast_injective h3)
  refine ⟨⟨fun j ↦ e.symm (pts j), fun j₁ j₂ h ↦ ?_⟩⟩
  have h' := congrArg e h
  rw [e.right_inv (hpts_mem j₁), e.right_inv (hpts_mem j₂)] at h'
  exact hpts_inj h'

/-! ### 2. Balanced-Product Model and Quotient Coverings -/

/-- The `n`-sphere fiber carrier `Sⁿ` inside `EuclideanSpace ℝ (Fin (n + 1))`. -/
abbrev UnitSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The `k`-fold product `(Sⁿ)^k` of unit spheres. -/
abbrev SphereFiber (n k : ℕ) : Type :=
  Fin k → UnitSphere n

/-- Left permutation action on `SphereFiber n k` by inverse-coordinate reindexing, matching the
action on `OrderedConfigurationSpace M (Fin k)`. -/
instance instSMulPermSphereFiber (n k : ℕ) : SMul (Equiv.Perm (Fin k)) (SphereFiber n k) :=
  ⟨fun g f i ↦ f (g⁻¹ i)⟩

@[simp]
lemma perm_smul_sphereFiber_apply (n k : ℕ) (g : Equiv.Perm (Fin k)) (f : SphereFiber n k)
    (i : Fin k) : (g • f) i = f (g⁻¹ i) := rfl

instance instMulActionPermSphereFiber (n k : ℕ) :
    MulAction (Equiv.Perm (Fin k)) (SphereFiber n k) where
  one_smul _ := funext fun _ ↦ rfl
  mul_smul _ _ _ := funext fun _ ↦ by simp [mul_inv_rev]

instance instContinuousConstSMulPermSphereFiber (n k : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin k)) (SphereFiber n k) where
  continuous_const_smul g :=
    continuous_pi fun i ↦ continuous_apply (g⁻¹ i)

/-- The fat wedge in `(Sⁿ)^k`: tuples having at least one coordinate equal to `unitSpherePointed n`.
-/
@[expose]
def fatWedge (n k : ℕ) : Set (SphereFiber n k) :=
  {f | ∃ i : Fin k, f i = PaperLib.AlgebraicTopology.unitSpherePointed n}

lemma isClosed_fatWedge (n k : ℕ) : IsClosed (fatWedge n k) := by
  have heq : fatWedge n k =
      ⋃ i : Fin k, (fun f : SphereFiber n k ↦ f i) ⁻¹'
        {PaperLib.AlgebraicTopology.unitSpherePointed n} := by
    ext f; simp [fatWedge]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_singleton.preimage (continuous_apply i)

lemma smul_mem_fatWedge_iff {n k : ℕ} (g : Equiv.Perm (Fin k)) {f : SphereFiber n k} :
    g • f ∈ fatWedge n k ↔ f ∈ fatWedge n k := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨g⁻¹ i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨g i, by simpa using hi⟩

/-- The balanced product `(Sⁿ)^k ×_{𝔖_k} F(M, k)`. -/
abbrev BalancedTotal (M : Type) (n k : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin k))
    (SphereFiber n k × OrderedConfigurationSpace M (Fin k))

/-- Projection `(Sⁿ)^k × F(M, k) → (Sⁿ)^k ×_{𝔖_k} F(M, k)`. -/
@[expose]
def balancedTotalMk (M : Type) (n k : ℕ) :
    SphereFiber n k × OrderedConfigurationSpace M (Fin k) → BalancedTotal M n k :=
  Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin k)) _)

/-- The fat-wedge subspace `FW_k(Sⁿ) ×_{𝔖_k} F(M, k)` inside `BalancedTotal M n k`. -/
@[expose]
def balancedSub (M : Type) (n k : ℕ) : Set (BalancedTotal M n k) :=
  balancedTotalMk M n k '' (Prod.fst ⁻¹' fatWedge n k)

/-- Setoid collapsing `balancedSub M n k` to a single point inside `BalancedTotal M n k`. -/
@[expose]
def balancedCollapseSetoid (M : Type) (n k : ℕ) : Setoid (BalancedTotal M n k) where
  r a b := a = b ∨ (a ∈ balancedSub M n k ∧ b ∈ balancedSub M n k)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro _ _ (rfl | ⟨ha, hb⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, ha⟩
      trans := by
        rintro _ _ _ (rfl | ⟨ha, hb⟩) (rfl | ⟨hb', hc⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩ }

/-- The quotient space `BalancedTotal M n k / balancedSub M n k`. -/
abbrev BalancedSubquotient (M : Type) (n k : ℕ) : Type :=
  Quotient (balancedCollapseSetoid M n k)

/-- Quotient projection `BalancedTotal M n k → BalancedSubquotient M n k`. -/
@[expose]
def balancedSubquotientMk (M : Type) (n k : ℕ) :
    BalancedTotal M n k → BalancedSubquotient M n k :=
  Quotient.mk (balancedCollapseSetoid M n k)

lemma balancedTotalMk_mem_balancedSub_iff {M : Type} {n k : ℕ}
    (x : SphereFiber n k × OrderedConfigurationSpace M (Fin k)) :
    balancedTotalMk M n k x ∈ balancedSub M n k ↔ x.1 ∈ fatWedge n k := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨g, hg⟩ := Quotient.exact hxy
    have h1 : g • x.1 = y.1 := congrArg Prod.fst hg
    rw [← smul_mem_fatWedge_iff g, h1]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma isOpenQuotientMap_balancedTotalMk (M : Type) [TopologicalSpace M] (n k : ℕ) :
    IsOpenQuotientMap (balancedTotalMk M n k) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU ↦ ?_⟩
  rw [isOpen_coinduced]
  have hpre : balancedTotalMk M n k ⁻¹' (balancedTotalMk M n k '' U) =
      ⋃ g : Equiv.Perm (Fin k), (fun x ↦ g • x) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨g, hg⟩ := Quotient.exact hxy
      exact ⟨g, by simpa [hg] using hy⟩
    · rintro ⟨g, hg⟩
      exact ⟨g • x, hg, @Quotient.sound _ (MulAction.orbitRel (Equiv.Perm (Fin k)) _) _ _
        ⟨g, rfl⟩⟩
  change IsOpen (balancedTotalMk M n k ⁻¹' (balancedTotalMk M n k '' U))
  rw [hpre]
  exact isOpen_iUnion fun g ↦ hU.preimage (continuous_const_smul g)

lemma isClosed_balancedSub (M : Type) [TopologicalSpace M] (n k : ℕ) :
    IsClosed (balancedSub M n k) := by
  rw [← (isOpenQuotientMap_balancedTotalMk M n k).isQuotientMap.isClosed_preimage]
  have hpre : balancedTotalMk M n k ⁻¹' balancedSub M n k = Prod.fst ⁻¹' fatWedge n k := by
    ext x; exact balancedTotalMk_mem_balancedSub_iff x
  rw [hpre]
  exact (isClosed_fatWedge n k).preimage continuous_fst

/-- The basepoint of `BalancedSubquotient M n k` obtained by collapsing `balancedSub M n k`. -/
@[expose]
def balancedSubquotientBasepoint (M : Type) (n k : ℕ)
    [Nonempty (OrderedConfigurationSpace M (Fin k))] :
    BalancedSubquotient M n k :=
  balancedSubquotientMk M n k <| balancedTotalMk M n k
    (fun _ ↦ PaperLib.AlgebraicTopology.unitSpherePointed n,
      Classical.arbitrary (OrderedConfigurationSpace M (Fin k)))

lemma balancedSubquotientMk_eq_basepoint_iff (M : Type) (n k : ℕ)
    [Nonempty (OrderedConfigurationSpace M (Fin k))] (hk : 1 ≤ k)
    (q : BalancedTotal M n k) :
    balancedSubquotientMk M n k q = balancedSubquotientBasepoint M n k ↔
      q ∈ balancedSub M n k := by
  have hbp : balancedTotalMk M n k
      (fun _ ↦ PaperLib.AlgebraicTopology.unitSpherePointed n,
        Classical.arbitrary (OrderedConfigurationSpace M (Fin k))) ∈ balancedSub M n k := by
    rw [balancedTotalMk_mem_balancedSub_iff]
    exact ⟨⟨0, by omega⟩, rfl⟩
  constructor
  · intro h
    rcases @Quotient.exact _ (balancedCollapseSetoid M n k) _ _ h with rfl | ⟨hq, _⟩
    · exact hbp
    · exact hq
  · intro hq
    exact @Quotient.sound _ (balancedCollapseSetoid M n k) _ _ (Or.inr ⟨hq, hbp⟩)

/-- The quotient projection `(Sⁿ)^k × F(M, k) → BalancedTotal M n k` is a quotient covering map for
the free left `Equiv.Perm (Fin k)`-action. -/
theorem isQuotientCoveringMap_balancedTotal (M : Type) [TopologicalSpace M] [T2Space M]
    (n k : ℕ) :
    IsQuotientCoveringMap (balancedTotalMk M n k) (Equiv.Perm (Fin k)) := by
  have hE := PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
    (X := M) (I := Fin k)
  refine TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint fun ⟨f, p⟩ ↦ ?_
  obtain ⟨U, hU, hdisj⟩ := hE.disjoint p
  refine ⟨Prod.snd ⁻¹' U, continuous_snd.continuousAt.preimage_mem_nhds hU,
    fun g ⟨x, hx1, hx2⟩ ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx1
  exact hdisj g ⟨(g • y).2, ⟨y.2, hy, rfl⟩, hx2⟩

instance instSMulPermFatWedgeProd (M : Type) (n k : ℕ) :
    SMul (Equiv.Perm (Fin k))
      ↥(Prod.fst ⁻¹' fatWedge n k : Set (SphereFiber n k × OrderedConfigurationSpace M (Fin k))) :=
  ⟨fun g x ↦ ⟨g • x.1, (smul_mem_fatWedge_iff g).mpr x.2⟩⟩

instance instMulActionPermFatWedgeProd (M : Type) (n k : ℕ) :
    MulAction (Equiv.Perm (Fin k))
      ↥(Prod.fst ⁻¹' fatWedge n k :
        Set (SphereFiber n k × OrderedConfigurationSpace M (Fin k))) where
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)

instance instContinuousConstSMulPermFatWedgeProd (M : Type) [TopologicalSpace M] (n k : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin k))
      ↥(Prod.fst ⁻¹' fatWedge n k :
        Set (SphereFiber n k × OrderedConfigurationSpace M (Fin k))) where
  continuous_const_smul g :=
    Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _

/-- Restriction of `balancedTotalMk` to `Prod.fst ⁻¹' fatWedge n k → balancedSub M n k`. -/
@[expose]
def balancedSubMk (M : Type) (n k : ℕ) :
    ↥(Prod.fst ⁻¹' fatWedge n k : Set (SphereFiber n k × OrderedConfigurationSpace M (Fin k))) →
      ↥(balancedSub M n k) :=
  fun x ↦ ⟨balancedTotalMk M n k x.1, ⟨x.1, x.2, rfl⟩⟩

/-- The restriction `FW_k(Sⁿ) × F(M, k) → balancedSub M n k` is also a quotient covering map for
`Equiv.Perm (Fin k)`. -/
theorem isQuotientCoveringMap_balancedSub (M : Type) [TopologicalSpace M] [T2Space M]
    (n k : ℕ) :
    IsQuotientCoveringMap (balancedSubMk M n k) (Equiv.Perm (Fin k)) := by
  have hT := isQuotientCoveringMap_balancedTotal M n k
  refine
    { toIsQuotientMap := ?_
      apply_eq_iff_mem_orbit := fun {x y} ↦ by
        constructor
        · intro h
          obtain ⟨g, hg⟩ := hT.apply_eq_iff_mem_orbit.mp (congrArg Subtype.val h)
          exact ⟨g, Subtype.ext hg⟩
        · rintro ⟨g, rfl⟩
          exact Subtype.ext (hT.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩)
      disjoint := fun x ↦ by
        obtain ⟨U, hU, hdisj⟩ := hT.disjoint x.1
        refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
          fun g ⟨z, ⟨y, hy, hyz⟩, hz⟩ ↦ ?_⟩
        exact hdisj g ⟨z.1, ⟨y.1, hy, congrArg Subtype.val hyz⟩, hz⟩ }
  refine ⟨⟨TopologicalSpace.ext (funext fun U ↦ propext ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩)⟩,
    fun ⟨_, y, hy, rfl⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  · exact hU.preimage (Continuous.subtype_mk (hT.continuous.comp continuous_subtype_val) _)
  · change IsOpen (balancedSubMk M n k ⁻¹' U) at hU
    rw [isOpen_induced_iff] at hU ⊢
    obtain ⟨W, hW, hWU⟩ := hU
    refine ⟨balancedTotalMk M n k '' W, (isOpenQuotientMap_balancedTotalMk M n k).isOpenMap W hW,
      ?_⟩
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, hyW, rfl⟩
      have hyfat : y.1 ∈ fatWedge n k := (balancedTotalMk_mem_balancedSub_iff y).mp hz
      have hmem : (⟨y, hyfat⟩ : ↥(Prod.fst ⁻¹' fatWedge n k :
          Set (SphereFiber n k × OrderedConfigurationSpace M (Fin k)))) ∈
            balancedSubMk M n k ⁻¹' U := by
        rw [← hWU]; exact hyW
      exact hmem
    · intro hzU
      obtain ⟨y, hyfat, rfl⟩ := hz
      have hmem : (⟨y, hyfat⟩ : ↥(Prod.fst ⁻¹' fatWedge n k :
          Set (SphereFiber n k × OrderedConfigurationSpace M (Fin k)))) ∈ Subtype.val ⁻¹' W := by
        rw [hWU]; exact hzU
      exact ⟨y, hmem, rfl⟩

/-! ### 3. Homeomorphism `LabeledConfigSubquotient ≃ₜ BalancedSubquotient` -/

private def rawActive {M X : Type} (x₀ : X) (w : PaperLib.AlgebraicTopology.LabeledConfigRaw M X) :
    Finset (Fin w.1) := by
  classical
  exact Finset.univ.filter fun i : Fin w.1 ↦ w.2.2 i ≠ x₀

private lemma mem_rawActive_iff {M X : Type} (x₀ : X)
    (w : PaperLib.AlgebraicTopology.LabeledConfigRaw M X) (i : Fin w.1) :
    i ∈ rawActive x₀ w ↔ w.2.2 i ≠ x₀ := by
  classical
  simp [rawActive]

private def rawSupport {M X : Type} (x₀ : X) (w : PaperLib.AlgebraicTopology.LabeledConfigRaw M X) :
    Finset (M × X) := by
  classical
  exact (rawActive x₀ w).image fun i ↦ (w.2.1 i, w.2.2 i)

private lemma mem_rawSupport_iff {M X : Type} (x₀ : X)
    (w : PaperLib.AlgebraicTopology.LabeledConfigRaw M X) (z : M × X) :
    z ∈ rawSupport x₀ w ↔ ∃ i : Fin w.1, w.2.2 i ≠ x₀ ∧ (w.2.1 i, w.2.2 i) = z := by
  classical
  simp only [rawSupport, Finset.mem_image, mem_rawActive_iff]

private lemma rawSupport_card {M X : Type} (x₀ : X)
    (w : PaperLib.AlgebraicTopology.LabeledConfigRaw M X) :
    (rawSupport x₀ w).card = (rawActive x₀ w).card := by
  classical
  unfold rawSupport
  exact Finset.card_image_of_injective _ (fun i j h ↦ w.2.1.injective (Prod.mk.inj h).1)

private lemma rawSupport_step {M X : Type} (x₀ : X)
    {w₁ w₂ : PaperLib.AlgebraicTopology.LabeledConfigRaw M X}
    (h : PaperLib.AlgebraicTopology.LabeledConfigStep x₀ w₁ w₂) :
    rawSupport x₀ w₁ = rawSupport x₀ w₂ := by
  cases h with
  | perm k g p f =>
    ext ⟨m, x⟩
    simp only [mem_rawSupport_iff, Prod.mk.injEq, Function.comp_apply,
      OrderedConfigurationSpace.perm_smul_apply]
    constructor
    · rintro ⟨i, hi, hm, hx⟩
      exact ⟨g i, by simpa using hi, by simpa using hm, by simpa using hx⟩
    · rintro ⟨j, hj, hm, hx⟩
      exact ⟨g⁻¹ j, hj, hm, hx⟩
  | dropLast k p f hf =>
    ext ⟨m, x⟩
    simp only [mem_rawSupport_iff, Prod.mk.injEq, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, hm, hx⟩
      cases i using Fin.lastCases with
      | last => exact absurd hf hi
      | cast j => exact ⟨j, hi, hm, hx⟩
    · rintro ⟨j, hj, hm, hx⟩
      exact ⟨j.castSucc, hj, hm, hx⟩

private def labeledConfigSupport {M X : Type} (x₀ : X) :
    PaperLib.AlgebraicTopology.LabeledConfigurationSpace M X x₀ → Finset (M × X) :=
  Quotient.lift (rawSupport x₀) fun _ _ h ↦ by
    induction h with
    | rel _ _ hs => exact rawSupport_step x₀ hs
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma card_labeledConfigSupport_le {M X : Type} (x₀ : X) {k : ℕ}
    {z : PaperLib.AlgebraicTopology.LabeledConfigurationSpace M X x₀}
    (hz : z ∈ PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M X x₀ k) :
    (labeledConfigSupport x₀ z).card ≤ k := by
  obtain ⟨m, hmk, p, f, rfl⟩ := hz
  change (rawSupport x₀ ⟨m, (p, f)⟩).card ≤ k
  rw [rawSupport_card]
  have hle : (rawActive x₀ ⟨m, (p, f)⟩).card ≤ (Finset.univ : Finset (Fin m)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simpa using hle.trans (by simpa using hmk)

private lemma labeledConfig_sound {M X : Type} (x₀ : X)
    {w₁ w₂ : PaperLib.AlgebraicTopology.LabeledConfigRaw M X}
    (h : PaperLib.AlgebraicTopology.LabeledConfigStep x₀ w₁ w₂) :
    Quotient.mk (PaperLib.AlgebraicTopology.labeledConfigSetoid M X x₀) w₁ =
      Quotient.mk (PaperLib.AlgebraicTopology.labeledConfigSetoid M X x₀) w₂ :=
  @Quotient.sound _ (PaperLib.AlgebraicTopology.labeledConfigSetoid M X x₀) _ _
    (Relation.EqvGen.rel _ _ h)

private lemma labeledConfig_drop_perm_eq {M X : Type} (x₀ : X)
    {m : ℕ} (p : OrderedConfigurationSpace M (Fin m)) (f : Fin m → X) :
    ∀ {k : ℕ} (e : Fin k ↪ Fin m), (∀ i : Fin m, f i ≠ x₀ → i ∈ Set.range e) →
      Quotient.mk (PaperLib.AlgebraicTopology.labeledConfigSetoid M X x₀) ⟨m, (p, f)⟩ =
        Quotient.mk (PaperLib.AlgebraicTopology.labeledConfigSetoid M X x₀)
          ⟨k, (⟨p ∘ e, p.injective.comp e.injective⟩, f ∘ e)⟩ := by
  induction m with
  | zero =>
    intro k e _
    obtain rfl : k = 0 := by
      by_contra hk
      exact (e ⟨0, Nat.pos_of_ne_zero hk⟩).elim0
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (by ext i; exact i.elim0) (funext fun i ↦ i.elim0)))
  | succ m ih =>
    intro k e he
    by_cases hlast : Fin.last m ∈ Set.range e
    · obtain ⟨j₀, _⟩ := hlast
      by_cases hk0 : k = 0
      · subst hk0; exact j₀.elim0
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        by_cases hkm : k' = m
        · subst hkm
          have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp e.injective
          let π : Equiv.Perm (Fin (k' + 1)) := (Equiv.ofBijective e hbij).symm
          have hperm := labeledConfig_sound x₀
            (PaperLib.AlgebraicTopology.LabeledConfigStep.perm (k' + 1) π p f)
          convert hperm using 2
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
          · ext i; simp [π, OrderedConfigurationSpace.perm_smul_apply]
          · funext i; simp [π]
        · have hnot_surj : ¬ Function.Surjective e := fun hsurj ↦ by
            have hcard := Fintype.card_of_bijective ⟨e.injective, hsurj⟩
            simp at hcard
            omega
          have ⟨u, hu⟩ : ∃ u, ∀ j, e j ≠ u := by
            simpa [Function.Surjective] using hnot_surj
          have hfu : f u = x₀ := by
            by_contra hne
            obtain ⟨j, hj⟩ := he u hne
            exact hu j hj
          let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap u (Fin.last m)
          have hperm := labeledConfig_sound x₀
            (PaperLib.AlgebraicTopology.LabeledConfigStep.perm (m + 1) τ p f)
          have hflast : (f ∘ ⇑τ⁻¹) (Fin.last m) = x₀ := by simp [τ, hfu]
          have hdrop := labeledConfig_sound x₀
            (PaperLib.AlgebraicTopology.LabeledConfigStep.dropLast m (τ • p) (f ∘ ⇑τ⁻¹) hflast)
          have hne_last : ∀ j : Fin (k' + 1), τ (e j) ≠ Fin.last m := fun j h ↦ by
            have : e j = u := by
              have h1 := congrArg τ h
              simpa [τ] using h1
            exact hu j this
          let e₁ : Fin (k' + 1) ↪ Fin m :=
            ⟨fun j ↦ (τ (e j)).castPred (hne_last j), fun j₁ j₂ h ↦ by
              apply e.injective
              apply τ.injective
              have h1 := congrArg Fin.castSucc h
              simpa only [Fin.castSucc_castPred] using h1⟩
          have hih := ih ⟨(τ • p) ∘ Fin.castSucc,
              (τ • p).injective.comp (Fin.castSucc_injective m)⟩
            ((f ∘ ⇑τ⁻¹) ∘ Fin.castSucc) e₁ (fun i hi ↦ by
              simp only [Function.comp_apply] at hi
              obtain ⟨j, hj⟩ := he (τ⁻¹ i.castSucc) hi
              refine ⟨j, ?_⟩
              apply Fin.castSucc_injective
              change ((τ (e j)).castPred (hne_last j)).castSucc = i.castSucc
              rw [Fin.castSucc_castPred, hj]
              exact Equiv.apply_symm_apply τ i.castSucc)
          refine hperm.trans (hdrop.trans (hih.trans (congrArg _ ?_)))
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
          · ext j
            change (τ • p) (((τ (e j)).castPred (hne_last j)).castSucc) = p (e j)
            rw [Fin.castSucc_castPred, OrderedConfigurationSpace.perm_smul_apply]
            exact congrArg p (Equiv.symm_apply_apply τ (e j))
          · funext j
            change f (τ⁻¹ (((τ (e j)).castPred (hne_last j)).castSucc)) = f (e j)
            rw [Fin.castSucc_castPred]
            exact congrArg f (Equiv.symm_apply_apply τ (e j))
    · have hflast : f (Fin.last m) = x₀ := by
        by_contra hne
        exact hlast (he (Fin.last m) hne)
      have hdrop := labeledConfig_sound x₀
        (PaperLib.AlgebraicTopology.LabeledConfigStep.dropLast m p f hflast)
      have hne_last : ∀ j : Fin k, e j ≠ Fin.last m := fun j h ↦ hlast ⟨j, h⟩
      let e₁ : Fin k ↪ Fin m :=
        ⟨fun j ↦ (e j).castPred (hne_last j), fun j₁ j₂ h ↦ by
          apply e.injective
          have h1 := congrArg Fin.castSucc h
          simpa only [Fin.castSucc_castPred] using h1⟩
      have hih := ih ⟨p ∘ Fin.castSucc, p.injective.comp (Fin.castSucc_injective m)⟩
        (f ∘ Fin.castSucc) e₁ (fun i hi ↦ by
          obtain ⟨j, hj⟩ := he i.castSucc hi
          refine ⟨j, ?_⟩
          apply Fin.castSucc_injective
          change ((e j).castPred (hne_last j)).castSucc = i.castSucc
          rw [Fin.castSucc_castPred, hj])
      refine hdrop.trans (hih.trans (congrArg _ ?_))
      refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
      · ext j
        change p (((e j).castPred (hne_last j)).castSucc) = p (e j)
        rw [Fin.castSucc_castPred]
      · funext j
        change f (((e j).castPred (hne_last j)).castSucc) = f (e j)
        rw [Fin.castSucc_castPred]

private lemma mem_filtration_pred_of_fatWedge {M : Type} {n k : ℕ} (hk : 1 ≤ k)
    (z : SphereFiber n k × OrderedConfigurationSpace M (Fin k)) (hz : z.1 ∈ fatWedge n k) :
    Quotient.mk (PaperLib.AlgebraicTopology.labeledConfigSetoid M (UnitSphere n)
        (PaperLib.AlgebraicTopology.unitSpherePointed n)) ⟨k, (z.2, z.1)⟩ ∈
      PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M (UnitSphere n)
        (PaperLib.AlgebraicTopology.unitSpherePointed n) (k - 1) := by
  let x₀ := PaperLib.AlgebraicTopology.unitSpherePointed n
  rcases z with ⟨f, p⟩
  obtain ⟨i, hi⟩ := hz
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let τ : Equiv.Perm (Fin (k' + 1)) := Equiv.swap i (Fin.last k')
  have hperm := labeledConfig_sound x₀
    (PaperLib.AlgebraicTopology.LabeledConfigStep.perm (k' + 1) τ p f)
  have hlast : (f ∘ ⇑τ⁻¹) (Fin.last k') = x₀ := by
    change f (τ⁻¹ (Fin.last k')) = x₀
    simp only [τ, Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_right]
    exact hi
  have hdrop := labeledConfig_sound x₀
    (PaperLib.AlgebraicTopology.LabeledConfigStep.dropLast k' (τ • p) (f ∘ ⇑τ⁻¹) hlast)
  exact ⟨k', by omega,
    ⟨(τ • p) ∘ Fin.castSucc, (τ • p).injective.comp (Fin.castSucc_injective k')⟩,
    (f ∘ ⇑τ⁻¹) ∘ Fin.castSucc, (hperm.trans hdrop).symm⟩

private def balancedToSubquotientFun (M : Type) (n k : ℕ) (hk : 1 ≤ k) :
    BalancedSubquotient M n k →
      PaperLib.AlgebraicTopology.LabeledConfigSubquotient M (UnitSphere n)
        (PaperLib.AlgebraicTopology.unitSpherePointed n) k :=
  Quotient.lift
    (Quotient.lift
      (fun x : SphereFiber n k × OrderedConfigurationSpace M (Fin k) ↦
        Quotient.mk (PaperLib.AlgebraicTopology.labeledConfigCollapseSetoid M (UnitSphere n)
            (PaperLib.AlgebraicTopology.unitSpherePointed n) k)
          ⟨Quotient.mk (PaperLib.AlgebraicTopology.labeledConfigSetoid M (UnitSphere n)
              (PaperLib.AlgebraicTopology.unitSpherePointed n)) ⟨k, (x.2, x.1)⟩,
            ⟨k, le_rfl, x.2, x.1, rfl⟩⟩)
      (fun x y h ↦ by
        obtain ⟨g, rfl⟩ := h
        congr 1
        apply Subtype.ext
        exact (labeledConfig_sound (PaperLib.AlgebraicTopology.unitSpherePointed n)
          (PaperLib.AlgebraicTopology.LabeledConfigStep.perm k g y.2 y.1)).symm))
    (fun a b h ↦ by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · induction a using Quotient.inductionOn' with
        | h x =>
          induction b using Quotient.inductionOn' with
          | h y =>
            exact @Quotient.sound _
              (PaperLib.AlgebraicTopology.labeledConfigCollapseSetoid M (UnitSphere n)
                (PaperLib.AlgebraicTopology.unitSpherePointed n) k) _ _
              (Or.inr ⟨hk,
                mem_filtration_pred_of_fatWedge hk x
                  ((balancedTotalMk_mem_balancedSub_iff x).mp ha),
                mem_filtration_pred_of_fatWedge hk y
                  ((balancedTotalMk_mem_balancedSub_iff y).mp hb)⟩))

private lemma continuous_balancedToSubquotientFun (M : Type) [TopologicalSpace M] (n k : ℕ)
    (hk : 1 ≤ k) : Continuous (balancedToSubquotientFun M n k hk) := by
  refine Continuous.quotient_lift (Continuous.quotient_lift ?_ _) _
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  have hraw : Continuous (fun x : SphereFiber n k × OrderedConfigurationSpace M (Fin k) ↦
      (⟨k, (x.2, x.1)⟩ : PaperLib.AlgebraicTopology.LabeledConfigRaw M (UnitSphere n))) :=
    continuous_sigmaMk.comp (continuous_snd.prodMk continuous_fst)
  exact continuous_quotient_mk'.comp hraw

private lemma bijective_balancedToSubquotientFun (M : Type) (n k : ℕ)
    [Nonempty (OrderedConfigurationSpace M (Fin k))] (hk : 1 ≤ k) :
    Function.Bijective (balancedToSubquotientFun M n k hk) := by
  let x₀ := PaperLib.AlgebraicTopology.unitSpherePointed n
  let sC := PaperLib.AlgebraicTopology.labeledConfigSetoid M (UnitSphere n) x₀
  let sF := PaperLib.AlgebraicTopology.labeledConfigCollapseSetoid M (UnitSphere n) x₀ k
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn' with
    | h a' =>
      induction b using Quotient.inductionOn' with
      | h b' =>
        induction a' using Quotient.inductionOn' with
        | h x =>
          induction b' using Quotient.inductionOn' with
          | h y =>
            rcases @Quotient.exact _ sF _ _ hab with hEq | ⟨_, hx', hy'⟩
            · have hq := congrArg Subtype.val hEq
              have hsup := congrArg (labeledConfigSupport x₀) hq
              change rawSupport x₀ ⟨k, (x.2, x.1)⟩ = rawSupport x₀ ⟨k, (y.2, y.1)⟩ at hsup
              have hcard_eq : (rawActive x₀ ⟨k, (x.2, x.1)⟩).card =
                  (rawActive x₀ ⟨k, (y.2, y.1)⟩).card := by
                rw [← rawSupport_card x₀ ⟨k, (x.2, x.1)⟩, ← rawSupport_card x₀ ⟨k, (y.2, y.1)⟩,
                  hsup]
              by_cases hxf : x.1 ∈ fatWedge n k
              · have hyf : y.1 ∈ fatWedge n k := by
                  by_contra hnot
                  have hycard : (rawActive x₀ ⟨k, (y.2, y.1)⟩).card = k := by
                    have : rawActive x₀ ⟨k, (y.2, y.1)⟩ = Finset.univ := by
                      ext i
                      rw [mem_rawActive_iff]
                      exact iff_of_true (fun hi ↦ hnot ⟨i, hi⟩) (Finset.mem_univ i)
                    simp [this]
                  obtain ⟨i₀, hi₀⟩ := hxf
                  have hxcard : (rawActive x₀ ⟨k, (x.2, x.1)⟩).card < k := by
                    calc (rawActive x₀ ⟨k, (x.2, x.1)⟩).card
                        < (Finset.univ : Finset (Fin k)).card :=
                          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ by
                            have := Finset.mem_univ i₀
                            rw [← h, mem_rawActive_iff] at this
                            exact this hi₀)
                      _ = k := by simp
                  omega
                exact @Quotient.sound _ (balancedCollapseSetoid M n k) _ _ <| Or.inr
                  ⟨(balancedTotalMk_mem_balancedSub_iff x).mpr hxf,
                   (balancedTotalMk_mem_balancedSub_iff y).mpr hyf⟩
              · have hxne : ∀ i, x.1 i ≠ x₀ := fun i hi ↦ hxf ⟨i, hi⟩
                have hpair : ∀ i : Fin k, ∃ j : Fin k, x.2 i = y.2 j ∧ x.1 i = y.1 j := by
                  intro i
                  have hmem : (x.2 i, x.1 i) ∈ rawSupport x₀ ⟨k, (x.2, x.1)⟩ :=
                    (mem_rawSupport_iff x₀ _ _).mpr ⟨i, hxne i, rfl⟩
                  rw [hsup, mem_rawSupport_iff] at hmem
                  obtain ⟨j, _, hj⟩ := hmem
                  exact ⟨j, (Prod.mk.inj hj).1.symm, (Prod.mk.inj hj).2.symm⟩
                choose φ hφp hφf using hpair
                have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ by
                  apply x.2.injective
                  rw [hφp i₁, hφp i₂, h]
                let g : Equiv.Perm (Fin k) :=
                  (Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)).symm
                apply congrArg (balancedSubquotientMk M n k)
                apply @Quotient.sound _ (MulAction.orbitRel (Equiv.Perm (Fin k)) _)
                refine ⟨g, Prod.ext ?_ ?_⟩
                · funext i
                  change (g • y.1) i = x.1 i
                  rw [perm_smul_sphereFiber_apply]
                  exact (hφf i).symm
                · ext i
                  change (g • y.2) i = x.2 i
                  rw [OrderedConfigurationSpace.perm_smul_apply]
                  exact (hφp i).symm
            · have hlt : ∀ z : SphereFiber n k × OrderedConfigurationSpace M (Fin k),
                  Quotient.mk sC ⟨k, (z.2, z.1)⟩ ∈
                    PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M (UnitSphere n) x₀
                      (k - 1) →
                  z.1 ∈ fatWedge n k := by
                intro z hz
                by_contra hnot
                have hle := card_labeledConfigSupport_le x₀ hz
                change (rawSupport x₀ ⟨k, (z.2, z.1)⟩).card ≤ k - 1 at hle
                rw [rawSupport_card] at hle
                have : rawActive x₀ ⟨k, (z.2, z.1)⟩ = Finset.univ := by
                  ext j
                  rw [mem_rawActive_iff]
                  exact iff_of_true (fun hj ↦ hnot ⟨j, hj⟩) (Finset.mem_univ j)
                rw [this] at hle
                simp at hle
                omega
              exact @Quotient.sound _ (balancedCollapseSetoid M n k) _ _ <| Or.inr
                ⟨(balancedTotalMk_mem_balancedSub_iff x).mpr (hlt x hx'),
                 (balancedTotalMk_mem_balancedSub_iff y).mpr (hlt y hy')⟩
  · intro z
    induction z using Quotient.inductionOn' with
    | h y =>
      obtain ⟨m, hmk, p, f, hEq⟩ := y.2
      by_cases hm : m = k
      · subst m
        refine ⟨balancedSubquotientMk M n k (balancedTotalMk M n k (f, p)), ?_⟩
        apply congrArg (Quotient.mk sF)
        exact Subtype.ext hEq
      · refine ⟨balancedSubquotientBasepoint M n k, ?_⟩
        have hbp_pred := mem_filtration_pred_of_fatWedge hk
          (fun _ ↦ x₀, Classical.arbitrary (OrderedConfigurationSpace M (Fin k)))
          ⟨⟨0, by omega⟩, rfl⟩
        have hy_pred : y.1 ∈
            PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M (UnitSphere n) x₀ (k - 1) :=
          ⟨m, by omega, p, f, hEq⟩
        exact @Quotient.sound _ sF _ _ (Or.inr ⟨hk, hbp_pred, hy_pred⟩)

private lemma isOpenMap_balancedToSubquotientFun (M : Type) [TopologicalSpace M] (n k : ℕ)
    [Nonempty (OrderedConfigurationSpace M (Fin k))] (hk : 1 ≤ k) :
    IsOpenMap (balancedToSubquotientFun M n k hk) := by
  let x₀ := PaperLib.AlgebraicTopology.unitSpherePointed n
  let sC := PaperLib.AlgebraicTopology.labeledConfigSetoid M (UnitSphere n) x₀
  let sF := PaperLib.AlgebraicTopology.labeledConfigCollapseSetoid M (UnitSphere n) x₀ k
  let Φ := balancedToSubquotientFun M n k hk
  let πC : PaperLib.AlgebraicTopology.LabeledConfigRaw M (UnitSphere n) →
      PaperLib.AlgebraicTopology.LabeledConfigurationSpace M (UnitSphere n) x₀ := Quotient.mk sC
  let πF : PaperLib.AlgebraicTopology.LabeledConfigFiltration M (UnitSphere n) x₀ k →
      PaperLib.AlgebraicTopology.LabeledConfigSubquotient M (UnitSphere n) x₀ k := Quotient.mk sF
  let bp : BalancedSubquotient M n k := balancedSubquotientBasepoint M n k
  have hbp_pred := mem_filtration_pred_of_fatWedge hk
    (fun _ ↦ x₀, Classical.arbitrary (OrderedConfigurationSpace M (Fin k))) ⟨⟨0, by omega⟩, rfl⟩
  intro W hW
  rw [isOpen_coinduced, isOpen_induced_iff]
  let Wk : Set (SphereFiber n k × OrderedConfigurationSpace M (Fin k)) :=
    (balancedSubquotientMk M n k ∘ balancedTotalMk M n k) ⁻¹' W
  have hWk_open : IsOpen Wk :=
    hW.preimage (continuous_quotient_mk'.comp continuous_quotient_mk')
  let V : Set (PaperLib.AlgebraicTopology.LabeledConfigurationSpace M (UnitSphere n) x₀) :=
    Subtype.val '' (πF ⁻¹' (Φ '' W))
  let Vtilde : Set (PaperLib.AlgebraicTopology.LabeledConfigurationSpace M (UnitSphere n) x₀) :=
    V ∪ {z | k < (labeledConfigSupport x₀ z).card}
  refine ⟨Vtilde, ?_, ?_⟩
  · rw [isOpen_coinduced, isOpen_sigma_iff]
    intro m
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨p₀, f₀⟩ hmem
    let act₀ : Finset (Fin m) := rawActive x₀ ⟨m, (p₀, f₀)⟩
    have hcard_eq : (labeledConfigSupport x₀ (πC ⟨m, (p₀, f₀)⟩)).card = act₀.card :=
      rawSupport_card x₀ ⟨m, (p₀, f₀)⟩
    let openAct₀ : Set (OrderedConfigurationSpace M (Fin m) × (Fin m → UnitSphere n)) :=
      ⋂ i ∈ act₀, (fun x : OrderedConfigurationSpace M (Fin m) × (Fin m → UnitSphere n) ↦
        x.2 i) ⁻¹' {x₀}ᶜ
    have hopenAct₀ : IsOpen openAct₀ :=
      isOpen_biInter_finset fun i _ ↦
        isClosed_singleton.isOpen_compl.preimage ((continuous_apply i).comp continuous_snd)
    have hmem_openAct₀ : (p₀, f₀) ∈ openAct₀ := by
      simp only [openAct₀, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      intro i hi
      exact (mem_rawActive_iff x₀ ⟨m, (p₀, f₀)⟩ i).mp hi
    by_cases hgt : k < act₀.card
    · refine ⟨openAct₀, ?_, hopenAct₀, hmem_openAct₀⟩
      rintro ⟨p, f⟩ hf
      right
      change k < (rawSupport x₀ ⟨m, (p, f)⟩).card
      rw [rawSupport_card]
      exact hgt.trans_le (Finset.card_le_card fun i hi ↦ by
        rw [mem_rawActive_iff]
        have := Set.mem_iInter₂.mp hf i hi
        exact this)
    · by_cases heq : act₀.card = k
      · let e : Fin k ↪ Fin m :=
          (act₀.equivFinOfCardEq heq).symm.toEmbedding.trans (Function.Embedding.subtype _)
        have he_range : ∀ i : Fin m, f₀ i ≠ x₀ → i ∈ Set.range e := fun i hi ↦ by
          refine ⟨(act₀.equivFinOfCardEq heq)
            ⟨i, (mem_rawActive_iff x₀ ⟨m, (p₀, f₀)⟩ i).mpr hi⟩, ?_⟩
          simp [e]
        have hdrop₀ := labeledConfig_drop_perm_eq x₀ p₀ f₀ e he_range
        have hmemV : πC ⟨m, (p₀, f₀)⟩ ∈ V := by
          rcases hmem with hV | hgt'
          · exact hV
          · change k < (labeledConfigSupport x₀ (πC ⟨m, (p₀, f₀)⟩)).card at hgt'
            rw [hcard_eq] at hgt'; omega
        have hmemWk₀ : (f₀ ∘ e, ⟨p₀ ∘ e, p₀.injective.comp e.injective⟩) ∈ Wk := by
          obtain ⟨y, hy, hyval⟩ := hmemV
          obtain ⟨w, hwW, hΦw⟩ := hy
          have hΦeq : Φ (balancedSubquotientMk M n k
              (balancedTotalMk M n k (f₀ ∘ e, ⟨p₀ ∘ e, p₀.injective.comp e.injective⟩))) =
              πF y := by
            apply congrArg πF
            apply Subtype.ext
            exact hdrop₀.symm.trans hyval.symm
          have hw_eq := (bijective_balancedToSubquotientFun M n k hk).1 (hΦw.trans hΦeq.symm)
          simpa [Wk, hw_eq] using hwW
        let U : Set (OrderedConfigurationSpace M (Fin m) × (Fin m → UnitSphere n)) :=
          (fun x ↦ (x.2 ∘ e, ⟨x.1 ∘ e, x.1.injective.comp e.injective⟩)) ⁻¹' Wk ∩ openAct₀
        refine ⟨U, ?_, ?_, ⟨hmemWk₀, hmem_openAct₀⟩⟩
        · rintro ⟨p, f⟩ ⟨hpf, hne_act⟩
          by_cases hgt' : k < (rawActive x₀ ⟨m, (p, f)⟩).card
          · right
            change k < (rawSupport x₀ ⟨m, (p, f)⟩).card
            rwa [rawSupport_card]
          · left
            have hfe_not_fat : f ∘ e ∉ fatWedge n k := by
              rintro ⟨j, hj⟩
              have hej : e j ∈ act₀ := by
                simp [e]
              exact Set.mem_iInter₂.mp hne_act (e j) hej hj
            have he_all : ∀ i : Fin m, f i ≠ x₀ → i ∈ Set.range e := by
              have hsub : Finset.univ.image e ⊆ rawActive x₀ ⟨m, (p, f)⟩ := by
                intro i hi
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
                exact (mem_rawActive_iff x₀ ⟨m, (p, f)⟩ (e j)).mpr fun h ↦ hfe_not_fat ⟨j, h⟩
              have h1 : (Finset.univ.image e).card = k := by
                rw [Finset.card_image_of_injective _ e.injective]; simp
              have h2 := Finset.card_le_card hsub
              have hEqSet := Finset.eq_of_subset_of_card_le hsub (by omega)
              intro i hi
              have : i ∈ Finset.univ.image e := by
                rw [hEqSet]; exact (mem_rawActive_iff x₀ ⟨m, (p, f)⟩ i).mpr hi
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp this
              exact ⟨j, hj⟩
            have hdrop := labeledConfig_drop_perm_eq x₀ p f e he_all
            refine ⟨⟨πC ⟨m, (p, f)⟩, ⟨k, le_rfl, ⟨p ∘ e, p.injective.comp e.injective⟩,
              f ∘ e, hdrop.symm⟩⟩, ?_, rfl⟩
            refine ⟨balancedSubquotientMk M n k
              (balancedTotalMk M n k (f ∘ e, ⟨p ∘ e, p.injective.comp e.injective⟩)), hpf, ?_⟩
            apply congrArg πF
            exact Subtype.ext hdrop.symm
        · refine (hWk_open.preimage (Continuous.prodMk ?_ ?_)).inter hopenAct₀
          · exact continuous_pi fun i ↦ (continuous_apply (e i)).comp continuous_snd
          · exact OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
              (OrderedConfigurationSpace.continuous_eval (e i)).comp continuous_fst
      · have hlt₀ : act₀.card < k := by omega
        have hmemV : πC ⟨m, (p₀, f₀)⟩ ∈ V := by
          rcases hmem with hV | hgt'
          · exact hV
          · change k < (labeledConfigSupport x₀ (πC ⟨m, (p₀, f₀)⟩)).card at hgt'
            rw [hcard_eq] at hgt'; omega
        have hbpW : bp ∈ W := by
          obtain ⟨y, ⟨w, hwW, hΦw⟩, hyval⟩ := hmemV
          have hy_pred : y.1 ∈
              PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M (UnitSphere n) x₀
                (k - 1) := by
            let e' : Fin act₀.card ↪ Fin m :=
              act₀.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
            have hdrop := labeledConfig_drop_perm_eq x₀ p₀ f₀ e' (fun i hi ↦
              ⟨act₀.equivFin ⟨i, (mem_rawActive_iff x₀ ⟨m, (p₀, f₀)⟩ i).mpr hi⟩, by simp [e']⟩)
            exact ⟨act₀.card, by omega, ⟨p₀ ∘ e', p₀.injective.comp e'.injective⟩, f₀ ∘ e',
              hdrop.symm.trans hyval.symm⟩
          have hΦbp : Φ bp = πF y := @Quotient.sound _ sF _ _ (Or.inr ⟨hk, hbp_pred, hy_pred⟩)
          have hw_eq := (bijective_balancedToSubquotientFun M n k hk).1 (hΦw.trans hΦbp.symm)
          rwa [← hw_eq]
        by_cases hmk : m < k
        · refine ⟨Set.univ, ?_, isOpen_univ, trivial⟩
          rintro ⟨p, f⟩ _
          left
          have hmem_pred : πC ⟨m, (p, f)⟩ ∈
              PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M (UnitSphere n) x₀ (k - 1) :=
            ⟨m, by omega, p, f, rfl⟩
          have hmem_k : πC ⟨m, (p, f)⟩ ∈
              PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M (UnitSphere n) x₀ k :=
            ⟨m, by omega, p, f, rfl⟩
          refine ⟨⟨πC ⟨m, (p, f)⟩, hmem_k⟩, ⟨bp, hbpW, ?_⟩, rfl⟩
          exact @Quotient.sound _ sF _ _ (Or.inr ⟨hk, hbp_pred, hmem_pred⟩)
        · let U : Set (OrderedConfigurationSpace M (Fin m) × (Fin m → UnitSphere n)) :=
            ⋂ e : Fin k ↪ Fin m,
              (fun x ↦ (x.2 ∘ e, ⟨x.1 ∘ e, x.1.injective.comp e.injective⟩)) ⁻¹' Wk
          refine ⟨U, ?_, ?_, ?_⟩
          · rintro ⟨p, f⟩ hpf
            let act : Finset (Fin m) := rawActive x₀ ⟨m, (p, f)⟩
            by_cases hgt' : k < act.card
            · right
              change k < (rawSupport x₀ ⟨m, (p, f)⟩).card
              rwa [rawSupport_card]
            · left
              by_cases heq' : act.card = k
              · let e : Fin k ↪ Fin m :=
                  (act.equivFinOfCardEq heq').symm.toEmbedding.trans (Function.Embedding.subtype _)
                have he_all : ∀ i : Fin m, f i ≠ x₀ → i ∈ Set.range e := fun i hi ↦
                  ⟨(act.equivFinOfCardEq heq')
                    ⟨i, (mem_rawActive_iff x₀ ⟨m, (p, f)⟩ i).mpr hi⟩, by simp [e]⟩
                have hdrop := labeledConfig_drop_perm_eq x₀ p f e he_all
                have hpf_e : (f ∘ e, ⟨p ∘ e, p.injective.comp e.injective⟩) ∈ Wk :=
                  Set.mem_iInter.mp hpf e
                refine ⟨⟨πC ⟨m, (p, f)⟩, ⟨k, le_rfl, ⟨p ∘ e, p.injective.comp e.injective⟩,
                  f ∘ e, hdrop.symm⟩⟩, ?_, rfl⟩
                refine ⟨balancedSubquotientMk M n k
                  (balancedTotalMk M n k (f ∘ e, ⟨p ∘ e, p.injective.comp e.injective⟩)), hpf_e,
                  ?_⟩
                apply congrArg πF
                exact Subtype.ext hdrop.symm
              · let e' : Fin act.card ↪ Fin m :=
                  act.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
                have hdrop := labeledConfig_drop_perm_eq x₀ p f e' (fun i hi ↦
                  ⟨act.equivFin ⟨i, (mem_rawActive_iff x₀ ⟨m, (p, f)⟩ i).mpr hi⟩, by simp [e']⟩)
                have hmem_pred : πC ⟨m, (p, f)⟩ ∈
                    PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M (UnitSphere n) x₀
                      (k - 1) :=
                  ⟨act.card, by omega, ⟨p ∘ e', p.injective.comp e'.injective⟩, f ∘ e',
                    hdrop.symm⟩
                have hmem_k : πC ⟨m, (p, f)⟩ ∈
                    PaperLib.AlgebraicTopology.LabeledConfigFiltrationSet M (UnitSphere n) x₀ k :=
                  ⟨act.card, by omega, ⟨p ∘ e', p.injective.comp e'.injective⟩, f ∘ e',
                    hdrop.symm⟩
                refine ⟨⟨πC ⟨m, (p, f)⟩, hmem_k⟩, ⟨bp, hbpW, ?_⟩, rfl⟩
                exact @Quotient.sound _ sF _ _ (Or.inr ⟨hk, hbp_pred, hmem_pred⟩)
          · exact isOpen_iInter_of_finite fun e ↦ hWk_open.preimage <| Continuous.prodMk
              (continuous_pi fun i ↦ (continuous_apply (e i)).comp continuous_snd)
              (OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
                (OrderedConfigurationSpace.continuous_eval (e i)).comp continuous_fst)
          · refine Set.mem_iInter.mpr fun e ↦ ?_
            have hfat : f₀ ∘ e ∈ fatWedge n k := by
              by_contra hnot
              have hsub : Finset.univ.image e ⊆ act₀ := by
                intro i hi
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
                exact (mem_rawActive_iff x₀ ⟨m, (p₀, f₀)⟩ (e j)).mpr fun h ↦ hnot ⟨j, h⟩
              have h1 : (Finset.univ.image e).card = k := by
                rw [Finset.card_image_of_injective _ e.injective]; simp
              have h2 := Finset.card_le_card hsub
              omega
            have hbp_eq : balancedSubquotientMk M n k
                (balancedTotalMk M n k (f₀ ∘ e, ⟨p₀ ∘ e, p₀.injective.comp e.injective⟩)) = bp :=
              (balancedSubquotientMk_eq_basepoint_iff M n k hk _).mpr
                ((balancedTotalMk_mem_balancedSub_iff _).mpr hfat)
            change balancedSubquotientMk M n k
              (balancedTotalMk M n k (f₀ ∘ e, ⟨p₀ ∘ e, p₀.injective.comp e.injective⟩)) ∈ W
            rwa [hbp_eq]
  · ext y
    simp only [Set.mem_preimage, Set.mem_union, Vtilde, V]
    constructor
    · rintro (⟨y', hy', hyval⟩ | hgt)
      · have : y' = y := Subtype.ext hyval
        rwa [← this]
      · have hle := card_labeledConfigSupport_le x₀ y.2
        change k < (labeledConfigSupport x₀ y.1).card at hgt
        omega
    · intro hy
      exact Or.inl ⟨y, hy, rfl⟩

/-- **Homeomorphism identifying $\mathrm{D}_k \mathrm{C}(M; S^n)$ with the balanced-product
subquotient** $((S^n)^k \times_{\mathfrak{S}_k} \mathrm{F}(M, k)) /
(\mathrm{FW}_k(S^n) \times_{\mathfrak{S}_k} \mathrm{F}(M, k))$. -/
def labeledConfigSubquotientHomeomorphBalanced (M : Type) [TopologicalSpace M] (n k : ℕ)
    [Nonempty (OrderedConfigurationSpace M (Fin k))] (hk : 1 ≤ k) :
    PaperLib.AlgebraicTopology.LabeledConfigSubquotient M (UnitSphere n)
        (PaperLib.AlgebraicTopology.unitSpherePointed n) k ≃ₜ
      BalancedSubquotient M n k := by
  let e := Equiv.ofBijective (balancedToSubquotientFun M n k hk)
    (bijective_balancedToSubquotientFun M n k hk)
  refine Homeomorph.symm
    { toEquiv := e
      continuous_toFun := continuous_balancedToSubquotientFun M n k hk
      continuous_invFun := ?_ }
  rw [continuous_def]
  intro U hU
  change IsOpen (e.symm ⁻¹' U)
  have hpre : e.symm ⁻¹' U = balancedToSubquotientFun M n k hk '' U := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [e] using hx
  rw [hpre]
  exact isOpenMap_balancedToSubquotientFun M n k hk U hU

end PaperLib.AlgebraicTopology.LabeledConfigThom

end
