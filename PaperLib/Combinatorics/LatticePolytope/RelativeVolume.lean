module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Real.Irrational

/-!
# Intrinsic Relative Volume of Polytopes

This module develops the intrinsic lattice-normalized relative volume of subsets and convex
polytopes $P \subseteq E$ in a finite-dimensional real inner product space $E$ equipped with a
$\mathbb{Z}$-submodule $L \subseteq E$. Restricting $L$ to the direction subspace
$W = \mathrm{vectorSpan}_{\mathbb{R}}(P)$ yields the induced sublattice
$L_W = L \cap W \subseteq W$. Whenever $P$ is nonempty and $L_W$ is a full $\mathbb{Z}$-lattice
in $W$ (which holds automatically whenever $L$ is discrete and $P$ is spanned by points in the
$\mathbb{Q}$-span of $L$), the intrinsic relative volume of $P$ with respect to $L$ is defined as
$$
  \mathrm{relVol}_L(P)
  \coloneqq \frac{\mathrm{vol}_W\bigl((P - x_0) \cap W\bigr)}{\mathrm{covol}(L_W)},
$$
where $x_0 \in \mathrm{affineSpan}_{\mathbb{R}}(P)$ and $\mathrm{vol}_W$ is the Lebesgue measure
induced by the inner product on $W$.

## Main declarations

- `LatticePolytope.stdLattice`, `LatticePolytope.mem_stdLattice_iff`,
  `LatticePolytope.instDiscreteTopologyStdLattice`, `LatticePolytope.instIsZLatticeStdLattice`,
  `LatticePolytope.covolume_stdLattice`: the canonical integer lattice
  $\mathbb{Z}^\iota \subseteq \mathbb{R}^\iota$ in `EuclideanSpace ℝ ι`, with coordinate
  characterization, discreteness, full-lattice structure, and covolume $1$.
- `LatticePolytope.sublattice`, `LatticePolytope.mem_sublattice_iff`,
  `LatticePolytope.instDiscreteTopologySublattice`,
  `LatticePolytope.isZLattice_sublattice_of_subset_span_rat`,
  `LatticePolytope.isZLattice_sublattice_stdLattice_of_rat`: the sublattice $L \cap W$ induced on
  a real subspace $W$, discreteness inheritance, and rational-span lattice criteria.
- `LatticePolytope.relativeVolume`, `LatticePolytope.relativeVolume_eq_measureReal_div_covolume`,
  `LatticePolytope.relativeVolume_eq_of_zero_mem`, `LatticePolytope.relativeVolume_vadd`,
  `LatticePolytope.relativeVolume_smul`, `LatticePolytope.relativeVolume_neg`,
  `LatticePolytope.relativeVolume_singleton`, `LatticePolytope.relativeVolume_pos_of_convex`:
  intrinsic relative volume, base-point independence across the affine span, translation,
  homogeneous dilation, reflection, singleton, and bounded convex positivity properties.
- `LatticePolytope.relativeVolume_eq_inv_relIndex_mul_of_linearEquiv`,
  `LatticePolytope.relativeVolume_image_linearIsometryEquiv`: linear-equivalence sublattice index
  scaling and linear-isometry invariance.
- `LatticePolytope.tendsto_ehrCount_div_pow_relativeVolume`,
  `LatticePolytope.tendsto_ehrCount_ofLp_div_pow_relativeVolume`: Ehrhart leading-coefficient
  density convergence $|q P \cap \mathbb{Z}^\iota| / q^{\dim_{\mathrm{aff}}(P)} \to
  \mathrm{relVol}_{\mathbb{Z}^\iota}(P)$ for compact convex sets containing $0$.
- `LatticePolytope.unitSquare_relativeVolume`, `LatticePolytope.diagonalSegment_relativeVolume`,
  `LatticePolytope.irrationalSegment_relativeVolume`: concrete positive and hypothesis-sharpness
  benchmark witnesses in `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace LatticePolytope

/-! ### Canonical integer lattice in Euclidean space -/

section StdLattice

/-- The canonical integer lattice $\mathbb{Z}^\iota \subseteq \mathbb{R}^\iota$ in
`EuclideanSpace ℝ ι`, spanned over $\mathbb{Z}$ by the standard orthonormal basis
`EuclideanSpace.basisFun ι ℝ`. -/
noncomputable def stdLattice (ι : Type*) [Fintype ι] : Submodule ℤ (EuclideanSpace ℝ ι) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ))

/-- Definitional characterization of `LatticePolytope.stdLattice`. -/
theorem stdLattice_def (ι : Type*) [Fintype ι] :
    stdLattice ι = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ)) := rfl

/-- Coordinatewise characterization of `LatticePolytope.stdLattice`: a point
$x \in \mathbb{R}^\iota$ lies in $\mathbb{Z}^\iota$ if and only if every coordinate $x_i$ lies in
the image of $\mathbb{Z} \hookrightarrow \mathbb{R}$. -/
@[simp, grind =]
theorem mem_stdLattice_iff {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} :
    x ∈ stdLattice ι ↔ ∀ i, x i ∈ Set.range ((↑) : ℤ → ℝ) := by
  rw [stdLattice_def]
  change x ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) ↔ _
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    algebraMap_int_eq]
  rfl

/-- The canonical integer lattice `LatticePolytope.stdLattice ι` carries the discrete topology. -/
instance instDiscreteTopologyStdLattice (ι : Type*) [Fintype ι] :
    DiscreteTopology (stdLattice ι) :=
  (inferInstance :
    DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)))

/-- The canonical integer lattice `LatticePolytope.stdLattice ι` is a full $\mathbb{Z}$-lattice in
`EuclideanSpace ℝ ι`. -/
instance instIsZLatticeStdLattice (ι : Type*) [Fintype ι] : IsZLattice ℝ (stdLattice ι) where
  span_top := ZSpan.span_top (EuclideanSpace.basisFun ι ℝ).toBasis

/-- The covolume of the canonical integer lattice `LatticePolytope.stdLattice ι` equals $1$. -/
@[simp]
theorem covolume_stdLattice (ι : Type*) [Fintype ι] : ZLattice.covolume (stdLattice ι) = 1 := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (stdLattice ι) MeasureTheory.volume
      (ZSpan.isAddFundamentalDomain b MeasureTheory.volume),
    MeasureTheory.measureReal_congr
      (ZSpan.fundamentalDomain_ae_parallelepiped b MeasureTheory.volume)]
  change (MeasureTheory.volume (parallelepiped (EuclideanSpace.basisFun ι ℝ))).toReal = 1
  rw [(EuclideanSpace.basisFun ι ℝ).volume_parallelepiped, ENNReal.toReal_one]

end StdLattice

/-! ### Sublattice induced on a real vector subspace -/

section Sublattice

/-- The $\mathbb{Z}$-sublattice $L \cap W$ induced by an ambient $\mathbb{Z}$-submodule
$L \subseteq E$ on a real vector subspace $W \subseteq E$. -/
def sublattice {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) (W : Submodule ℝ E) : Submodule ℤ W :=
  Submodule.comap (W.subtype.restrictScalars ℤ) L

/-- Definitional characterization of `LatticePolytope.sublattice`. -/
theorem sublattice_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) (W : Submodule ℝ E) :
    sublattice L W = Submodule.comap (W.subtype.restrictScalars ℤ) L := rfl

/-- Membership characterization of `LatticePolytope.sublattice`: a vector $w \in W$ belongs to
`sublattice L W` if and only if its coercion to $E$ belongs to $L$. -/
@[simp, grind =]
theorem mem_sublattice_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Submodule ℤ E} {W : Submodule ℝ E} {w : W} :
    w ∈ sublattice L W ↔ (w : E) ∈ L := Iff.rfl

/-- If $L \subseteq E$ has the discrete topology, then `LatticePolytope.sublattice L W` has the
discrete topology for every real subspace $W \subseteq E$. -/
instance instDiscreteTopologySublattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (W : Submodule ℝ E) :
    DiscreteTopology (sublattice L W) := by
  let f : sublattice L W → L := fun w ↦ ⟨(w.1 : E), w.2⟩
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  exact DiscreteTopology.of_continuous_injective
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) hf

private lemma exists_pos_nat_smul_mem_of_mem_span_rat {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module ℚ E] {L : Submodule ℤ E} {v : E} (hv : v ∈ Submodule.span ℚ (L : Set E)) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) • v ∈ L := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    exact ⟨1, Nat.one_pos, by simpa using hx⟩
  | zero =>
    exact ⟨1, Nat.one_pos, by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨n, hn, hnx⟩
    rcases ihy with ⟨m, hm, hmy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have h1 : ((m : ℕ) : ℝ) • ((n : ℝ) • x) ∈ L := by
      rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul]
      exact zsmul_mem hnx (m : ℤ)
    have h2 : ((n : ℕ) : ℝ) • ((m : ℝ) • y) ∈ L := by
      rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul]
      exact zsmul_mem hmy (n : ℤ)
    have heq : ((n * m : ℕ) : ℝ) • (x + y) =
        ((m : ℕ) : ℝ) • ((n : ℝ) • x) + ((n : ℕ) : ℝ) • ((m : ℝ) • y) := by
      rw [smul_add, smul_smul, smul_smul, Nat.cast_mul, mul_comm (m : ℝ) (n : ℝ)]
    rw [heq]
    exact Submodule.add_mem L h1 h2
  | smul q x _ ihx =>
    rcases ihx with ⟨n, hn, hnx⟩
    refine ⟨q.den * n, Nat.mul_pos q.pos hn, ?_⟩
    have hq : q • x = (q : ℝ) • x := (Rat.cast_smul_eq_qsmul ℝ q x).symm
    have hq0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hden : ((q.den * n : ℕ) : ℝ) * (q : ℝ) = (q.num : ℝ) * (n : ℝ) := by
      rw [Nat.cast_mul, Rat.cast_def]
      field_simp
    have heq : ((q.den * n : ℕ) : ℝ) • (q • x) = (q.num : ℤ) • ((n : ℝ) • x) := by
      rw [hq, smul_smul, hden, ← smul_smul, Int.cast_smul_eq_zsmul]
    rw [heq]
    exact zsmul_mem hnx q.num

private lemma vectorSpan_convexHull_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

/-- If $L \subseteq E$ is a discrete $\mathbb{Z}$-submodule and every generator in $S \subseteq E$
lies in $\mathrm{span}_{\mathbb{Q}}(L)$, then the induced sublattice
`LatticePolytope.sublattice L (vectorSpan ℝ (convexHull ℝ S))` is a full $\mathbb{Z}$-lattice in
`vectorSpan ℝ (convexHull ℝ S)`. -/
theorem isZLattice_sublattice_of_subset_span_rat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module ℚ E] (L : Submodule ℤ E)
    [DiscreteTopology L] {S : Set E} (hS : ∀ x ∈ S, x ∈ Submodule.span ℚ (L : Set E)) :
    IsZLattice ℝ (sublattice L (vectorSpan ℝ (convexHull ℝ S))) := by
  set W := vectorSpan ℝ (convexHull ℝ S)
  have hW : W = Submodule.span ℝ (S -ᵥ S) := by
    rw [← vectorSpan_def, ← vectorSpan_convexHull_eq]
  refine ⟨eq_top_iff.mpr ?_⟩
  have hmem : ∀ v : E, ∀ hv : v ∈ W,
      (⟨v, hv⟩ : W) ∈ Submodule.span ℝ (sublattice L W : Set W) := by
    intro v hv
    have hv' : v ∈ Submodule.span ℝ (S -ᵥ S) := hW ▸ hv
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      have hab : a -ᵥ b ∈ Submodule.span ℚ (L : Set E) := by
        rw [vsub_eq_sub]
        exact Submodule.sub_mem _ (hS a ha) (hS b hb)
      obtain ⟨n, hn, hnx⟩ := exists_pos_nat_smul_mem_of_mem_span_rat hab
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hsub : (n : ℝ) • (⟨a -ᵥ b, hv⟩ : W) ∈ sublattice L W := by
        rw [mem_sublattice_iff]
        exact hnx
      have hspan : (n : ℝ) • (⟨a -ᵥ b, hv⟩ : W) ∈
          Submodule.span ℝ (sublattice L W : Set W) :=
        Submodule.subset_span hsub
      simpa [smul_smul, inv_mul_cancel₀ hn0] using Submodule.smul_mem _ (n : ℝ)⁻¹ hspan
    | zero =>
      change (0 : W) ∈ Submodule.span ℝ (sublattice L W : Set W)
      exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      have hxW : x ∈ W := hW ▸ hx
      have hyW : y ∈ W := hW ▸ hy
      have hadd : (⟨x + y, hv⟩ : W) = ⟨x, hxW⟩ + ⟨y, hyW⟩ := rfl
      rw [hadd]
      exact Submodule.add_mem _ (ihx hxW) (ihy hyW)
    | smul c x hx ihx =>
      have hxW : x ∈ W := hW ▸ hx
      have hsmul : (⟨c • x, hv⟩ : W) = c • ⟨x, hxW⟩ := rfl
      rw [hsmul]
      exact Submodule.smul_mem _ c (ihx hxW)
  rintro ⟨v, hv⟩ -
  exact hmem v hv

/-- For any subset $S \subseteq \mathbb{R}^\iota$ of points with rational coordinates, the induced
sublattice `sublattice (stdLattice ι) (vectorSpan ℝ (convexHull ℝ S))` is a full
$\mathbb{Z}$-lattice in `vectorSpan ℝ (convexHull ℝ S)`. -/
theorem isZLattice_sublattice_stdLattice_of_rat {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℝ ι)} (hS : ∀ x ∈ S, ∀ i, x i ∈ Set.range ((↑) : ℚ → ℝ)) :
    IsZLattice ℝ (sublattice (stdLattice ι) (vectorSpan ℝ (convexHull ℝ S))) := by
  refine isZLattice_sublattice_of_subset_span_rat (stdLattice ι) fun x hx ↦ ?_
  rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨q, hqi⟩ := hS x hx i
  have hb : EuclideanSpace.basisFun ι ℝ i ∈ (stdLattice ι : Set (EuclideanSpace ℝ ι)) := by
    rw [SetLike.mem_coe, stdLattice_def]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hsmul : (EuclideanSpace.basisFun ι ℝ).repr x i • EuclideanSpace.basisFun ι ℝ i =
      q • EuclideanSpace.basisFun ι ℝ i := by
    rw [EuclideanSpace.basisFun_repr, ← hqi, Rat.cast_smul_eq_qsmul ℝ q]
  rw [hsmul]
  exact Submodule.smul_mem _ q (Submodule.subset_span hb)

end Sublattice

/-! ### Intrinsic relative volume and invariances -/

section RelativeVolume

private lemma vectorSpan_vadd_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) (P : Set E) :
    vectorSpan ℝ (v +ᵥ P) = vectorSpan ℝ P := by
  rw [vectorSpan_def, vectorSpan_def]
  congr 1
  ext y
  simp only [Set.mem_vsub, Set.mem_vadd_set, vadd_eq_add, vsub_eq_sub]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, by abel⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨v + a, ⟨a, ha, rfl⟩, v + b, ⟨b, hb, rfl⟩, by abel⟩

private lemma vectorSpan_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Set E) {r : ℝ} (hr : r ≠ 0) :
    vectorSpan ℝ (r • P) = vectorSpan ℝ P := by
  rw [vectorSpan_def, vectorSpan_def]
  have hvsub : (r • P) -ᵥ (r • P) = r • (P -ᵥ P) := by
    ext y
    simp only [Set.mem_vsub, Set.mem_smul_set, vsub_eq_sub]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, smul_sub r a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨r • a, ⟨a, ha, rfl⟩, r • b, ⟨b, hb, rfl⟩, (smul_sub r a b).symm⟩
  rw [hvsub]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ r (Submodule.subset_span hx)
  · intro x hx
    have hx' : x = r⁻¹ • (r • x) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [hx']
    exact Submodule.smul_mem _ r⁻¹ (Submodule.subset_span ⟨x, hx, rfl⟩)

private lemma exists_isZLattice_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) {W₁ W₂ : Submodule ℝ E} (hW : W₁ = W₂) :
    (∃ _ : DiscreteTopology (sublattice L W₁), IsZLattice ℝ (sublattice L W₁)) ↔
      (∃ _ : DiscreteTopology (sublattice L W₂), IsZLattice ℝ (sublattice L W₂)) := by
  subst hW
  rfl

private lemma measureReal_div_covolume_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {W₁ W₂ : Submodule ℝ E} (hW : W₁ = W₂)
    [DiscreteTopology (sublattice L W₂)] [IsZLattice ℝ (sublattice L W₂)]
    {S₁ S₂ : Set E} (hS : S₁ = S₂) :
    MeasureTheory.Measure.real MeasureTheory.volume (W₁.subtype ⁻¹' S₁) /
        ZLattice.covolume (sublattice L W₁) =
      MeasureTheory.Measure.real MeasureTheory.volume (W₂.subtype ⁻¹' S₂) /
        ZLattice.covolume (sublattice L W₂) := by
  subst hW
  subst hS
  rfl

/-- The intrinsic relative volume of a subset $P \subseteq E$ with respect to a
$\mathbb{Z}$-submodule $L \subseteq E$. When $P$ is nonempty and $L \cap \mathrm{vectorSpan}(P)$ is
a full $\mathbb{Z}$-lattice in $W = \mathrm{vectorSpan}_{\mathbb{R}}(P)$, this equals the
$W$-Lebesgue volume of $(P - x_0) \cap W$ ($x_0 \in \mathrm{affineSpan}_{\mathbb{R}}(P)$) divided
by the covolume of $L \cap W$; otherwise it is $0$. -/
noncomputable def relativeVolume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (P : Set E) : ℝ :=
  @dite ℝ
    (P.Nonempty ∧
      ∃ _ : DiscreteTopology (sublattice L (vectorSpan ℝ P)),
        IsZLattice ℝ (sublattice L (vectorSpan ℝ P)))
    (Classical.propDecidable _)
    (fun h ↦
      let x₀ := h.1.some
      let W := vectorSpan ℝ P
      have : DiscreteTopology (sublattice L W) := h.2.choose
      have : IsZLattice ℝ (sublattice L W) := h.2.choose_spec
      MeasureTheory.Measure.real MeasureTheory.volume (W.subtype ⁻¹' ((-x₀) +ᵥ P)) /
        ZLattice.covolume (sublattice L W))
    (fun _ ↦ 0)

/-- Definitional characterization of `LatticePolytope.relativeVolume`. -/
theorem relativeVolume_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (P : Set E) :
    relativeVolume L P =
      @dite ℝ
        (P.Nonempty ∧
          ∃ _ : DiscreteTopology (sublattice L (vectorSpan ℝ P)),
            IsZLattice ℝ (sublattice L (vectorSpan ℝ P)))
        (Classical.propDecidable _)
        (fun h ↦
          let x₀ := h.1.some
          let W := vectorSpan ℝ P
          have : DiscreteTopology (sublattice L W) := h.2.choose
          have : IsZLattice ℝ (sublattice L W) := h.2.choose_spec
          MeasureTheory.Measure.real MeasureTheory.volume (W.subtype ⁻¹' ((-x₀) +ᵥ P)) /
            ZLattice.covolume (sublattice L W))
        (fun _ ↦ 0) := rfl

/-- The intrinsic relative volume of any subset $P \subseteq E$ is nonnegative. -/
theorem relativeVolume_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (P : Set E) :
    0 ≤ relativeVolume L P := by
  classical
  rw [relativeVolume_def]
  by_cases h : P.Nonempty ∧
      ∃ _ : DiscreteTopology (sublattice L (vectorSpan ℝ P)),
        IsZLattice ℝ (sublattice L (vectorSpan ℝ P))
  · rw [dite_eq_left h]
    exact div_nonneg measureReal_nonneg ENNReal.toReal_nonneg
  · rw [dite_eq_right h]

/-- The intrinsic relative volume of the empty set is $0$. -/
@[simp]
theorem relativeVolume_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) :
    relativeVolume L (∅ : Set E) = 0 := by
  rw [relativeVolume_def, dite_eq_right (by simp)]

/-- Base-point independence across $\mathrm{affineSpan}_{\mathbb{R}}(P)$: for any
$x_0 \in \mathrm{affineSpan}_{\mathbb{R}}(P)$ when $L \cap \mathrm{vectorSpan}_{\mathbb{R}}(P)$
is a $\mathbb{Z}$-lattice, `LatticePolytope.relativeVolume L P` equals the $W$-Lebesgue volume of
$(-x_0 +ᵥ P) \cap W$ divided by the covolume of $L \cap W$. -/
theorem relativeVolume_eq_measureReal_div_covolume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {P : Set E} {x₀ : E} (hx₀ : x₀ ∈ affineSpan ℝ P)
    [DiscreteTopology (sublattice L (vectorSpan ℝ P))]
    [IsZLattice ℝ (sublattice L (vectorSpan ℝ P))] :
    relativeVolume L P =
      MeasureTheory.Measure.real MeasureTheory.volume
        ((vectorSpan ℝ P).subtype ⁻¹' ((-x₀) +ᵥ P)) /
        ZLattice.covolume (sublattice L (vectorSpan ℝ P)) := by
  have hne : P.Nonempty := by
    rw [← affineSpan_nonempty ℝ]
    exact ⟨x₀, hx₀⟩
  have hex : ∃ _ : DiscreteTopology (sublattice L (vectorSpan ℝ P)),
      IsZLattice ℝ (sublattice L (vectorSpan ℝ P)) := ⟨inferInstance, inferInstance⟩
  rw [relativeVolume_def, dite_eq_left ⟨hne, hex⟩]
  set W := vectorSpan ℝ P
  set x₁ := hne.some
  have hx₁ : x₁ ∈ affineSpan ℝ P := subset_affineSpan ℝ P hne.some_mem
  have hv : x₁ -ᵥ x₀ ∈ W := by
    change x₁ -ᵥ x₀ ∈ vectorSpan ℝ P
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx₁ hx₀
  let v : W := ⟨x₁ -ᵥ x₀, hv⟩
  have hpre : W.subtype ⁻¹' ((-x₀) +ᵥ P) = v +ᵥ (W.subtype ⁻¹' ((-x₁) +ᵥ P)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_vadd_set, Submodule.coe_subtype, vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, hpw⟩
      refine ⟨-v + w, ⟨p, hp, ?_⟩, add_neg_cancel_left v w⟩
      simp only [Submodule.coe_neg, Submodule.coe_add, v, vsub_eq_sub]
      have hpw' : (w : E) = -x₀ + p := hpw.symm
      rw [hpw']
      abel
    · rintro ⟨u, ⟨p, hp, hpu⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      simp only [Submodule.coe_add, v, vsub_eq_sub]
      have hpu' : (u : E) = -x₁ + p := hpu.symm
      rw [hpu']
      abel
  rw [hpre]
  dsimp only [MeasureTheory.Measure.real]
  rw [measure_vadd]

/-- When $0 \in \mathrm{affineSpan}_{\mathbb{R}}(P)$ and
$L \cap \mathrm{vectorSpan}_{\mathbb{R}}(P)$ is a $\mathbb{Z}$-lattice,
`LatticePolytope.relativeVolume L P` equals
$\mathrm{vol}_W(P \cap W) / \mathrm{covol}(L \cap W)$. -/
theorem relativeVolume_eq_of_zero_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {P : Set E} (h0 : (0 : E) ∈ affineSpan ℝ P)
    [DiscreteTopology (sublattice L (vectorSpan ℝ P))]
    [IsZLattice ℝ (sublattice L (vectorSpan ℝ P))] :
    relativeVolume L P =
      MeasureTheory.Measure.real MeasureTheory.volume ((vectorSpan ℝ P).subtype ⁻¹' P) /
        ZLattice.covolume (sublattice L (vectorSpan ℝ P)) := by
  rw [relativeVolume_eq_measureReal_div_covolume L h0, neg_zero, zero_vadd]

/-- Translation invariance of `LatticePolytope.relativeVolume`:
$\mathrm{relVol}_L(v + P) = \mathrm{relVol}_L(P)$ for every $v \in E$. -/
@[simp]
theorem relativeVolume_vadd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (v : E) (P : Set E) :
    relativeVolume L (v +ᵥ P) = relativeVolume L P := by
  by_cases hP : P.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hP
    have hW : vectorSpan ℝ (v +ᵥ P) = vectorSpan ℝ P := vectorSpan_vadd_eq v P
    by_cases hlat : ∃ _ : DiscreteTopology (sublattice L (vectorSpan ℝ P)),
        IsZLattice ℝ (sublattice L (vectorSpan ℝ P))
    · obtain ⟨hdisc, hzl⟩ := hlat
      obtain ⟨hdisc', hzl'⟩ := (exists_isZLattice_congr L hW).mpr ⟨hdisc, hzl⟩
      rw [relativeVolume_eq_measureReal_div_covolume L
          (subset_affineSpan ℝ (v +ᵥ P) (Set.vadd_mem_vadd_set hx₀)),
        relativeVolume_eq_measureReal_div_covolume L (subset_affineSpan ℝ P hx₀)]
      have hvadd : (-(v +ᵥ x₀)) +ᵥ (v +ᵥ P) = (-x₀) +ᵥ P := by
        ext y
        simp only [Set.mem_vadd_set, vadd_eq_add]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨p, hp, by abel⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨v + p, ⟨p, hp, rfl⟩, by abel⟩
      exact measureReal_div_covolume_congr L hW hvadd
    · have hlat' : ¬ ∃ _ : DiscreteTopology (sublattice L (vectorSpan ℝ (v +ᵥ P))),
          IsZLattice ℝ (sublattice L (vectorSpan ℝ (v +ᵥ P))) :=
        fun h ↦ hlat ((exists_isZLattice_congr L hW).mp h)
      rw [relativeVolume_def, dite_eq_right (fun h ↦ hlat' h.2),
        relativeVolume_def, dite_eq_right (fun h ↦ hlat h.2)]
  · rw [Set.not_nonempty_iff_eq_empty] at hP
    subst hP
    simp

/-- Homogeneous scaling of `LatticePolytope.relativeVolume` under nonzero real scalars:
$\mathrm{relVol}_L(r P) = |r|^{\dim_{\mathrm{aff}}(P)} \mathrm{relVol}_L(P)$. -/
theorem relativeVolume_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (P : Set E) {r : ℝ} (hr : r ≠ 0) :
    relativeVolume L (r • P) =
      |r| ^ Module.finrank ℝ (vectorSpan ℝ P) * relativeVolume L P := by
  have hW : vectorSpan ℝ (r • P) = vectorSpan ℝ P := vectorSpan_smul_eq P hr
  by_cases hP : P.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hP
    by_cases hlat : ∃ _ : DiscreteTopology (sublattice L (vectorSpan ℝ P)),
        IsZLattice ℝ (sublattice L (vectorSpan ℝ P))
    · obtain ⟨hdisc, hzl⟩ := hlat
      obtain ⟨hdisc', hzl'⟩ := (exists_isZLattice_congr L hW).mpr ⟨hdisc, hzl⟩
      rw [relativeVolume_eq_measureReal_div_covolume L
          (subset_affineSpan ℝ (r • P) (Set.smul_mem_smul_set hx₀)),
        relativeVolume_eq_measureReal_div_covolume L (subset_affineSpan ℝ P hx₀)]
      have hsmul_set : (-(r • x₀)) +ᵥ (r • P) = r • ((-x₀) +ᵥ P) := by
        ext y
        simp only [Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨-x₀ + p, ⟨p, hp, rfl⟩, by rw [smul_add, smul_neg]⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨r • p, ⟨p, hp, rfl⟩, by rw [smul_add, smul_neg]⟩
      have hcongr := measureReal_div_covolume_congr L hW hsmul_set
      rw [hcongr]
      set W := vectorSpan ℝ P
      have hpre_smul : W.subtype ⁻¹' (r • ((-x₀) +ᵥ P)) = r • (W.subtype ⁻¹' ((-x₀) +ᵥ P)) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hr, Submodule.coe_subtype,
          SetLike.val_smul]
      rw [hpre_smul, Measure.real, Measure.addHaar_smul MeasureTheory.volume r _, abs_pow,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg r) _), Measure.real,
        mul_div_assoc]
    · have hlat' : ¬ ∃ _ : DiscreteTopology (sublattice L (vectorSpan ℝ (r • P))),
          IsZLattice ℝ (sublattice L (vectorSpan ℝ (r • P))) :=
        fun h ↦ hlat ((exists_isZLattice_congr L hW).mp h)
      rw [relativeVolume_def, dite_eq_right (fun h ↦ hlat' h.2),
        relativeVolume_def, dite_eq_right (fun h ↦ hlat h.2), mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty] at hP
    subst hP
    simp

/-- Point-reflection invariance of `LatticePolytope.relativeVolume`:
$\mathrm{relVol}_L(-P) = \mathrm{relVol}_L(P)$. -/
@[simp]
theorem relativeVolume_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (P : Set E) :
    relativeVolume L (-P) = relativeVolume L P := by
  have hneg : -P = (-1 : ℝ) • P := by ext x; simp
  rw [hneg, relativeVolume_smul L P (by norm_num), abs_neg, abs_one, one_pow, one_mul]

/-- The intrinsic relative volume of any singleton $\{x_0\} \subseteq E$ equals $1$. -/
@[simp]
theorem relativeVolume_singleton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (x₀ : E) :
    relativeVolume L ({x₀} : Set E) = 1 := by
  set P : Set E := {x₀}
  set W := vectorSpan ℝ P
  have hW : W = ⊥ := vectorSpan_singleton ℝ x₀
  have hsub : Subsingleton W := hW ▸ inferInstanceAs (Subsingleton (⊥ : Submodule ℝ E))
  have hsubL : Subsingleton (sublattice L W) := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hdisc : DiscreteTopology (sublattice L W) := Finite.instDiscreteTopology
  have hzl : IsZLattice ℝ (sublattice L W) :=
    ⟨eq_top_iff.mpr fun w _ ↦ by rw [Subsingleton.elim w 0]; exact Submodule.zero_mem _⟩
  rw [relativeVolume_eq_measureReal_div_covolume L (subset_affineSpan ℝ P (Set.mem_singleton x₀))]
  have huniv_pre : W.subtype ⁻¹' ((-x₀) +ᵥ P) = (Set.univ : Set W) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_vadd_set, P, Set.mem_singleton_iff, vadd_eq_add,
      Submodule.coe_subtype, Set.mem_univ, iff_true]
    exact ⟨x₀, rfl, by rw [Subsingleton.elim w 0, ZeroMemClass.coe_zero, neg_add_cancel]⟩
  have hfd : IsAddFundamentalDomain (sublattice L W) (Set.univ : Set W) MeasureTheory.volume := by
    refine IsAddFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet fun x ↦ ?_
    refine ⟨0, Set.mem_univ _, fun y _ ↦ Subsingleton.elim y 0⟩
  rw [huniv_pre, ZLattice.covolume_eq_measure_fundamentalDomain (sublattice L W)
    MeasureTheory.volume hfd]
  have hvol_pos : (0 : ℝ≥0∞) < MeasureTheory.volume (Set.univ : Set W) :=
    isOpen_univ.measure_pos MeasureTheory.volume Set.univ_nonempty
  have hvol_lt : MeasureTheory.volume (Set.univ : Set W) < ⊤ :=
    isCompact_univ.measure_lt_top
  have hvol_ne : MeasureTheory.Measure.real MeasureTheory.volume (Set.univ : Set W) ≠ 0 :=
    (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne).ne'
  exact div_self hvol_ne

/-- Any nonempty bounded convex subset $P \subseteq E$ whose direction subspace supports a full
sublattice of $L$ has strictly positive intrinsic relative volume. -/
theorem relativeVolume_pos_of_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] {P : Set E}
    (hP : P.Nonempty) (hPb : Bornology.IsBounded P) (hconv : Convex ℝ P)
    [IsZLattice ℝ (sublattice L (vectorSpan ℝ P))] :
    0 < relativeVolume L P := by
  obtain ⟨x₀, hx₀⟩ := hP
  set W := vectorSpan ℝ P
  rw [relativeVolume_eq_measureReal_div_covolume L (subset_affineSpan ℝ P hx₀)]
  set Q : Set W := W.subtype ⁻¹' ((-x₀) +ᵥ P)
  have hQ0 : (0 : W) ∈ Q := by
    rw [Set.mem_preimage, map_zero, Set.mem_vadd_set]
    exact ⟨x₀, hx₀, neg_add_cancel x₀⟩
  have hQconv : Convex ℝ Q := (hconv.vadd (-x₀)).linear_preimage W.subtype
  have hQspan : affineSpan ℝ Q = ⊤ := by
    rw [eq_top_iff]
    have hdir : vectorSpan ℝ Q = ⊤ := by
      have hmap : W ≤ Submodule.map W.subtype (vectorSpan ℝ Q) := by
        change vectorSpan ℝ P ≤ _
        rw [vectorSpan_def]
        refine Submodule.span_le.mpr ?_
        rintro v ⟨a, ha, b, hb, rfl⟩
        have haW : a - x₀ ∈ W := by
          change a - x₀ ∈ vectorSpan ℝ P
          rw [vectorSpan_def]
          exact Submodule.subset_span ⟨a, ha, x₀, hx₀, rfl⟩
        have hbW : b - x₀ ∈ W := by
          change b - x₀ ∈ vectorSpan ℝ P
          rw [vectorSpan_def]
          exact Submodule.subset_span ⟨b, hb, x₀, hx₀, rfl⟩
        have haQ : (⟨a - x₀, haW⟩ : W) ∈ Q := by
          rw [Set.mem_preimage, Submodule.coe_subtype, Set.mem_vadd_set]
          exact ⟨a, ha, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
        have hbQ : (⟨b - x₀, hbW⟩ : W) ∈ Q := by
          rw [Set.mem_preimage, Submodule.coe_subtype, Set.mem_vadd_set]
          exact ⟨b, hb, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
        refine ⟨⟨a - x₀, haW⟩ - ⟨b - x₀, hbW⟩, ?_, ?_⟩
        · change (⟨a - x₀, haW⟩ : W) - ⟨b - x₀, hbW⟩ ∈ vectorSpan ℝ Q
          rw [vectorSpan_def]
          exact Submodule.subset_span ⟨_, haQ, _, hbQ, rfl⟩
        · simp [vsub_eq_sub]
      rw [eq_top_iff]
      intro w _
      have hw : (w : E) ∈ Submodule.map W.subtype (vectorSpan ℝ Q) := hmap w.2
      rcases hw with ⟨u, hu, huw⟩
      rwa [← Subtype.ext huw]
    intro w _
    have hw : w -ᵥ (0 : W) ∈ (affineSpan ℝ Q).direction := by
      rw [direction_affineSpan, hdir]
      trivial
    simpa only [vsub_vadd] using
      AffineSubspace.vadd_mem_of_mem_direction hw (subset_affineSpan ℝ Q hQ0)
  obtain ⟨y, hy⟩ := (hQconv.interior_nonempty_iff_affineSpan_eq_top).mpr hQspan
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hQpos : (0 : ℝ≥0∞) < MeasureTheory.volume Q :=
    (Metric.measure_ball_pos MeasureTheory.volume y hε).trans_le
      (MeasureTheory.measure_mono (hball.trans interior_subset))
  have hQb : Bornology.IsBounded Q := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp (hPb.vadd (-x₀))
    rw [Metric.isBounded_iff_subset_closedBall (0 : W)]
    refine ⟨R, fun w hw ↦ ?_⟩
    simpa [Subtype.dist_eq] using hR hw
  have hQreal : 0 < MeasureTheory.Measure.real MeasureTheory.volume Q :=
    ENNReal.toReal_pos hQpos.ne' (hQb.measure_lt_top (μ := MeasureTheory.volume)).ne
  exact div_pos hQreal (ZLattice.covolume_pos (sublattice L W) MeasureTheory.volume)

end RelativeVolume

/-! ### Linear equivalence scaling and linear isometry invariance -/

section Invariance

private lemma vectorSpan_image_linearEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (e : E₁ ≃ₗ[ℝ] E₂) (P : Set E₁) :
    vectorSpan ℝ (e '' P) = Submodule.map e.toLinearMap (vectorSpan ℝ P) := by
  have hv : (e '' P) -ᵥ (e '' P) = (e : E₁ → E₂) '' (P -ᵥ P) := by
    ext y
    simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, map_sub e a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_sub e a b).symm⟩
  change Submodule.span ℝ ((e '' P) -ᵥ (e '' P)) =
    Submodule.map e.toLinearMap (Submodule.span ℝ (P -ᵥ P))
  rw [hv, Submodule.map_span]
  rfl

/-- Under a real linear equivalence $e : E_1 \simeq_{\mathbb{R}} E_2$ sending $L_1 \cap W_1$ into
$L_2$, the intrinsic relative volume scales by the inverse index of $L_1 \cap W_1$ inside
$e^{-1}(L_2) \cap W_1$:
$$
  \mathrm{relVol}_{L_1}(P)
  = \bigl[e^{-1}(L_2) \cap W_1 : L_1 \cap W_1\bigr]^{-1} \mathrm{relVol}_{L_2}(e(P)).
$$ -/
theorem relativeVolume_eq_inv_relIndex_mul_of_linearEquiv
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (P : Set E₁) (hP : P.Nonempty)
    [IsZLattice ℝ (sublattice L₁ (vectorSpan ℝ P))]
    [IsZLattice ℝ (sublattice L₂ (vectorSpan ℝ (e '' P)))]
    (hle : ∀ w ∈ sublattice L₁ (vectorSpan ℝ P), e (w : E₁) ∈ L₂) :
    relativeVolume L₁ P =
      ((sublattice L₁ (vectorSpan ℝ P)).toAddSubgroup.relIndex
        (sublattice (Submodule.comap (e.toLinearMap.restrictScalars ℤ) L₂)
          (vectorSpan ℝ P)).toAddSubgroup : ℝ)⁻¹ *
        relativeVolume L₂ (e '' P) := by
  obtain ⟨x₀, hx₀⟩ := hP
  set W₁ := vectorSpan ℝ P
  set W₂ := vectorSpan ℝ (e '' P)
  have hW₂ : W₂ = Submodule.map e.toLinearMap W₁ := vectorSpan_image_linearEquiv e P
  let eW : W₁ ≃ₗ[ℝ] W₂ := (e.submoduleMap W₁).trans (LinearEquiv.ofEq _ _ hW₂.symm)
  let eW_cl : W₁ ≃L[ℝ] W₂ := eW.toContinuousLinearEquiv
  have heW_val : ∀ w : W₁, (eW_cl w : E₂) = e (w : E₁) := fun _ ↦ rfl
  let μ₂ : MeasureTheory.Measure W₂ :=
    MeasureTheory.Measure.map eW_cl (MeasureTheory.volume : MeasureTheory.Measure W₁)
  have hμ₂ : MeasureTheory.Measure.IsAddHaarMeasure μ₂ :=
    (eW_cl : W₁ ≃+ W₂).isAddHaarMeasure_map MeasureTheory.volume eW_cl.continuous
      eW_cl.symm.continuous
  let c : ℝ≥0 := MeasureTheory.Measure.addHaarScalarFactor μ₂ MeasureTheory.volume
  have hc_pos : 0 < c :=
    MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ₂ MeasureTheory.volume
  have hc_ne : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc_pos.ne'
  have hμ₂_eq : μ₂ = c • (MeasureTheory.volume : MeasureTheory.Measure W₂) :=
    MeasureTheory.Measure.isAddLeftInvariant_eq_smul μ₂ MeasureTheory.volume
  have hmp : MeasureTheory.MeasurePreserving eW_cl.toHomeomorph.toMeasurableEquiv
      MeasureTheory.volume μ₂ :=
    eW_cl.toHomeomorph.toMeasurableEquiv.measurable.measurePreserving MeasureTheory.volume
  set Q₁ : Set W₁ := W₁.subtype ⁻¹' ((-x₀) +ᵥ P)
  set Q₂ : Set W₂ := W₂.subtype ⁻¹' ((-e x₀) +ᵥ (e '' P))
  have hQ : Q₁ = eW_cl.toHomeomorph.toMeasurableEquiv ⁻¹' Q₂ := by
    ext w
    simp only [Q₁, Q₂, Set.mem_preimage, Set.mem_vadd_set, Submodule.coe_subtype,
      Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph, heW_val,
      vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, hpw⟩
      refine ⟨e p, ⟨p, hp, rfl⟩, ?_⟩
      rw [← map_neg e x₀, ← map_add e (-x₀) p, hpw]
    · rintro ⟨_, ⟨p, hp, rfl⟩, hpw⟩
      refine ⟨p, hp, e.injective ?_⟩
      rw [map_add e (-x₀) p, map_neg e x₀, hpw]
  have hvol_eq : MeasureTheory.Measure.real MeasureTheory.volume Q₁ =
      (c : ℝ) * MeasureTheory.Measure.real MeasureTheory.volume Q₂ := by
    rw [Measure.real, Measure.real, hQ, hmp.measure_preimage_equiv Q₂, hμ₂_eq,
      Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
  set M₁ : Submodule ℤ W₁ := sublattice L₁ W₁
  set M₂ : Submodule ℤ W₂ := sublattice L₂ W₂
  set M₁₂ : Submodule ℤ W₁ :=
    sublattice (Submodule.comap (e.toLinearMap.restrictScalars ℤ) L₂) W₁
  have hM₁₂ : M₁₂ = ZLattice.comap ℝ M₂ eW_cl.toLinearMap := by
    ext w
    simp only [M₁₂, M₂, mem_sublattice_iff, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe]
    rfl
  have hdisc₁₂ : DiscreteTopology M₁₂ := hM₁₂ ▸ inferInstance
  have hzl₁₂ : IsZLattice ℝ M₁₂ :=
    ⟨by rw [hM₁₂]; exact (instIsZLatticeComap ℝ M₂ eW_cl).span_top⟩
  have hcov_comap : ZLattice.covolume M₁₂ MeasureTheory.volume = ZLattice.covolume M₂ μ₂ := by
    rw [hM₁₂]
    exact ZLattice.covolume_comap M₂ μ₂ MeasureTheory.volume hmp
  have hcov_smul : ZLattice.covolume M₂ μ₂ =
      (c : ℝ) * ZLattice.covolume M₂ MeasureTheory.volume := by
    have : Module.Free ℤ M₂ := ZLattice.module_free ℝ M₂
    let b₂ := Module.Free.chooseBasis ℤ M₂
    rw [ZLattice.covolume_eq_measure_fundamentalDomain M₂ μ₂
        (ZLattice.isAddFundamentalDomain b₂ μ₂),
      ZLattice.covolume_eq_measure_fundamentalDomain M₂ MeasureTheory.volume
        (ZLattice.isAddFundamentalDomain b₂ MeasureTheory.volume),
      Measure.real, Measure.real, hμ₂_eq, Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul,
      ENNReal.coe_toReal]
  have hcov_rel : ZLattice.covolume M₁ MeasureTheory.volume /
      ZLattice.covolume M₁₂ MeasureTheory.volume =
      (M₁.toAddSubgroup.relIndex M₁₂.toAddSubgroup : ℝ) :=
    ZLattice.covolume_div_covolume_eq_relIndex' M₁ M₁₂ hle
  have hcov₁₂_ne : ZLattice.covolume M₁₂ MeasureTheory.volume ≠ 0 :=
    ZLattice.covolume_ne_zero M₁₂ MeasureTheory.volume
  have hcov₁_eq : ZLattice.covolume M₁ MeasureTheory.volume =
      (M₁.toAddSubgroup.relIndex M₁₂.toAddSubgroup : ℝ) *
        ((c : ℝ) * ZLattice.covolume M₂ MeasureTheory.volume) := by
    rw [← hcov_smul, ← hcov_comap, ← hcov_rel, div_mul_cancel₀ _ hcov₁₂_ne]
  rw [relativeVolume_eq_measureReal_div_covolume L₁ (subset_affineSpan ℝ P hx₀),
    relativeVolume_eq_measureReal_div_covolume L₂
      (subset_affineSpan ℝ (e '' P) (Set.mem_image_of_mem e hx₀))]
  change MeasureTheory.Measure.real MeasureTheory.volume Q₁ /
      ZLattice.covolume M₁ MeasureTheory.volume =
    (M₁.toAddSubgroup.relIndex M₁₂.toAddSubgroup : ℝ)⁻¹ *
      (MeasureTheory.Measure.real MeasureTheory.volume Q₂ /
        ZLattice.covolume M₂ MeasureTheory.volume)
  rw [hvol_eq, hcov₁_eq]
  field_simp [hc_ne]

/-- Linear isometry invariance of `LatticePolytope.relativeVolume`: any linear isometry equivalence
$e : E_1 \simeq_{\mathrm{li}} E_2$ mapping $L_1$ bijectively onto $L_2$ preserves relative
volumes of arbitrary subsets. -/
theorem relativeVolume_image_linearIsometryEquiv
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (P : Set E₁) (he : ∀ x, x ∈ L₁ ↔ e x ∈ L₂) :
    relativeVolume L₂ (e '' P) = relativeVolume L₁ P := by
  by_cases hP : P.Nonempty
  · set W₁ := vectorSpan ℝ P
    set W₂ := vectorSpan ℝ (e '' P)
    have hW₂ : W₂ = Submodule.map e.toLinearMap W₁ :=
      vectorSpan_image_linearEquiv e.toLinearEquiv P
    let eW : W₁ ≃ₗ[ℝ] W₂ :=
      (e.toLinearEquiv.submoduleMap W₁).trans (LinearEquiv.ofEq _ _ hW₂.symm)
    let eW_cl : W₁ ≃L[ℝ] W₂ := eW.toContinuousLinearEquiv
    have hcomap : sublattice L₁ W₁ = ZLattice.comap ℝ (sublattice L₂ W₂) eW_cl.toLinearMap := by
      ext w
      simp [he]
      rfl
    by_cases hzl₁ : IsZLattice ℝ (sublattice L₁ W₁)
    · have hzl₂ : IsZLattice ℝ (sublattice L₂ W₂) := by
        have hcomap₂ : sublattice L₂ W₂ =
            ZLattice.comap ℝ (sublattice L₁ W₁) eW_cl.symm.toLinearMap := by
          ext w
          have h1 : (eW_cl (eW_cl.symm w) : E₂) = (w : E₂) :=
            congrArg Subtype.val (eW_cl.apply_symm_apply w)
          have hsymm : (eW_cl.symm w : E₁) = e.symm (w : E₂) := by
            apply e.injective
            rw [e.apply_symm_apply]
            exact h1
          simp only [mem_sublattice_iff]
          change (w : E₂) ∈ L₂ ↔ (eW_cl.symm w : E₁) ∈ L₁
          rw [hsymm, he (e.symm (w : E₂)), e.apply_symm_apply]
        exact ⟨by
          rw [hcomap₂]
          exact (instIsZLatticeComap ℝ (sublattice L₁ W₁) eW_cl.symm).span_top⟩
      have hsub_eq : sublattice L₁ W₁ =
          sublattice (Submodule.comap (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) L₂) W₁ := by
        ext w
        simp [he]
      have hrel := relativeVolume_eq_inv_relIndex_mul_of_linearEquiv e.toLinearEquiv L₁ L₂ P hP
        fun w hw ↦ (he (w : E₁)).mp hw
      rw [← hsub_eq, AddSubgroup.relIndex_self, Nat.cast_one, inv_one, one_mul] at hrel
      exact hrel.symm
    · have hzl₂ : ¬ IsZLattice ℝ (sublattice L₂ W₂) := by
        intro h2
        apply hzl₁
        exact ⟨by rw [hcomap]; exact (instIsZLatticeComap ℝ (sublattice L₂ W₂) eW_cl).span_top⟩
      rw [relativeVolume_def, dite_eq_right (fun h ↦ hzl₂ h.2.choose_spec),
        relativeVolume_def, dite_eq_right (fun h ↦ hzl₁ h.2.choose_spec)]
  · rw [Set.not_nonempty_iff_eq_empty] at hP
    subst hP
    simp

end Invariance

/-! ### Ehrhart leading-coefficient density for compact convex sets -/

section EhrhartDensity

private lemma subset_vectorSpan_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (h0 : (0 : E) ∈ P) : P ⊆ (vectorSpan ℝ P : Set E) := by
  intro x hx
  rw [vectorSpan_def]
  simpa using Submodule.subset_span (Set.vsub_mem_vsub hx h0)

private lemma volume_interior_eq_of_convex_sub {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasureSpace W] [BorelSpace W]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure W)]
    {Q : Set W} (hQ : Convex ℝ Q) :
    MeasureTheory.volume (interior Q) = MeasureTheory.volume Q := by
  apply le_antisymm (MeasureTheory.measure_mono interior_subset)
  have hsub : Q ⊆ interior Q ∪ frontier Q := fun x hx ↦ by
    by_cases hxi : x ∈ interior Q
    · exact Or.inl hxi
    · exact Or.inr ⟨subset_closure hx, hxi⟩
  exact (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans_eq
    (by rw [hQ.addHaar_frontier MeasureTheory.volume, add_zero]))

private lemma volume_real_interior_eq_of_convex_sub {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasureSpace W] [BorelSpace W]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure W)]
    {Q : Set W} (hQ : Convex ℝ Q) :
    MeasureTheory.Measure.real MeasureTheory.volume (interior Q) =
      MeasureTheory.Measure.real MeasureTheory.volume Q := by
  rw [Measure.real, Measure.real, volume_interior_eq_of_convex_sub hQ]

private lemma volume_real_closure_eq_of_convex_sub {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasureSpace W] [BorelSpace W]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure W)]
    {Q : Set W} (hQ : Convex ℝ Q) :
    MeasureTheory.Measure.real MeasureTheory.volume (closure Q) =
      MeasureTheory.Measure.real MeasureTheory.volume Q := by
  rw [Measure.real, Measure.real]
  congr 1
  refine le_antisymm ?_ (MeasureTheory.measure_mono subset_closure)
  rw [closure_eq_interior_union_frontier]
  exact (MeasureTheory.measure_union_le _ _).trans_eq
    (by rw [hQ.addHaar_frontier MeasureTheory.volume, add_zero,
      volume_interior_eq_of_convex_sub hQ])

private lemma sum_zsmul_basisFun_apply {ι : Type*} [Fintype ι] (z : ι → ℤ) (i : ι) :
    (∑ j, (z j : ℝ) • EuclideanSpace.basisFun ι ℝ j) i = (z i : ℝ) := by
  classical
  rw [← EuclideanSpace.basisFun_repr, map_sum, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single i]
  · rw [map_smul, OrthonormalBasis.repr_self]
    simp
  · intro j _ hj
    rw [map_smul, OrthonormalBasis.repr_self]
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Asymptotic Ehrhart lattice-point density for compact convex sets containing $0$:
for every compact convex set $P \subseteq \mathbb{R}^\iota$ with $0 \in P$ whose induced
sublattice $L_W = \mathbb{Z}^\iota \cap \mathrm{vectorSpan}_{\mathbb{R}}(P)$ is a full
$\mathbb{Z}$-lattice in $W = \mathrm{vectorSpan}_{\mathbb{R}}(P)$,
$$
  \lim_{q \to \infty} \frac{|q P \cap \mathbb{Z}^\iota|}{q^{\dim_{\mathrm{aff}}(P)}}
  = \mathrm{relVol}_{\mathbb{Z}^\iota}(P).
$$ -/
theorem tendsto_ehrCount_div_pow_relativeVolume {ι : Type*} [Fintype ι]
    {P : Set (EuclideanSpace ℝ ι)} (hcomp : IsCompact P) (hconv : Convex ℝ P)
    (h0 : (0 : EuclideanSpace ℝ ι) ∈ P)
    [IsZLattice ℝ (sublattice (stdLattice ι) (vectorSpan ℝ P))] :
    Filter.Tendsto
      (fun q : ℕ ↦
        (Nat.card
          {z : ι → ℤ |
            (∑ i, (z i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ (q : ℝ) • P} : ℝ) /
          (q : ℝ) ^ Module.finrank ℝ (vectorSpan ℝ P))
      Filter.atTop (nhds (relativeVolume (stdLattice ι) P)) := by
  set W := vectorSpan ℝ P
  set M : Submodule ℤ W := sublattice (stdLattice ι) W
  set Q : Set W := W.subtype ⁻¹' P
  have hPW : P ⊆ (W : Set (EuclideanSpace ℝ ι)) := subset_vectorSpan_of_zero_mem h0
  have hQcomp : IsCompact Q :=
    isometry_subtype_coe.isClosedEmbedding.isCompact_preimage hcomp
  have hQb : Bornology.IsBounded Q := hQcomp.isBounded
  have hQconv : Convex ℝ Q := hconv.linear_preimage W.subtype
  rw [relativeVolume_eq_of_zero_mem (stdLattice ι) (subset_affineSpan ℝ P h0)]
  have hint_lim : Tendsto
      (fun q : ℕ ↦
        (Nat.card (interior Q ∩ (q : ℝ)⁻¹ • (M : Set W) : Set W) : ℝ) /
          (q : ℝ) ^ Module.finrank ℝ W)
      atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume Q / ZLattice.covolume M)) := by
    rw [← volume_real_interior_eq_of_convex_sub hQconv]
    exact ZLattice.covolume.tendsto_card_div_pow' M (hQb.subset interior_subset)
      isOpen_interior.measurableSet
      (measure_mono_null frontier_interior_subset (hQconv.addHaar_frontier MeasureTheory.volume))
  have hcl_lim : Tendsto
      (fun q : ℕ ↦
        (Nat.card (closure Q ∩ (q : ℝ)⁻¹ • (M : Set W) : Set W) : ℝ) /
          (q : ℝ) ^ Module.finrank ℝ W)
      atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume Q / ZLattice.covolume M)) := by
    rw [← volume_real_closure_eq_of_convex_sub hQconv]
    exact ZLattice.covolume.tendsto_card_div_pow' M hQb.closure
      isClosed_closure.measurableSet
      (measure_mono_null frontier_closure_subset (hQconv.addHaar_frontier MeasureTheory.volume))
  have hQ_lim : Tendsto
      (fun q : ℕ ↦
        (Nat.card (Q ∩ (q : ℝ)⁻¹ • (M : Set W) : Set W) : ℝ) /
          (q : ℝ) ^ Module.finrank ℝ W)
      atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume Q / ZLattice.covolume M)) := by
    have hfin_cl : ∀ q : ℕ, (closure Q ∩ (q : ℝ)⁻¹ • (M : Set W) : Set W).Finite := by
      intro q
      rcases eq_or_ne (q : ℝ) 0 with hq0 | hq0
      · have hsub0 : closure Q ∩ (q : ℝ)⁻¹ • (M : Set W) ⊆ ({0} : Set W) := by
          rintro w ⟨_, m, _, rfl⟩
          simp [hq0]
        exact (Set.finite_singleton 0).subset hsub0
      · have : Module.Free ℤ M := ZLattice.module_free ℝ M
        let bM := Module.Free.chooseBasis ℤ M
        have hqb : Bornology.IsBounded ((q : ℝ) • closure Q) := by
          obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : W)).mp hQb.closure
          rw [Metric.isBounded_iff_subset_closedBall (0 : W)]
          refine ⟨|(q : ℝ)| * max R 0, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          have hw' : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hw'.trans (le_max_left R 0)) (abs_nonneg _)
        have hfinM : (((q : ℝ) • closure Q) ∩ (M : Set W)).Finite := by
          rw [← bM.ofZLatticeBasis_span ℝ]
          exact ZSpan.setFinite_inter (bM.ofZLatticeBasis ℝ) hqb
        have hsub : closure Q ∩ (q : ℝ)⁻¹ • (M : Set W) ⊆
            ((q : ℝ)⁻¹ • ·) '' (((q : ℝ) • closure Q) ∩ (M : Set W)) := by
          rintro w ⟨hwQ, m, hmM, rfl⟩
          refine ⟨m, ⟨⟨(q : ℝ)⁻¹ • m, hwQ, ?_⟩, hmM⟩, rfl⟩
          dsimp only
          rw [smul_inv_smul₀ hq0]
        exact (hfinM.image ((q : ℝ)⁻¹ • ·)).subset hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hint_lim hcl_lim
      (Eventually.of_forall fun q ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
      (Eventually.of_forall fun q ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    · exact Nat.card_mono (hQcomp.isClosed.closure_eq ▸ hfin_cl q)
        (Set.inter_subset_inter_left _ interior_subset)
    · exact Nat.card_mono (hfin_cl q) (Set.inter_subset_inter_left _ subset_closure)
  refine hQ_lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hsum_mem : ∀ z : ι → ℤ,
      (∑ i, (z i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ stdLattice ι := fun z ↦
    Submodule.sum_mem _ fun i _ ↦ by
      rw [Int.cast_smul_eq_zsmul]
      exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) (z i)
  have hmL_of : ∀ w : ↥(Q ∩ (q : ℝ)⁻¹ • (M : Set W)),
      (((q : ℝ) • w.1 : W) : EuclideanSpace ℝ ι) ∈ stdLattice ι := by
    intro w
    rcases w.2.2 with ⟨m₀, hm₀, hm₀w⟩
    have hm_eq : (q : ℝ) • w.1 = m₀ := by
      rw [← hm₀w, smul_inv_smul₀ hq0]
    exact hm_eq ▸ hm₀
  let zOf : ↥(Q ∩ (q : ℝ)⁻¹ • (M : Set W)) → ι → ℤ := fun w i ↦
    (mem_stdLattice_iff.mp (hmL_of w) i).choose
  have hzOf_spec : ∀ w i,
      (zOf w i : ℝ) = (((q : ℝ) • w.1 : W) : EuclideanSpace ℝ ι) i := fun w i ↦
    (mem_stdLattice_iff.mp (hmL_of w) i).choose_spec
  have hzOf_sum : ∀ w,
      (∑ i, (zOf w i : ℝ) • EuclideanSpace.basisFun ι ℝ i) =
        (((q : ℝ) • w.1 : W) : EuclideanSpace ℝ ι) := by
    intro w
    conv_rhs =>
      rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (((q : ℝ) • w.1 : W) : EuclideanSpace ℝ ι)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_repr, hzOf_spec w i]
  let toW : {z : ι → ℤ | (∑ i, (z i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ (q : ℝ) • P} →
      ↥(Q ∩ (q : ℝ)⁻¹ • (M : Set W)) := fun z ↦
    have hxz : (∑ i, (z.1 i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ (q : ℝ) • P := z.2
    have hxp : (q : ℝ)⁻¹ • (∑ i, (z.1 i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ P :=
      (Set.mem_smul_set_iff_inv_smul_mem₀ hq0 P _).mp hxz
    have hxW : (∑ i, (z.1 i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ W := by
      have : (q : ℝ) • ((q : ℝ)⁻¹ • (∑ i, (z.1 i : ℝ) • EuclideanSpace.basisFun ι ℝ i)) ∈ W :=
        W.smul_mem (q : ℝ) (hPW hxp)
      rwa [smul_inv_smul₀ hq0] at this
    ⟨(q : ℝ)⁻¹ • ⟨_, hxW⟩,
      ⟨by simpa [Q] using hxp, ⟨⟨_, hxW⟩, hsum_mem z.1, rfl⟩⟩⟩
  let fromW : ↥(Q ∩ (q : ℝ)⁻¹ • (M : Set W)) →
      {z : ι → ℤ | (∑ i, (z i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ (q : ℝ) • P} := fun w ↦
    ⟨zOf w, by
      change (∑ i, (zOf w i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ (q : ℝ) • P
      rw [hzOf_sum w]
      exact ⟨(w.1 : EuclideanSpace ℝ ι), w.2.1, rfl⟩⟩
  have heq : {z : ι → ℤ | (∑ i, (z i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ (q : ℝ) • P} ≃
      ↥(Q ∩ (q : ℝ)⁻¹ • (M : Set W)) :=
    { toFun := toW
      invFun := fromW
      left_inv := fun z ↦ by
        ext i
        apply Int.cast_injective (α := ℝ)
        change (zOf (toW z) i : ℝ) = (z.1 i : ℝ)
        rw [hzOf_spec (toW z) i]
        have h1 : (((q : ℝ) • (toW z).1 : W) : EuclideanSpace ℝ ι) =
            ∑ j, (z.1 j : ℝ) • EuclideanSpace.basisFun ι ℝ j := by
          change (q : ℝ) • ((q : ℝ)⁻¹ •
            (∑ j, (z.1 j : ℝ) • EuclideanSpace.basisFun ι ℝ j)) = _
          rw [smul_inv_smul₀ hq0]
        rw [h1, sum_zsmul_basisFun_apply]
      right_inv := fun w ↦ by
        ext1
        apply Subtype.ext
        dsimp [toW, fromW]
        rw [hzOf_sum w]
        change (q : ℝ)⁻¹ • ((q : ℝ) • (w.1 : EuclideanSpace ℝ ι)) = (w.1 : EuclideanSpace ℝ ι)
        rw [inv_smul_smul₀ hq0] }
  rw [Nat.card_congr heq]

/-- Ehrhart lattice-point density in terms of `LatticePolytope.ehrCount`: for every compact
convex set $P \subseteq \mathbb{R}^\iota$ with $0 \in P$ whose induced sublattice
$\mathbb{Z}^\iota \cap \mathrm{vectorSpan}_{\mathbb{R}}(P)$ is a full $\mathbb{Z}$-lattice,
$\mathrm{ehr}_{\mathrm{ofLp}(P)}(q) / q^{\dim_{\mathrm{aff}}(P)} \to
\mathrm{relVol}_{\mathbb{Z}^\iota}(P)$ as $q \to \infty$. -/
theorem tendsto_ehrCount_ofLp_div_pow_relativeVolume {ι : Type*} [Fintype ι]
    {P : Set (EuclideanSpace ℝ ι)} (hcomp : IsCompact P) (hconv : Convex ℝ P)
    (h0 : (0 : EuclideanSpace ℝ ι) ∈ P)
    [IsZLattice ℝ (sublattice (stdLattice ι) (vectorSpan ℝ P))] :
    Filter.Tendsto
      (fun q : ℕ ↦
        (ehrCount (WithLp.ofLp '' P) q : ℝ) /
          (q : ℝ) ^ Module.finrank ℝ (vectorSpan ℝ P))
      Filter.atTop (nhds (relativeVolume (stdLattice ι) P)) := by
  refine (tendsto_ehrCount_div_pow_relativeVolume hcomp hconv h0).congr fun q ↦ ?_
  congr 2
  rw [ehrCount_def, latticeSet_def]
  have hset : {z : ι → ℤ | (fun i ↦ (z i : ℝ)) ∈ (q : ℝ) • (WithLp.ofLp '' P)} =
      {z : ι → ℤ | (∑ i, (z i : ℝ) • EuclideanSpace.basisFun ι ℝ i) ∈ (q : ℝ) • P} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hpz⟩
      refine ⟨p, hp, ?_⟩
      ext i
      rw [sum_zsmul_basisFun_apply]
      exact congrFun hpz i
    · rintro ⟨p, hp, hpz⟩
      refine ⟨WithLp.ofLp p, ⟨p, hp, rfl⟩, ?_⟩
      ext i
      rw [← sum_zsmul_basisFun_apply z i]
      exact congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) hpz
  rw [hset, Nat.card_coe_set_eq]

end EhrhartDensity

/-! ### Concrete benchmark witnesses in $\mathbb{R}^2$ -/

section Witnesses

/-- Benchmark witness: the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$ has intrinsic relative
volume $1$ with respect to $\mathbb{Z}^2$. -/
theorem unitSquare_relativeVolume :
    relativeVolume (stdLattice (Fin 2))
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x i ∧ x i ≤ 1} = 1 := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hW : vectorSpan ℝ S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hbi : EuclideanSpace.basisFun (Fin 2) ℝ i ∈ S := fun j ↦ by
      rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
      split_ifs <;> norm_num
    rw [vectorSpan_def]
    simpa using Submodule.subset_span (Set.vsub_mem_vsub hbi h0)
  let eTop : vectorSpan ℝ S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.ofTop (EuclideanSpace ℝ (Fin 2)) (vectorSpan ℝ S) hW
  have hcomap : sublattice (stdLattice (Fin 2)) (vectorSpan ℝ S) =
      ZLattice.comap ℝ (stdLattice (Fin 2)) eTop.toLinearMap := by
    ext w
    rfl
  have hzl : IsZLattice ℝ (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ S)) := by
    refine ⟨eq_top_iff.mpr fun w _ ↦ ?_⟩
    have hw : (w : EuclideanSpace ℝ (Fin 2)) =
        ∑ i, (w : EuclideanSpace ℝ (Fin 2)) i • EuclideanSpace.basisFun (Fin 2) ℝ i := by
      conv_lhs =>
        rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (w : EuclideanSpace ℝ (Fin 2))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.basisFun_repr]
    have hmem : ∀ i : Fin 2, (⟨EuclideanSpace.basisFun (Fin 2) ℝ i,
        hW ▸ Submodule.mem_top⟩ : vectorSpan ℝ S) ∈
        sublattice (stdLattice (Fin 2)) (vectorSpan ℝ S) := fun i ↦ by
      rw [mem_sublattice_iff, stdLattice_def]
      exact Submodule.subset_span (Set.mem_range_self i)
    have hw_sub : w = ∑ i : Fin 2, (w : EuclideanSpace ℝ (Fin 2)) i •
        (⟨EuclideanSpace.basisFun (Fin 2) ℝ i, hW ▸ Submodule.mem_top⟩ : vectorSpan ℝ S) := by
      apply Subtype.ext
      simpa using hw
    rw [hw_sub]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (hmem i))
  rw [relativeVolume_eq_of_zero_mem (stdLattice (Fin 2)) (subset_affineSpan ℝ S h0)]
  have hcov : ZLattice.covolume (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ S)) = 1 := by
    have hcomap_cov := ZLattice.covolume_comap (e := eTop.toContinuousLinearEquiv)
      (stdLattice (Fin 2)) MeasureTheory.volume MeasureTheory.volume eTop.measurePreserving
    have hcomap' : ZLattice.comap ℝ (stdLattice (Fin 2)) eTop.toContinuousLinearEquiv.toLinearMap =
        sublattice (stdLattice (Fin 2)) (vectorSpan ℝ S) := hcomap.symm
    rw [← hcomap', hcomap_cov, covolume_stdLattice]
  have hpre : (vectorSpan ℝ S).subtype ⁻¹' S = eTop ⁻¹' S := rfl
  have hpi : S = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [S, Pi.le_def]
    tauto
  have hS_meas : MeasurableSet S := by
    rw [hpi]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hvol_S : MeasureTheory.Measure.real MeasureTheory.volume S = 1 := by
    rw [Measure.real, hpi, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  rw [hpre, Measure.real, eTop.measurePreserving.measure_preimage hS_meas.nullMeasurableSet,
    ← Measure.real, hvol_S, hcov, div_one]

/-- Benchmark witness: the diagonal lattice segment $\mathrm{conv}\{e_0 - e_1, e_1 - e_0\}$ in
$\mathbb{R}^2$ has intrinsic relative volume $2$ with respect to $\mathbb{Z}^2$ (dividing its
$1$-dimensional Euclidean length $2\sqrt{2}$ by the sublattice covolume $\sqrt{2}$, whereas its
ambient $2$-dimensional Lebesgue measure vanishes). -/
theorem diagonalSegment_relativeVolume :
    relativeVolume (stdLattice (Fin 2))
      (convexHull ℝ
        ({EuclideanSpace.basisFun (Fin 2) ℝ 0 - EuclideanSpace.basisFun (Fin 2) ℝ 1,
          EuclideanSpace.basisFun (Fin 2) ℝ 1 - EuclideanSpace.basisFun (Fin 2) ℝ 0} :
          Set (EuclideanSpace ℝ (Fin 2)))) = 2 := by
  set e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  set e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  set v : EuclideanSpace ℝ (Fin 2) := e₀ - e₁
  set P : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({v, -v} : Set _)
  have hP_eq : convexHull ℝ ({e₀ - e₁, e₁ - e₀} : Set _) = P := by
    congr 2
    ext x
    simp [v, neg_sub]
  rw [hP_eq]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [v, e₀, e₁] at hcoord
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_norm_ne : ‖v‖ ≠ 0 := hv_norm_pos.ne'
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := by
    have hcomb : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) ∈ P :=
      convex_convexHull ℝ ({v, -v} : Set _)
        (subset_convexHull ℝ _ (Set.mem_insert v _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem v (Set.mem_singleton (-v))))
        (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg, add_neg_cancel] using hcomb
  have hvP : v ∈ P := subset_convexHull ℝ _ (Set.mem_insert v _)
  have hW : vectorSpan ℝ P = ℝ ∙ v := by
    apply le_antisymm
    · rw [vectorSpan_convexHull_eq, vectorSpan_def, Submodule.span_le]
      rintro y ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp
      · have h2 : v -ᵥ (-v) = (2 : ℝ) • v := by
          rw [vsub_eq_sub, sub_neg_eq_add, two_smul]
        change v -ᵥ (-v) ∈ ℝ ∙ v
        rw [h2]
        exact Submodule.smul_mem (ℝ ∙ v) 2 (Submodule.mem_span_singleton_self v)
      · have h2 : (-v) -ᵥ v = (-2 : ℝ) • v := by
          rw [vsub_eq_sub, neg_smul, two_smul, neg_add, sub_eq_add_neg]
        change (-v) -ᵥ v ∈ ℝ ∙ v
        rw [h2]
        exact Submodule.smul_mem (ℝ ∙ v) (-2) (Submodule.mem_span_singleton_self v)
      · simp
    · rw [Submodule.span_singleton_le_iff_mem, vectorSpan_def]
      simpa using Submodule.subset_span (Set.vsub_mem_vsub hvP h0P)
  have hzl : IsZLattice ℝ (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P)) := by
    refine isZLattice_sublattice_stdLattice_of_rat ?_
    rintro x (rfl | rfl) i <;> fin_cases i
    · exact ⟨1, by simp [v, e₀, e₁]⟩
    · exact ⟨-1, by simp [v, e₀, e₁]⟩
    · exact ⟨-1, by simp [v, e₀, e₁]⟩
    · exact ⟨1, by simp [v, e₀, e₁]⟩
  set u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_norm_pos, inv_mul_cancel₀ hv_norm_ne]
  have hWu : ℝ ∙ u = vectorSpan ℝ P := by
    rw [hW]
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rw [Submodule.span_singleton_le_iff_mem]
      have hv_eq : v = ‖v‖ • u := by
        rw [smul_smul, mul_inv_cancel₀ hv_norm_ne, one_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  let ψ : ℝ ≃ₗᵢ[ℝ] vectorSpan ℝ P :=
    (LinearIsometryEquiv.toSpanUnitSingleton u hu_norm).trans
      (LinearIsometryEquiv.ofEq (ℝ ∙ u) (vectorSpan ℝ P) hWu)
  have hψ_apply : ∀ t : ℝ, (ψ t : EuclideanSpace ℝ (Fin 2)) = t • u := fun _ ↦ rfl
  have hpre_P : ψ ⁻¹' ((vectorSpan ℝ P).subtype ⁻¹' P) = Set.Icc (-‖v‖) ‖v‖ := by
    ext t
    simp only [Set.mem_preimage, Submodule.coe_subtype, hψ_apply, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · intro ht
      have hsub : P ⊆ {x : EuclideanSpace ℝ (Fin 2) | ∃ s ∈ Set.Icc (-‖v‖) ‖v‖, x = s • u} := by
        refine convexHull_min ?_ ?_
        · rintro x (rfl | rfl)
          · exact ⟨‖v‖, ⟨neg_le_self hv_norm_pos.le, le_rfl⟩, by
              rw [smul_smul, mul_inv_cancel₀ hv_norm_ne, one_smul]⟩
          · exact ⟨-‖v‖, ⟨le_rfl, neg_le_self hv_norm_pos.le⟩, by
              rw [neg_smul, smul_smul, mul_inv_cancel₀ hv_norm_ne, one_smul]⟩
        · rintro x ⟨s₁, hs₁, rfl⟩ y ⟨s₂, hs₂, rfl⟩ a b ha hb hab
          refine ⟨a * s₁ + b * s₂, ⟨?_, ?_⟩, ?_⟩
          · nlinarith [hs₁.1, hs₂.1]
          · nlinarith [hs₁.2, hs₂.2]
          · rw [add_smul, smul_smul, smul_smul b s₂ u]
      obtain ⟨s, hs, hts⟩ := hsub ht
      have hu_ne : u ≠ 0 := by
        intro h0u
        rw [h0u, norm_zero] at hu_norm
        exact zero_ne_one hu_norm
      have hts' : t = s := smul_left_injective ℝ hu_ne hts
      exact hts' ▸ hs
    · rintro ⟨ht1, ht2⟩
      set a : ℝ := (‖v‖ + t) / (2 * ‖v‖)
      set b : ℝ := (‖v‖ - t) / (2 * ‖v‖)
      have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
      have hab : a + b = 1 := by
        dsimp [a, b]
        field_simp [hv_norm_ne]
        ring
      have hcomb : a • v + b • (-v) = t • u := by
        rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
        have hab_sub : a - b = t / ‖v‖ := by
          dsimp [a, b]
          field_simp [hv_norm_ne]
          ring
        rw [hab_sub, div_eq_mul_inv, mul_smul]
      rw [← hcomb]
      exact convex_convexHull ℝ ({v, -v} : Set _)
        (subset_convexHull ℝ _ (Set.mem_insert v _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem v (Set.mem_singleton (-v)))) ha hb hab
  let b₁ : Module.Basis Unit ℝ ℝ :=
    (Module.Basis.singleton Unit ℝ).map (LinearEquiv.smulOfNeZero ℝ ℝ ‖v‖ hv_norm_ne)
  have hb₁_apply : b₁ () = ‖v‖ := by simp [b₁]
  have hlat_comap : ZLattice.comap ℝ (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P))
      ψ.toLinearMap = Submodule.span ℤ (Set.range b₁) := by
    ext t
    change ψ t ∈ sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P) ↔
      t ∈ Submodule.span ℤ (Set.range b₁)
    rw [mem_sublattice_iff, hψ_apply]
    have hrange : Set.range b₁ = {‖v‖} := by
      ext y
      simp [hb₁_apply, eq_comm]
    rw [hrange, Submodule.mem_span_singleton]
    have htu : t • u = (t / ‖v‖) • v := by
      rw [smul_smul, div_eq_mul_inv]
    rw [htu, mem_stdLattice_iff]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ i ↦ ?_⟩
    · obtain ⟨k, hk⟩ := h 0
      have hv0 : v 0 = 1 := by simp [v, e₀, e₁]
      simp only [PiLp.smul_apply, smul_eq_mul, hv0, mul_one] at hk
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, hk, div_mul_cancel₀ _ hv_norm_ne]
    · rw [← hk, zsmul_eq_mul, mul_div_cancel_right₀ _ hv_norm_ne]
      fin_cases i
      · exact ⟨k, by simp [v, e₀, e₁]⟩
      · exact ⟨-k, by simp [v, e₀, e₁]⟩
  rw [relativeVolume_eq_of_zero_mem (stdLattice (Fin 2)) (subset_affineSpan ℝ P h0P)]
  have hcov : ZLattice.covolume (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P)) = ‖v‖ := by
    have hcomap_cov := ZLattice.covolume_comap (e := ψ.toContinuousLinearEquiv)
      (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P))
      MeasureTheory.volume MeasureTheory.volume ψ.measurePreserving
    have hlat' : ZLattice.comap ℝ (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P))
        ψ.toContinuousLinearEquiv.toLinearMap = Submodule.span ℤ (Set.range b₁) := hlat_comap
    rw [← hcomap_cov, hlat',
      ZLattice.covolume_eq_measure_fundamentalDomain (Submodule.span ℤ (Set.range b₁))
        MeasureTheory.volume (ZSpan.isAddFundamentalDomain b₁ MeasureTheory.volume)]
    have hsymm : ∀ x : ℝ, (LinearEquiv.smulOfNeZero ℝ ℝ ‖v‖ hv_norm_ne).symm x = x / ‖v‖ := by
      intro x
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.smulOfNeZero_apply, smul_eq_mul,
        mul_div_cancel₀ _ hv_norm_ne]
    have hfd : ZSpan.fundamentalDomain b₁ = Set.Ico (0 : ℝ) ‖v‖ := by
      ext t
      simp only [ZSpan.mem_fundamentalDomain, Set.mem_Ico, b₁, Module.Basis.map_repr,
        LinearEquiv.trans_apply, Module.Basis.singleton_repr, hsymm,
        le_div_iff₀ hv_norm_pos, zero_mul, div_lt_one hv_norm_pos, forall_const]
    rw [hfd, Real.volume_real_Ico, sub_zero, max_eq_left hv_norm_pos.le]
  have hP_meas : MeasurableSet ((vectorSpan ℝ P).subtype ⁻¹' P) := by
    have hfinP : ({v, -v} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
    have hclosed_P : IsClosed P := (Set.Finite.isCompact_convexHull ℝ hfinP).isClosed
    exact (hclosed_P.preimage continuous_subtype_val).measurableSet
  have hvol_P : MeasureTheory.Measure.real MeasureTheory.volume
      ((vectorSpan ℝ P).subtype ⁻¹' P) = 2 * ‖v‖ := by
    rw [Measure.real, ← ψ.measurePreserving.measure_preimage hP_meas.nullMeasurableSet]
    have hpre_eq : ψ ⁻¹' ((vectorSpan ℝ P).subtype ⁻¹' P) = Set.Icc (-‖v‖) ‖v‖ := hpre_P
    rw [hpre_eq, Real.volume_Icc (a := -‖v‖) (b := ‖v‖), sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hvol_P, hcov, mul_div_cancel_right₀ 2 hv_norm_ne]

/-- Hypothesis-sharpness witness: the $1$-dimensional irrational-slope segment
$\mathrm{conv}\{0, e_0 + \sqrt{2}\,e_1\} \subseteq \mathbb{R}^2$ is nonempty, compact, and
convex, yet its induced sublattice in $\mathbb{Z}^2$ is trivial (not a full $\mathbb{Z}$-lattice
in its $1$-dimensional direction space), so `LatticePolytope.relativeVolume` vanishes. -/
theorem irrationalSegment_relativeVolume :
    relativeVolume (stdLattice (Fin 2))
      (convexHull ℝ
        ({(0 : EuclideanSpace ℝ (Fin 2)),
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            Real.sqrt 2 • EuclideanSpace.basisFun (Fin 2) ℝ 1} :
          Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  set e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  set e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  set v : EuclideanSpace ℝ (Fin 2) := e₀ + Real.sqrt 2 • e₁
  set P : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({0, v} : Set _)
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P :=
    subset_convexHull ℝ _ (Set.mem_insert 0 _)
  have hvP : v ∈ P :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 (Set.mem_singleton v))
  have hW : vectorSpan ℝ P = ℝ ∙ v := by
    apply le_antisymm
    · rw [vectorSpan_convexHull_eq, vectorSpan_def, Submodule.span_le]
      rintro y ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp
      · have hneg : (0 : EuclideanSpace ℝ (Fin 2)) -ᵥ v = (-1 : ℝ) • v := by
          rw [vsub_eq_sub, zero_sub, neg_one_smul]
        change (0 : EuclideanSpace ℝ (Fin 2)) -ᵥ v ∈ ℝ ∙ v
        rw [hneg]
        exact Submodule.smul_mem (ℝ ∙ v) (-1) (Submodule.mem_span_singleton_self v)
      · have hpos : v -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) = (1 : ℝ) • v := by
          rw [vsub_eq_sub, sub_zero, one_smul]
        change v -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈ ℝ ∙ v
        rw [hpos]
        exact Submodule.smul_mem (ℝ ∙ v) 1 (Submodule.mem_span_singleton_self v)
      · simp
    · rw [Submodule.span_singleton_le_iff_mem, vectorSpan_def]
      simpa using Submodule.subset_span (Set.vsub_mem_vsub hvP h0P)
  have hnot_zl : ¬ IsZLattice ℝ (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P)) := by
    intro hzl
    have hsub_bot : sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P) = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      have hwW : (w : EuclideanSpace ℝ (Fin 2)) ∈ ℝ ∙ v := hW ▸ w.2
      rcases Submodule.mem_span_singleton.mp hwW with ⟨t, ht⟩
      have hlat : t • v ∈ stdLattice (Fin 2) := ht ▸ hw
      rw [mem_stdLattice_iff] at hlat
      obtain ⟨k₀, hk₀⟩ := hlat 0
      obtain ⟨k₁, hk₁⟩ := hlat 1
      have hv0 : (t • v) 0 = t := by simp [v, e₀, e₁]
      have hv1 : (t • v) 1 = t * Real.sqrt 2 := by simp [v, e₀, e₁]
      have ht_eq : t = k₀ := by rw [← hv0, ← hk₀]
      have hsqrt_eq : (k₀ : ℝ) * Real.sqrt 2 = k₁ := by rw [← ht_eq, ← hv1, ← hk₁]
      have hk₀_zero : k₀ = 0 := by
        by_contra hk₀_ne
        have hk₀_real : (k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₀_ne
        have hrat : Real.sqrt 2 = ((k₁ : ℚ) / (k₀ : ℚ) : ℚ) := by
          push_cast
          rw [← hsqrt_eq, mul_div_cancel_left₀ _ hk₀_real]
        exact irrational_sqrt_two.ne_rat ((k₁ : ℚ) / (k₀ : ℚ)) hrat
      have ht_zero : t = 0 := by simp [ht_eq, hk₀_zero]
      apply Subtype.ext
      rw [← ht, ht_zero, zero_smul, Submodule.coe_zero]
    have hspan_top :
        Submodule.span ℝ (sublattice (stdLattice (Fin 2)) (vectorSpan ℝ P) : Set (vectorSpan ℝ P)) =
          ⊤ := hzl.span_top
    rw [hsub_bot, Submodule.bot_coe] at hspan_top
    have hv_mem : (⟨v, hW ▸ Submodule.mem_span_singleton_self v⟩ : vectorSpan ℝ P) ∈
        (⊤ : Submodule ℝ (vectorSpan ℝ P)) := Submodule.mem_top
    rw [← hspan_top, Submodule.mem_span_singleton] at hv_mem
    rcases hv_mem with ⟨c, hc⟩
    have hv_zero : v = 0 := by simpa using congrArg Subtype.val hc.symm
    have hv0_one : v 0 = 1 := by simp [v, e₀, e₁]
    have hv0_zero : v 0 = 0 := by simp [hv_zero]
    linarith
  rw [relativeVolume_def, dite_eq_right (fun h ↦ hnot_zl h.2.choose_spec)]

end Witnesses

end LatticePolytope
