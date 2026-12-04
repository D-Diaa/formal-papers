module

public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import PaperLib.Optimization.MonotoneOperator.JointResolvent
public import PaperLib.Optimization.MonotoneOperator.RelocatedSplitting.RelocatedConvergence

import PaperLib.Optimization.MonotoneOperator.RelocatedSplitting.ResolventRegularity

/-!
# Douglas–Rachford Splitting, Attouch–Théra Duality, Fixed-Point Relocators, and Contractions

Reusable infrastructure for the Attouch–Théra primal–dual problem, the Douglas–Rachford
operator, its Atenas–Bauschke–Dao–Tam fixed-point relocator, joint continuity, and uniform
Moursi–Vandenberghe contraction bounds:

1. **Attouch–Théra duality and rescaling**: `PaperLib.MonotoneOperator.attouchTheraDualOp`,
   `mem_zeroSet_attouchTheraDualOp_iff`, `zeroSet_opAdd_opSmul`,
   `zeroSet_attouchTheraDualOp_opSmul`, `nonempty_zeroSet_attouchTheraDualOp_iff`, and paramonotone
   closedness and convexity of both zero sets.
2. **Douglas–Rachford operator, fixed points, and relocator**:
   `PaperLib.MonotoneOperator.douglasRachfordForwardOp`,
   `PaperLib.MonotoneOperator.douglasRachfordRelocator`,
   `PaperLib.MonotoneOperator.douglasRachfordLip`, firm nonexpansiveness, `(1 / 2)`-averagedness,
   joint continuity on `Set.univ ×ˢ Set.Ioi 0`, primal/dual shadow extraction, paramonotone
   decomposition `Fix (T_γ) = P + (γ • ·) '' D`, general fixed-point nonemptiness, resolvent
   invariance, cocycle composition, self-relocation, Lipschitz bounds, and `IsFixedPointRelocator`
   certification on arbitrary `Γ ⊆ Set.Ioi 0`.
3. **Uniform contraction bounds**: `PaperLib.MonotoneOperator.douglasRachfordContractionRate < 1`
   and `PaperLib.MonotoneOperator.contractingWith_douglasRachfordOp_of_mem_Icc` on
   `Set.Icc γ_low γ_high`.
4. **Nontrivial witnesses (`[Nontrivial H]`)**: positive contraction witness on `(ofFun id, id)`,
   moving-fixed-point witness on `(· + v, · - v)` (`v ≠ 0`), and `μ = 0` non-contraction witness.

## Main definitions

Declarations live in namespace `PaperLib.MonotoneOperator`:

- `PaperLib.MonotoneOperator.attouchTheraDualOp`
- `PaperLib.MonotoneOperator.douglasRachfordForwardOp`
- `PaperLib.MonotoneOperator.douglasRachfordRelocator`
- `PaperLib.MonotoneOperator.douglasRachfordLip`
- `PaperLib.MonotoneOperator.douglasRachfordContractionRate`

## Main results

- `PaperLib.MonotoneOperator.mem_zeroSet_attouchTheraDualOp_iff`,
  `PaperLib.MonotoneOperator.zeroSet_opAdd_opSmul`,
  `PaperLib.MonotoneOperator.zeroSet_attouchTheraDualOp_opSmul`,
  `PaperLib.MonotoneOperator.nonempty_zeroSet_attouchTheraDualOp_iff`,
  `PaperLib.MonotoneOperator.mem_of_mem_zeroSet_opAdd_of_mem_zeroSet_attouchTheraDualOp`
- `PaperLib.MonotoneOperator.IsMaximalMonotone.isClosed_zeroSet_opAdd`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.convex_zeroSet_opAdd`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.isClosed_zeroSet_attouchTheraDualOp`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.convex_zeroSet_attouchTheraDualOp`
- `PaperLib.MonotoneOperator.IsMaximalMonotone.isFirmlyNonexpansive_douglasRachfordOp`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.isAveraged_douglasRachfordOp`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.continuous_douglasRachfordOp`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.continuousOn_douglasRachfordOp_prod`
- `PaperLib.MonotoneOperator.IsMaximalMonotone.resolvent_mem_zeroSet_of_mem_fixedPoints`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.fixedPoints_douglasRachfordOp_eq_add_smul`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.mem_fixedPoints_douglasRachfordOp_iff`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.nonempty_fixedPoints_douglasRachfordOp_iff`
- `PaperLib.MonotoneOperator.IsMaximalMonotone.resolvent_douglasRachfordRelocator_eq`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.douglasRachfordRelocator_comp_eq`,
  `PaperLib.MonotoneOperator.douglasRachfordRelocator_self_eq`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.douglasRachfordRelocator_inv_eq`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.lipschitzWith_douglasRachfordRelocator`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.norm_douglasRachfordRelocator_sub_le`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.isFixedPointRelocator_douglasRachford`
- `PaperLib.MonotoneOperator.douglasRachfordContractionRate_nonneg`,
  `PaperLib.MonotoneOperator.douglasRachfordContractionRate_lt_one`,
  `PaperLib.MonotoneOperator.contractingWith_douglasRachfordOp_of_mem_Icc`,
  `PaperLib.MonotoneOperator.contractingWith_douglasRachfordOp`
- `PaperLib.MonotoneOperator.douglasRachfordOp_ofFun_id_id`,
  `PaperLib.MonotoneOperator.exists_nontrivial_douglasRachfordOp_ofFun_id_contraction`,
  `PaperLib.MonotoneOperator.exists_nontrivial_douglasRachfordOp_movingFixedPoints`,
  `PaperLib.MonotoneOperator.douglasRachfordOp_ofFun_zero`,
  `PaperLib.MonotoneOperator.exists_nontrivial_not_contractingWith_douglasRachfordOp`

## References

- H. Attouch and M. Théra, *A general duality principle for the sum of two operators*,
  J. Convex Anal. 3 (1996), 1–24. DOI: `10.68381/jca03001`.
- J. Eckstein and D. P. Bertsekas, *On the Douglas–Rachford splitting method and the proximal
  point algorithm for maximal monotone operators*, Math. Program. 55 (1992), 293–318.
  DOI: `10.1007/BF01581204`.
- B. He and X. Yuan, *On non-ergodic convergence rate of Douglas–Rachford alternating direction
  method of multipliers*, Numer. Math. 130 (2015), 567–577. DOI: `10.1007/s00211-014-0673-6`.
- W. M. Moursi and L. Vandenberghe, *Douglas–Rachford splitting for the sum of a Lipschitz
  continuous and a strongly monotone operator*, J. Optim. Theory Appl. 183 (2019), 179–198.
  DOI: `10.1007/s10957-019-01517-8`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017. DOI: `10.1007/978-3-319-48311-5`.
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms and Analyses via Monotone
  Operators*, Cambridge University Press, 2022. DOI: `10.1017/9781009160865`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

/-! ### Attouch–Théra Dual, Douglas–Rachford Operator, and Relocator Definitions -/

section AttouchTheraDef

/-- The **Attouch–Théra dual operator**
`attouchTheraDualOp A₁ A₂ y = {w | ∃ x₁ ∈ opInv A₁ y, ∃ x₂ ∈ opInv A₂ (-y), x₁ - x₂ = w}`. -/
@[expose]
def attouchTheraDualOp {H : Type*} [Sub H] [Neg H] (A₁ A₂ : H → Set H) (y : H) : Set H :=
  {w | ∃ x₁ ∈ opInv A₁ y, ∃ x₂ ∈ opInv A₂ (-y), x₁ - x₂ = w}

theorem attouchTheraDualOp_def {H : Type*} [Sub H] [Neg H] (A₁ A₂ : H → Set H) (y : H) :
    attouchTheraDualOp A₁ A₂ y = {w | ∃ x₁ ∈ opInv A₁ y, ∃ x₂ ∈ opInv A₂ (-y), x₁ - x₂ = w} := rfl

@[grind =]
theorem mem_attouchTheraDualOp_iff {H : Type*} [Sub H] [Neg H] {A₁ A₂ : H → Set H} {y w : H} :
    w ∈ attouchTheraDualOp A₁ A₂ y ↔ ∃ x₁ ∈ opInv A₁ y, ∃ x₂ ∈ opInv A₂ (-y), x₁ - x₂ = w := Iff.rfl

/-- Pointwise characterization of `zeroSet (attouchTheraDualOp A₁ A₂)`:
`y ∈ zeroSet (attouchTheraDualOp A₁ A₂)` iff there exists `x` with `y ∈ A₁ x` and `-y ∈ A₂ x`. -/
theorem mem_zeroSet_attouchTheraDualOp_iff {H : Type*} [AddGroup H] {A₁ A₂ : H → Set H} {y : H} :
    y ∈ zeroSet (attouchTheraDualOp A₁ A₂) ↔ ∃ x : H, y ∈ A₁ x ∧ -y ∈ A₂ x := by
  simp only [mem_zeroSet_iff, mem_attouchTheraDualOp_iff, mem_opInv_iff]
  exact ⟨fun ⟨x₁, hx₁, x₂, hx₂, heq⟩ ↦ ⟨x₁, hx₁, (sub_eq_zero.mp heq) ▸ hx₂⟩,
    fun ⟨x, hx₁, hx₂⟩ ↦ ⟨x, hx₁, x, hx₂, sub_self x⟩⟩

end AttouchTheraDef

section DouglasRachfordDefs

/-- The **Douglas–Rachford splitting operator** sending `x` to
`x - resolvent A₁ γ x + resolvent A₂ γ ((2 : ℝ) • resolvent A₁ γ x - x)`. -/
@[expose]
noncomputable def douglasRachfordForwardOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A₁ A₂ : H → Set H) (γ : ℝ) (x : H) : H :=
  x - resolvent A₁ γ x + resolvent A₂ γ ((2 : ℝ) • resolvent A₁ γ x - x)

theorem douglasRachfordForwardOp_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A₁ A₂ : H → Set H) (γ : ℝ) :
    douglasRachfordForwardOp A₁ A₂ γ =
      fun x ↦ x - resolvent A₁ γ x + resolvent A₂ γ ((2 : ℝ) • resolvent A₁ γ x - x) := rfl

@[simp, grind =]
theorem douglasRachfordForwardOp_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A₁ A₂ : H → Set H) (γ : ℝ) (x : H) :
    douglasRachfordForwardOp A₁ A₂ γ x =
      x - resolvent A₁ γ x + resolvent A₂ γ ((2 : ℝ) • resolvent A₁ γ x - x) := rfl

/-- The **Douglas–Rachford fixed-point relocator**
`douglasRachfordRelocator A₁ δ γ x = (δ / γ) • x + (1 - δ / γ) • resolvent A₁ γ x`. -/
@[expose]
noncomputable def douglasRachfordRelocator {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A₁ : H → Set H) (δ γ : ℝ) (x : H) : H :=
  (δ / γ) • x + (1 - δ / γ) • resolvent A₁ γ x

theorem douglasRachfordRelocator_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A₁ : H → Set H) (δ γ : ℝ) :
    douglasRachfordRelocator A₁ δ γ = fun x ↦ (δ / γ) • x + (1 - δ / γ) • resolvent A₁ γ x := rfl

@[simp, grind =]
theorem douglasRachfordRelocator_apply {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A₁ : H → Set H) (δ γ : ℝ) (x : H) :
    douglasRachfordRelocator A₁ δ γ x = (δ / γ) • x + (1 - δ / γ) • resolvent A₁ γ x := rfl

/-- Self-relocation identity on all of `H`: for `γ ≠ 0`,
`douglasRachfordRelocator A₁ γ γ x = x`. -/
theorem douglasRachfordRelocator_self_eq {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A₁ : H → Set H) {γ : ℝ} (hγ : γ ≠ 0) (x : H) :
    douglasRachfordRelocator A₁ γ γ x = x := by
  rw [douglasRachfordRelocator_apply, div_self hγ, one_smul, sub_self, zero_smul, add_zero]

/-- Lipschitz constant `douglasRachfordLip δ γ = max 1 (δ / γ)` associated with
`douglasRachfordRelocator A₁ δ γ`. -/
@[expose]
noncomputable def douglasRachfordLip (δ γ : ℝ) : ℝ := max 1 (δ / γ)

theorem douglasRachfordLip_def : douglasRachfordLip = fun δ γ : ℝ ↦ max 1 (δ / γ) := rfl

@[simp, grind =]
theorem douglasRachfordLip_apply (δ γ : ℝ) : douglasRachfordLip δ γ = max 1 (δ / γ) := rfl

end DouglasRachfordDefs

/-! ### Attouch–Théra Duality, Rescaling, and Paramonotone Geometry -/

section AttouchTheraAlgebra

private lemma mem_zeroSet_opAdd_iff {H : Type*} [AddGroup H] {A₁ A₂ : H → Set H} {x : H} :
    x ∈ zeroSet (opAdd A₁ A₂) ↔ ∃ u, u ∈ A₁ x ∧ -u ∈ A₂ x := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, hu, (eq_neg_of_add_eq_zero_right huv) ▸ hv⟩,
    fun ⟨u, hu, hnu⟩ ↦ ⟨u, hu, -u, hnu, add_neg_cancel u⟩⟩

/-- Nonzero scalar invariance of the primal zero set: for `γ ≠ 0`,
`zeroSet (opAdd (opSmul γ A₁) (opSmul γ A₂)) = zeroSet (opAdd A₁ A₂)`. -/
theorem zeroSet_opAdd_opSmul {H : Type*} [AddCommGroup H] [Module ℝ H]
    {γ : ℝ} (hγ : γ ≠ 0) (A₁ A₂ : H → Set H) :
    zeroSet (opAdd (opSmul γ A₁) (opSmul γ A₂)) = zeroSet (opAdd A₁ A₂) := by
  ext x; simp only [mem_zeroSet_opAdd_iff, mem_opSmul_iff]
  constructor
  · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hu₂_eq⟩⟩
    exact ⟨u₁, hu₁, (smul_right_injective H hγ (hu₂_eq.trans (smul_neg γ u₁).symm)) ▸ hu₂⟩
  · rintro ⟨u, hu₁, hu₂⟩; exact ⟨γ • u, ⟨u, hu₁, rfl⟩, ⟨-u, hu₂, smul_neg γ u⟩⟩

/-- Nonzero scalar rescaling of the Attouch–Théra dual zero set: for `γ ≠ 0`,
`zeroSet (attouchTheraDualOp (opSmul γ A₁) (opSmul γ A₂))` equals
`(γ • ·) '' zeroSet (attouchTheraDualOp A₁ A₂)`. -/
theorem zeroSet_attouchTheraDualOp_opSmul {H : Type*} [AddCommGroup H] [Module ℝ H]
    {γ : ℝ} (hγ : γ ≠ 0) (A₁ A₂ : H → Set H) :
    zeroSet (attouchTheraDualOp (opSmul γ A₁) (opSmul γ A₂)) =
      (γ • ·) '' zeroSet (attouchTheraDualOp A₁ A₂) := by
  ext y; simp only [mem_zeroSet_attouchTheraDualOp_iff, Set.mem_image, mem_opSmul_iff]
  constructor
  · rintro ⟨x, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hu₂_eq⟩⟩
    exact ⟨u₁, ⟨x, hu₁, (smul_right_injective H hγ (hu₂_eq.trans (smul_neg γ u₁).symm)) ▸ hu₂⟩,
      rfl⟩
  · rintro ⟨d, ⟨x, hd₁, hd₂⟩, rfl⟩; exact ⟨x, ⟨d, hd₁, rfl⟩, ⟨-d, hd₂, smul_neg γ d⟩⟩

/-- Nonemptiness equivalence between the Attouch–Théra dual zero set and the primal sum zero set.
-/
theorem nonempty_zeroSet_attouchTheraDualOp_iff {H : Type*} [AddGroup H] (A₁ A₂ : H → Set H) :
    (zeroSet (attouchTheraDualOp A₁ A₂)).Nonempty ↔ (zeroSet (opAdd A₁ A₂)).Nonempty := by
  simp only [Set.Nonempty, mem_zeroSet_attouchTheraDualOp_iff, mem_zeroSet_opAdd_iff]
  exact ⟨fun ⟨y, x, h1, h2⟩ ↦ ⟨x, y, h1, h2⟩, fun ⟨x, y, h1, h2⟩ ↦ ⟨y, x, h1, h2⟩⟩

end AttouchTheraAlgebra

section AttouchTheraGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Paramonotone primal–dual decoupling**: if `A₁` and `A₂` are paramonotone,
`p ∈ zeroSet (opAdd A₁ A₂)`, and `d ∈ zeroSet (attouchTheraDualOp A₁ A₂)`, then `d ∈ A₁ p` and
`-d ∈ A₂ p`. -/
theorem mem_of_mem_zeroSet_opAdd_of_mem_zeroSet_attouchTheraDualOp {A₁ A₂ : H → Set H}
    (hP₁ : IsParamonotone A₁) (hP₂ : IsParamonotone A₂) {p d : H}
    (hp : p ∈ zeroSet (opAdd A₁ A₂)) (hd : d ∈ zeroSet (attouchTheraDualOp A₁ A₂)) :
    d ∈ A₁ p ∧ -d ∈ A₂ p := by
  obtain ⟨u, hu₁, hu₂⟩ := mem_zeroSet_opAdd_iff.mp hp
  obtain ⟨w, hd₁, hd₂⟩ := mem_zeroSet_attouchTheraDualOp_iff.mp hd
  have h1 : 0 ≤ ⟪p - w, u - d⟫_ℝ := hP₁.isSetMonotone hu₁ hd₁
  have h2 : 0 ≤ ⟪p - w, (-u) - (-d)⟫_ℝ := hP₂.isSetMonotone hu₂ hd₂
  have hneg : ⟪p - w, (-u) - (-d)⟫_ℝ = -⟪p - w, u - d⟫_ℝ := by
    rw [show (-u) - (-d) = -(u - d) by abel, inner_neg_right]
  exact ⟨(hP₁.2 hu₁ hd₁ (by linarith)).1, (hP₂.2 hu₂ hd₂ (by linarith)).1⟩

private lemma zeroSet_opAdd_eq_inter_opInv {A₁ A₂ : H → Set H}
    (hP₁ : IsParamonotone A₁) (hP₂ : IsParamonotone A₂)
    {d₀ : H} (hd₀ : d₀ ∈ zeroSet (attouchTheraDualOp A₁ A₂)) :
    zeroSet (opAdd A₁ A₂) = opInv A₁ d₀ ∩ opInv A₂ (-d₀) := by
  ext p; simp only [Set.mem_inter_iff, mem_opInv_iff]
  exact ⟨fun hp ↦ mem_of_mem_zeroSet_opAdd_of_mem_zeroSet_attouchTheraDualOp hP₁ hP₂ hp hd₀,
    fun ⟨h1, h2⟩ ↦ mem_zeroSet_opAdd_iff.mpr ⟨d₀, h1, h2⟩⟩

private lemma zeroSet_attouchTheraDualOp_eq_inter_preimage {A₁ A₂ : H → Set H}
    (hP₁ : IsParamonotone A₁) (hP₂ : IsParamonotone A₂)
    {p₀ : H} (hp₀ : p₀ ∈ zeroSet (opAdd A₁ A₂)) :
    zeroSet (attouchTheraDualOp A₁ A₂) = A₁ p₀ ∩ (fun z : H ↦ -z) ⁻¹' A₂ p₀ := by
  ext d; simp only [Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨fun hd ↦ mem_of_mem_zeroSet_opAdd_of_mem_zeroSet_attouchTheraDualOp hP₁ hP₂ hp₀ hd,
    fun ⟨h1, h2⟩ ↦ mem_zeroSet_attouchTheraDualOp_iff.mpr ⟨p₀, h1, h2⟩⟩

/-- When `A₁` and `A₂` are maximally monotone and paramonotone on a real inner product space,
`zeroSet (opAdd A₁ A₂)` is closed. -/
theorem IsMaximalMonotone.isClosed_zeroSet_opAdd {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hP₁ : IsParamonotone A₁) (hP₂ : IsParamonotone A₂) :
    IsClosed (zeroSet (opAdd A₁ A₂)) := by
  rcases (zeroSet (opAdd A₁ A₂)).eq_empty_or_nonempty with h | h
  · exact h ▸ isClosed_empty
  · obtain ⟨d₀, hd₀⟩ := (nonempty_zeroSet_attouchTheraDualOp_iff A₁ A₂).mpr h
    rw [zeroSet_opAdd_eq_inter_opInv hP₁ hP₂ hd₀]
    exact (hA₁.opInv.isClosed_apply d₀).inter (hA₂.opInv.isClosed_apply (-d₀))

/-- When `A₁` and `A₂` are maximally monotone and paramonotone on a real inner product space,
`zeroSet (opAdd A₁ A₂)` is convex. -/
theorem IsMaximalMonotone.convex_zeroSet_opAdd {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hP₁ : IsParamonotone A₁) (hP₂ : IsParamonotone A₂) :
    Convex ℝ (zeroSet (opAdd A₁ A₂)) := by
  rcases (zeroSet (opAdd A₁ A₂)).eq_empty_or_nonempty with h | h
  · exact h ▸ convex_empty
  · obtain ⟨d₀, hd₀⟩ := (nonempty_zeroSet_attouchTheraDualOp_iff A₁ A₂).mpr h
    rw [zeroSet_opAdd_eq_inter_opInv hP₁ hP₂ hd₀]
    exact (hA₁.opInv.convex_apply d₀).inter (hA₂.opInv.convex_apply (-d₀))

/-- When `A₁` and `A₂` are maximally monotone and paramonotone on a real inner product space,
`zeroSet (attouchTheraDualOp A₁ A₂)` is closed. -/
theorem IsMaximalMonotone.isClosed_zeroSet_attouchTheraDualOp {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) (hP₁ : IsParamonotone A₁)
    (hP₂ : IsParamonotone A₂) : IsClosed (zeroSet (attouchTheraDualOp A₁ A₂)) := by
  rcases (zeroSet (attouchTheraDualOp A₁ A₂)).eq_empty_or_nonempty with h | h
  · exact h ▸ isClosed_empty
  · obtain ⟨p₀, hp₀⟩ := (nonempty_zeroSet_attouchTheraDualOp_iff A₁ A₂).mp h
    rw [zeroSet_attouchTheraDualOp_eq_inter_preimage hP₁ hP₂ hp₀]
    exact (hA₁.isClosed_apply p₀).inter ((hA₂.isClosed_apply p₀).preimage continuous_neg)

/-- When `A₁` and `A₂` are maximally monotone and paramonotone on a real inner product space,
`zeroSet (attouchTheraDualOp A₁ A₂)` is convex. -/
theorem IsMaximalMonotone.convex_zeroSet_attouchTheraDualOp {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) (hP₁ : IsParamonotone A₁)
    (hP₂ : IsParamonotone A₂) : Convex ℝ (zeroSet (attouchTheraDualOp A₁ A₂)) := by
  rcases (zeroSet (attouchTheraDualOp A₁ A₂)).eq_empty_or_nonempty with h | h
  · exact h ▸ convex_empty
  · obtain ⟨p₀, hp₀⟩ := (nonempty_zeroSet_attouchTheraDualOp_iff A₁ A₂).mp h
    rw [zeroSet_attouchTheraDualOp_eq_inter_preimage hP₁ hP₂ hp₀]
    exact (hA₁.convex_apply p₀).inter
      ((hA₂.convex_apply p₀).linear_preimage (-LinearMap.id : H →ₗ[ℝ] H))

end AttouchTheraGeometry

/-! ### Regularity, Joint Continuity, Fixed Points, and Relocator Certification -/

section HilbertDouglasRachford

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone `A₁, A₂` on a real Hilbert space and `γ > 0`, the Douglas–Rachford
operator `douglasRachfordForwardOp A₁ A₂ γ` is firmly nonexpansive. -/
theorem IsMaximalMonotone.isFirmlyNonexpansive_douglasRachfordOp {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (douglasRachfordForwardOp A₁ A₂ γ) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  let R₁ : H → H := fun x ↦ (2 : ℝ) • resolvent A₁ γ x - x
  let R₂ : H → H := fun x ↦ (2 : ℝ) • resolvent A₂ γ x - x
  have hR₁ := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (hA₁.isFirmlyNonexpansive_resolvent hγ)
  have hR₂ := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (hA₂.isFirmlyNonexpansive_resolvent hγ)
  rw [show (fun x ↦ (2 : ℝ) • douglasRachfordForwardOp A₁ A₂ γ x - x) = R₂ ∘ R₁ by
    funext x; dsimp only [Function.comp_def, R₁, R₂, douglasRachfordForwardOp_apply]; module]
  simpa only [mul_one] using hR₂.comp hR₁

/-- For maximally monotone `A₁, A₂` on a real Hilbert space and `γ > 0`, the Douglas–Rachford
operator `douglasRachfordForwardOp A₁ A₂ γ` is `(1 / 2)`-averaged. -/
theorem IsMaximalMonotone.isAveraged_douglasRachfordOp {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) :
    IsAveraged (1 / 2 : ℝ) (douglasRachfordForwardOp A₁ A₂ γ) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mp
    (IsMaximalMonotone.isFirmlyNonexpansive_douglasRachfordOp hA₁ hA₂ hγ)

/-- Continuity of `douglasRachfordForwardOp A₁ A₂ γ` for fixed `γ > 0` when `A₁, A₂` are maximally
monotone on a real Hilbert space. -/
theorem IsMaximalMonotone.continuous_douglasRachfordOp {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) :
    Continuous (douglasRachfordForwardOp A₁ A₂ γ) :=
  (IsMaximalMonotone.isFirmlyNonexpansive_douglasRachfordOp hA₁ hA₂ hγ).lipschitzWith_one.continuous

/-- Joint continuity of `(x, γ) ↦ douglasRachfordForwardOp A₁ A₂ γ x` on
`Set.univ ×ˢ Set.Ioi (0 : ℝ)` for maximally monotone `A₁, A₂` on a real Hilbert space. -/
theorem IsMaximalMonotone.continuousOn_douglasRachfordOp_prod {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) :
    ContinuousOn (fun p : H × ℝ ↦ douglasRachfordForwardOp A₁ A₂ p.2 p.1)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  let S : Set (H × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  have hres₁ := IsMaximalMonotone.continuousOn_resolvent_prod hA₁
  have harg : ContinuousOn (fun p : H × ℝ ↦ ((2 : ℝ) • resolvent A₁ p.2 p.1 - p.1, p.2)) S :=
    ((continuousOn_const.smul hres₁).sub continuous_fst.continuousOn).prodMk
      continuous_snd.continuousOn
  have hres₂ : ContinuousOn (fun p : H × ℝ ↦
      resolvent A₂ p.2 ((2 : ℝ) • resolvent A₁ p.2 p.1 - p.1)) S :=
    (IsMaximalMonotone.continuousOn_resolvent_prod hA₂).comp harg
      (fun p ⟨_, hp2⟩ ↦ ⟨Set.mem_univ _, hp2⟩)
  have hcont : ContinuousOn (fun p : H × ℝ ↦
      p.1 - resolvent A₁ p.2 p.1 + resolvent A₂ p.2 ((2 : ℝ) • resolvent A₁ p.2 p.1 - p.1)) S :=
    (continuous_fst.continuousOn.sub hres₁).add hres₂
  simpa only [douglasRachfordForwardOp_apply] using hcont

private lemma mem_fixedPoints_douglasRachfordOp_of_mem_graph {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ)
    {p d : H} (hd₁ : d ∈ A₁ p) (hd₂ : -d ∈ A₂ p) :
    p + γ • d ∈ Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ) := by
  have hJ₁ : resolvent A₁ γ (p + γ • d) = p :=
    ((hA₁.eq_resolvent_iff_mem hγ).mpr
      (by simpa only [add_sub_cancel_left, inv_smul_smul₀ hγ.ne'] using hd₁)).symm
  have hJ₂ : resolvent A₂ γ ((2 : ℝ) • resolvent A₁ γ (p + γ • d) - (p + γ • d)) = p := by
    rw [show (2 : ℝ) • resolvent A₁ γ (p + γ • d) - (p + γ • d) = p + γ • (-d) by
      rw [hJ₁, smul_neg]; module]
    exact ((hA₂.eq_resolvent_iff_mem hγ).mpr
      (by simpa only [add_sub_cancel_left, inv_smul_smul₀ hγ.ne'] using hd₂)).symm
  rw [Function.mem_fixedPoints_iff, douglasRachfordForwardOp_apply, hJ₂, hJ₁]; abel

private lemma mem_graph_of_mem_fixedPoints_douglasRachfordOp {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) {x : H}
    (hx : x ∈ Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ)) :
    γ⁻¹ • (x - resolvent A₁ γ x) ∈ A₁ (resolvent A₁ γ x) ∧
      -(γ⁻¹ • (x - resolvent A₁ γ x)) ∈ A₂ (resolvent A₁ γ x) := by
  rw [Function.mem_fixedPoints_iff, douglasRachfordForwardOp_apply] at hx
  set p : H := resolvent A₁ γ x
  have hJ₂_eq : resolvent A₂ γ ((2 : ℝ) • p - x) = p := by
    calc resolvent A₂ γ ((2 : ℝ) • p - x)
        = (x - p + resolvent A₂ γ ((2 : ℝ) • p - x)) - (x - p) := by abel
      _ = p := by rw [hx]; abel
  have hd₂ : γ⁻¹ • (((2 : ℝ) • p - x) - p) ∈ A₂ p := by
    simpa only [hJ₂_eq] using hA₂.sub_resolvent_mem hγ ((2 : ℝ) • p - x)
  rw [show ((2 : ℝ) • p - x) - p = -(x - p) by module, smul_neg] at hd₂
  exact ⟨hA₁.sub_resolvent_mem hγ x, hd₂⟩

/-- Every fixed point `x ∈ Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ)` (`0 < γ`)
yields a primal solution `resolvent A₁ γ x ∈ zeroSet (opAdd A₁ A₂)` and a dual solution
`γ⁻¹ • (x - resolvent A₁ γ x) ∈ zeroSet (attouchTheraDualOp A₁ A₂)`. -/
theorem IsMaximalMonotone.resolvent_mem_zeroSet_of_mem_fixedPoints {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) {x : H}
    (hx : x ∈ Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ)) :
    resolvent A₁ γ x ∈ zeroSet (opAdd A₁ A₂) ∧
      γ⁻¹ • (x - resolvent A₁ γ x) ∈ zeroSet (attouchTheraDualOp A₁ A₂) := by
  obtain ⟨hd₁, hd₂⟩ := mem_graph_of_mem_fixedPoints_douglasRachfordOp hA₁ hA₂ hγ hx
  exact ⟨mem_zeroSet_opAdd_iff.mpr ⟨_, hd₁, hd₂⟩,
    mem_zeroSet_attouchTheraDualOp_iff.mpr ⟨_, hd₁, hd₂⟩⟩

/-- **Paramonotone fixed-point decomposition**: when `A₁` and `A₂` are maximally monotone and
paramonotone and `0 < γ`, `Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ)` equals
`zeroSet (opAdd A₁ A₂) + (γ • ·) '' zeroSet (attouchTheraDualOp A₁ A₂)`. -/
theorem IsMaximalMonotone.fixedPoints_douglasRachfordOp_eq_add_smul {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hP₁ : IsParamonotone A₁) (hP₂ : IsParamonotone A₂) {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ) =
      zeroSet (opAdd A₁ A₂) + (γ • ·) '' zeroSet (attouchTheraDualOp A₁ A₂) := by
  ext x; rw [Set.mem_add]
  constructor
  · intro hx
    obtain ⟨hp, hd⟩ :=
      IsMaximalMonotone.resolvent_mem_zeroSet_of_mem_fixedPoints hA₁ hA₂ hγ hx
    exact ⟨resolvent A₁ γ x, hp, γ • (γ⁻¹ • (x - resolvent A₁ γ x)), ⟨_, hd, rfl⟩,
      by rw [smul_inv_smul₀ hγ.ne', add_sub_cancel]⟩
  · rintro ⟨p, hp, _, ⟨d, hd, rfl⟩, rfl⟩
    obtain ⟨hd₁, hd₂⟩ :=
      mem_of_mem_zeroSet_opAdd_of_mem_zeroSet_attouchTheraDualOp hP₁ hP₂ hp hd
    exact mem_fixedPoints_douglasRachfordOp_of_mem_graph hA₁ hA₂ hγ hd₁ hd₂

/-- Set-comprehension form of `IsMaximalMonotone.fixedPoints_douglasRachfordOp_eq_add_smul`:
`x ∈ Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ)` iff `x = p + γ • d` for some
`p ∈ zeroSet (opAdd A₁ A₂)` and `d ∈ zeroSet (attouchTheraDualOp A₁ A₂)`. -/
theorem IsMaximalMonotone.mem_fixedPoints_douglasRachfordOp_iff {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hP₁ : IsParamonotone A₁) (hP₂ : IsParamonotone A₂) {γ : ℝ} (hγ : 0 < γ) {x : H} :
    x ∈ Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ) ↔
      ∃ p ∈ zeroSet (opAdd A₁ A₂),
        ∃ d ∈ zeroSet (attouchTheraDualOp A₁ A₂), p + γ • d = x := by
  rw [IsMaximalMonotone.fixedPoints_douglasRachfordOp_eq_add_smul hA₁ hA₂ hP₁ hP₂ hγ, Set.mem_add]
  simp only [Set.mem_image]
  exact ⟨fun ⟨p, hp, _, ⟨d, hd, hd_eq⟩, h⟩ ↦ ⟨p, hp, d, hd, hd_eq ▸ h⟩,
    fun ⟨p, hp, d, hd, h⟩ ↦ ⟨p, hp, γ • d, ⟨d, hd, rfl⟩, h⟩⟩

/-- Without paramonotonicity: for maximally monotone `A₁, A₂` and `0 < γ`,
`douglasRachfordForwardOp A₁ A₂ γ` has a fixed point if and only if `zeroSet (opAdd A₁ A₂)` is
nonempty.
-/
theorem IsMaximalMonotone.nonempty_fixedPoints_douglasRachfordOp_iff {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) :
    (Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ)).Nonempty ↔
      (zeroSet (opAdd A₁ A₂)).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨resolvent A₁ γ x,
      (IsMaximalMonotone.resolvent_mem_zeroSet_of_mem_fixedPoints hA₁ hA₂ hγ hx).1⟩,
    fun ⟨p, hp⟩ ↦ let ⟨u, hu₁, hu₂⟩ := mem_zeroSet_opAdd_iff.mp hp
      ⟨p + γ • u, mem_fixedPoints_douglasRachfordOp_of_mem_graph hA₁ hA₂ hγ hu₁ hu₂⟩⟩

/-- Resolvent invariance under Douglas–Rachford relocation: for maximally monotone `A₁` and
`0 < γ`, `0 < δ`, `resolvent A₁ δ (douglasRachfordRelocator A₁ δ γ x) = resolvent A₁ γ x`. -/
theorem IsMaximalMonotone.resolvent_douglasRachfordRelocator_eq {A₁ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : H) :
    resolvent A₁ δ (douglasRachfordRelocator A₁ δ γ x) = resolvent A₁ γ x := by
  rw [douglasRachfordRelocator_apply]
  exact (IsMaximalMonotone.resolvent_relocate_eq hA₁ hγ hδ x).symm

/-- Cocycle composition law for `douglasRachfordRelocator`: for maximally monotone `A₁`, any
`ε : ℝ`, and `0 < δ`, `0 < γ`, `douglasRachfordRelocator A₁ ε δ` composed with
`douglasRachfordRelocator A₁ δ γ` equals `douglasRachfordRelocator A₁ ε γ`. -/
theorem IsMaximalMonotone.douglasRachfordRelocator_comp_eq {A₁ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (ε : ℝ) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : H) :
    douglasRachfordRelocator A₁ ε δ (douglasRachfordRelocator A₁ δ γ x) =
      douglasRachfordRelocator A₁ ε γ x := by
  rw [douglasRachfordRelocator_apply,
    IsMaximalMonotone.resolvent_douglasRachfordRelocator_eq hA₁ hδ hγ x,
    douglasRachfordRelocator_apply, douglasRachfordRelocator_apply, smul_add, smul_smul, smul_smul,
    add_assoc, ← add_smul, show (ε / δ) * (δ / γ) = ε / γ by field_simp [hδ.ne', hγ.ne'],
    show (ε / δ) * (1 - δ / γ) + (1 - ε / δ) = 1 - ε / γ by field_simp [hδ.ne', hγ.ne']; ring]

/-- Inverse relocation law for `douglasRachfordRelocator`: for maximally monotone `A₁` and
`0 < γ`, `0 < δ`, `douglasRachfordRelocator A₁ γ δ (douglasRachfordRelocator A₁ δ γ x) = x`. -/
theorem IsMaximalMonotone.douglasRachfordRelocator_inv_eq {A₁ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (x : H) :
    douglasRachfordRelocator A₁ γ δ (douglasRachfordRelocator A₁ δ γ x) = x :=
  (IsMaximalMonotone.douglasRachfordRelocator_comp_eq hA₁ γ hδ hγ x).trans
    (douglasRachfordRelocator_self_eq A₁ hγ.ne' x)

/-- Global Lipschitz continuity of `douglasRachfordRelocator A₁ δ γ` with constant
`Real.toNNReal (douglasRachfordLip δ γ)` for maximally monotone `A₁` and `0 < δ`, `0 < γ`. -/
theorem IsMaximalMonotone.lipschitzWith_douglasRachfordRelocator {A₁ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    LipschitzWith (Real.toNNReal (douglasRachfordLip δ γ))
      (douglasRachfordRelocator A₁ δ γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal (douglasRachfordLip δ γ) (le_max_of_le_left zero_le_one),
    douglasRachfordLip_apply, dist_eq_norm, dist_eq_norm]
  let t : ℝ := δ / γ; have ht_pos : 0 < t := div_pos hδ hγ
  have hdiff : douglasRachfordRelocator A₁ δ γ x - douglasRachfordRelocator A₁ δ γ y =
      t • (x - y) + (1 - t) • (resolvent A₁ γ x - resolvent A₁ γ y) := by
    simp only [douglasRachfordRelocator_apply, t, smul_sub]; abel
  rcases le_or_gt t 1 with ht_le | ht_gt
  · have hJ_lip : ‖resolvent A₁ γ x - resolvent A₁ γ y‖ ≤ ‖x - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      simpa using (hA₁.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.dist_le_mul x y
    calc ‖douglasRachfordRelocator A₁ δ γ x - douglasRachfordRelocator A₁ δ γ y‖
        ≤ t * ‖x - y‖ + (1 - t) * ‖resolvent A₁ γ x - resolvent A₁ γ y‖ :=
          (hdiff ▸ norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le,
            norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le)])
      _ ≤ max 1 t * ‖x - y‖ := by nlinarith [le_max_left 1 t, norm_nonneg (x - y)]
  · let R : H → H := fun z ↦ (2 : ℝ) • resolvent A₁ γ z - z
    have hR_lip : ‖R x - R y‖ ≤ ‖x - y‖ := by
      have hR := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
        (hA₁.isFirmlyNonexpansive_resolvent hγ)
      simpa only [R, NNReal.coe_one, one_mul, dist_eq_norm] using hR.dist_le_mul x y
    have hsplit : t • (x - y) + (1 - t) • (resolvent A₁ γ x - resolvent A₁ γ y) =
        ((1 + t) / 2) • (x - y) - ((t - 1) / 2) • (R x - R y) := by
      dsimp only [R]
      rw [show ((2 : ℝ) • resolvent A₁ γ x - x) - ((2 : ℝ) • resolvent A₁ γ y - y) =
          (2 : ℝ) • (resolvent A₁ γ x - resolvent A₁ γ y) - (x - y) by rw [smul_sub]; abel]; module
    calc ‖douglasRachfordRelocator A₁ δ γ x - douglasRachfordRelocator A₁ δ γ y‖
        = ‖((1 + t) / 2) • (x - y) - ((t - 1) / 2) • (R x - R y)‖ := by rw [hdiff, hsplit]
      _ ≤ ((1 + t) / 2) * ‖x - y‖ + ((t - 1) / 2) * ‖R x - R y‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (by linarith),
            norm_smul, Real.norm_of_nonneg (by linarith)])
      _ ≤ max 1 t * ‖x - y‖ := by nlinarith [le_max_right 1 t, norm_nonneg (x - y)]

/-- Norm Lipschitz bound for `douglasRachfordRelocator A₁ δ γ` with constant
`douglasRachfordLip δ γ` (`0 < δ`, `0 < γ`). -/
theorem IsMaximalMonotone.norm_douglasRachfordRelocator_sub_le {A₁ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x y : H) :
    ‖douglasRachfordRelocator A₁ δ γ x - douglasRachfordRelocator A₁ δ γ y‖ ≤
      douglasRachfordLip δ γ * ‖x - y‖ := by
  have hlip :=
    (IsMaximalMonotone.lipschitzWith_douglasRachfordRelocator hA₁ hδ hγ).dist_le_mul x y
  rwa [Real.coe_toNNReal (douglasRachfordLip δ γ) (le_max_of_le_left zero_le_one),
    dist_eq_norm, dist_eq_norm] at hlip

/-- **Fixed-point relocator certification**: for maximally monotone `A₁, A₂` on a real Hilbert
space and any subset `Γ ⊆ Set.Ioi 0` (without paramonotonicity), `douglasRachfordRelocator A₁` is
a fixed-point relocator for `douglasRachfordForwardOp A₁ A₂` on `Γ` with Lipschitz constants
`douglasRachfordLip`. -/
theorem IsMaximalMonotone.isFixedPointRelocator_douglasRachford {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ioi (0 : ℝ)) :
    IsFixedPointRelocator Γ (douglasRachfordForwardOp A₁ A₂)
      (douglasRachfordRelocator A₁) douglasRachfordLip := by
  have hmaps : ∀ {γ δ : ℝ}, 0 < γ → 0 < δ → Set.MapsTo (douglasRachfordRelocator A₁ δ γ)
      (Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ))
      (Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ δ)) := fun {γ δ} hγ hδ x hx ↦ by
    obtain ⟨hd₁, hd₂⟩ := mem_graph_of_mem_fixedPoints_douglasRachfordOp hA₁ hA₂ hγ hx
    have hy_eq : douglasRachfordRelocator A₁ δ γ x =
        resolvent A₁ γ x + δ • (γ⁻¹ • (x - resolvent A₁ γ x)) := by
      rw [douglasRachfordRelocator_apply, smul_smul, show δ * γ⁻¹ = δ / γ by ring]; module
    exact hy_eq ▸ mem_fixedPoints_douglasRachfordOp_of_mem_graph hA₁ hA₂ hδ hd₁ hd₂
  rw [isFixedPointRelocator_iff]
  refine ⟨fun γ hγ δ hδ ↦ ⟨hmaps (hΓ hγ) (hΓ hδ), ?_, ?_⟩, fun γ _ x _ ↦ ?_,
    fun γ hγ δ hδ ε _ x _ ↦
      IsMaximalMonotone.douglasRachfordRelocator_comp_eq hA₁ ε (hΓ hδ) (hΓ hγ) x,
    fun γ hγ δ hδ ↦ ⟨le_max_left 1 (δ / γ), fun x y ↦
      IsMaximalMonotone.norm_douglasRachfordRelocator_sub_le hA₁ (hΓ hδ) (hΓ hγ) x y⟩⟩
  · intro x _ y _ hxy
    calc x = douglasRachfordRelocator A₁ γ δ (douglasRachfordRelocator A₁ δ γ x) :=
          (IsMaximalMonotone.douglasRachfordRelocator_inv_eq hA₁ (hΓ hγ) (hΓ hδ) x).symm
      _ = y := by
          rw [hxy]; exact IsMaximalMonotone.douglasRachfordRelocator_inv_eq hA₁ (hΓ hγ) (hΓ hδ) y
  · intro z hz
    exact ⟨douglasRachfordRelocator A₁ γ δ z, hmaps (hΓ hδ) (hΓ hγ) hz,
      IsMaximalMonotone.douglasRachfordRelocator_inv_eq hA₁ (hΓ hδ) (hΓ hγ) z⟩
  · simp_rw [douglasRachfordRelocator_apply]
    exact (((continuous_id.div_const γ).smul continuous_const).add
      ((continuous_const.sub (continuous_id.div_const γ)).smul continuous_const)).continuousOn

end HilbertDouglasRachford

/-! ### Moursi–Vandenberghe Uniform Contraction Bounds -/

section ContractionRateDef

/-- Uniform Moursi–Vandenberghe Douglas–Rachford contraction rate
`√(1 - (2 * γ_low * μ) / ((2 * γ_high * μ + 1) * (1 + γ_high * L) ^ 2))`. -/
@[expose]
noncomputable def douglasRachfordContractionRate (L μ γ_low γ_high : ℝ) : ℝ :=
  Real.sqrt (1 - (2 * γ_low * μ) / ((2 * γ_high * μ + 1) * (1 + γ_high * L) ^ 2))

theorem douglasRachfordContractionRate_def :
    douglasRachfordContractionRate = fun L μ γ_low γ_high : ℝ ↦
      Real.sqrt (1 - (2 * γ_low * μ) / ((2 * γ_high * μ + 1) * (1 + γ_high * L) ^ 2)) := rfl

@[simp, grind =]
theorem douglasRachfordContractionRate_apply (L μ γ_low γ_high : ℝ) :
    douglasRachfordContractionRate L μ γ_low γ_high =
      Real.sqrt (1 - (2 * γ_low * μ) / ((2 * γ_high * μ + 1) * (1 + γ_high * L) ^ 2)) := rfl

/-- Nonnegativity of `PaperLib.MonotoneOperator.douglasRachfordContractionRate`. -/
theorem douglasRachfordContractionRate_nonneg (L μ γ_low γ_high : ℝ) :
    0 ≤ douglasRachfordContractionRate L μ γ_low γ_high := Real.sqrt_nonneg _

private lemma douglasRachfordContractionRate_radicand_bounds {L μ γ_low γ_high : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hγ_low : 0 < γ_low) (hγ_le : γ_low ≤ γ_high) :
    0 < 1 - (2 * γ_low * μ) / ((2 * γ_high * μ + 1) * (1 + γ_high * L) ^ 2) ∧
      1 - (2 * γ_low * μ) / ((2 * γ_high * μ + 1) * (1 + γ_high * L) ^ 2) < 1 := by
  have hγ_high : 0 < γ_high := hγ_low.trans_le hγ_le
  have hden_pos : 0 < (2 * γ_high * μ + 1) * (1 + γ_high * L) ^ 2 := by positivity
  have h1L_ge : 1 ≤ (1 + γ_high * L) ^ 2 := by nlinarith [mul_nonneg hγ_high.le hL]
  have hnum_lt : 2 * γ_low * μ < (2 * γ_high * μ + 1) * (1 + γ_high * L) ^ 2 := by
    have h1 : 2 * γ_low * μ ≤ 2 * γ_high * μ := by gcongr
    nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ 2 * γ_high * μ + 1) h1L_ge]
  exact ⟨sub_pos.mpr ((div_lt_one hden_pos).mpr hnum_lt),
    sub_lt_self 1 (div_pos (by positivity) hden_pos)⟩

/-- Strict contraction bound `douglasRachfordContractionRate L μ γ_low γ_high < 1` for
`0 ≤ L`, `0 < μ`, and `0 < γ_low ≤ γ_high`. -/
theorem douglasRachfordContractionRate_lt_one {L μ γ_low γ_high : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hγ_low : 0 < γ_low) (hγ_le : γ_low ≤ γ_high) :
    douglasRachfordContractionRate L μ γ_low γ_high < 1 := by
  obtain ⟨hpos, hlt⟩ := douglasRachfordContractionRate_radicand_bounds hL hμ hγ_low hγ_le
  rw [douglasRachfordContractionRate_apply]
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hpos.le hlt

end ContractionRateDef

section DouglasRachfordContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma douglasRachfordOp_norm_sq_le {A₁ : H → H} {L : ℝ≥0}
    (hA₁_mono : IsMonotoneOperator A₁) (hA₁_lip : LipschitzWith L A₁)
    {A₂ : H → Set H} (hA₂ : IsMaximalMonotone A₂) {μ : ℝ} (hμ : 0 < μ)
    (hA₂_strong : IsSetStronglyMonotone μ A₂) {γ : ℝ} (hγ : 0 < γ) (x y : H) :
    ‖douglasRachfordForwardOp (ofFun A₁) A₂ γ x - douglasRachfordForwardOp (ofFun A₁) A₂ γ y‖ ^ 2 ≤
      (1 - (2 * γ * μ) / ((2 * γ * μ + 1) * (1 + γ * (L : ℝ)) ^ 2)) * ‖x - y‖ ^ 2 := by
  have hA₁_max := isMaximalMonotone_ofFun_of_continuous hA₁_mono hA₁_lip.continuous
  let j₁ := resolvent (ofFun A₁) γ; let j₂ := resolvent A₂ γ
  let u₁ : H := j₁ x - j₁ y; let v₁ : H := (x - j₁ x) - (y - j₁ y)
  let zx : H := (2 : ℝ) • j₁ x - x; let zy : H := (2 : ℝ) • j₁ y - y
  let u₂ : H := j₂ zx - j₂ zy; let v₂ : H := (zx - j₂ zx) - (zy - j₂ zy)
  let r₂ : H := u₂ - v₂
  have hv₁_eq : v₁ = γ • (A₁ (j₁ x) - A₁ (j₁ y)) := by
    have hx := mem_ofFun_iff.mp (hA₁_max.sub_resolvent_mem hγ x)
    have hy := mem_ofFun_iff.mp (hA₁_max.sub_resolvent_mem hγ y)
    dsimp only [v₁]
    rw [show x - j₁ x = γ • A₁ (j₁ x) by rw [← hx, smul_inv_smul₀ hγ.ne'],
      show y - j₁ y = γ • A₁ (j₁ y) by rw [← hy, smul_inv_smul₀ hγ.ne'], smul_sub]
  have hinner₁ : 0 ≤ ⟪u₁, v₁⟫_ℝ := by
    rw [hv₁_eq, real_inner_smul_right]
    exact mul_nonneg hγ.le (by rw [real_inner_comm]; exact hA₁_mono (j₁ x) (j₁ y))
  have hinner₂ : γ * μ * ‖u₂‖ ^ 2 ≤ ⟪u₂, v₂⟫_ℝ := by
    have hineq := (isCocoercive_iff.mp
      ((hA₂.isSetStronglyMonotone_iff_isCocoercive_resolvent hγ).mp hA₂_strong)) zx zy
    have hzx : zx - zy = u₂ + v₂ := by dsimp only [u₂, v₂]; abel
    change (1 + γ * μ) * ‖u₂‖ ^ 2 ≤ ⟪u₂, zx - zy⟫_ℝ at hineq
    rw [hzx, inner_add_right, real_inner_self_eq_norm_sq] at hineq; linarith
  have hxy_eq : x - y = u₁ + v₁ := by dsimp only [u₁, v₁]; abel
  have hz_eq : zx - zy = u₁ - v₁ := by dsimp only [zx, zy, u₁, v₁]; module
  have hz_eq₂ : zx - zy = u₂ + v₂ := by dsimp only [u₂, v₂]; abel
  have hr₂_eq : r₂ = (2 : ℝ) • u₂ - (zx - zy) := by dsimp only [r₂]; rw [hz_eq₂]; module
  have hT_eq :
      douglasRachfordForwardOp (ofFun A₁) A₂ γ x - douglasRachfordForwardOp (ofFun A₁) A₂ γ y =
      (1 / 2 : ℝ) • (x - y) + (1 / 2 : ℝ) • r₂ := by
    simp only [douglasRachfordForwardOp_apply]
    change (x - j₁ x + j₂ zx) - (y - j₁ y + j₂ zy) = (1 / 2 : ℝ) • (x - y) + (1 / 2 : ℝ) • r₂
    rw [hr₂_eq, hz_eq, hxy_eq]; module
  have hT_sq :
      ‖douglasRachfordForwardOp (ofFun A₁) A₂ γ x -
        douglasRachfordForwardOp (ofFun A₁) A₂ γ y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪u₁, v₁⟫_ℝ - 2 * ⟪u₂, v₂⟫_ℝ - ‖u₁ - u₂‖ ^ 2 := by
    have hnorm_half := norm_one_sub_smul_add_smul_sq (1 / 2 : ℝ) (x - y) r₂
    norm_num at hnorm_half
    have hdiff_sq : (1 / 4 : ℝ) * ‖(x - y) - r₂‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
      rw [show (x - y) - r₂ = (2 : ℝ) • (u₁ - u₂) by rw [hr₂_eq, hz_eq, hxy_eq]; module,
        norm_smul, Real.norm_ofNat]; ring
    have h1 : ‖x - y‖ ^ 2 - ‖zx - zy‖ ^ 2 = 4 * ⟪u₁, v₁⟫_ℝ := by
      rw [hxy_eq, hz_eq, norm_add_sq_real u₁ v₁, norm_sub_sq_real u₁ v₁]; ring
    have h2 : ‖zx - zy‖ ^ 2 - ‖r₂‖ ^ 2 = 4 * ⟪u₂, v₂⟫_ℝ := by
      dsimp only [r₂]; rw [hz_eq₂, norm_add_sq_real u₂ v₂, norm_sub_sq_real u₂ v₂]; ring
    rw [hT_eq, hnorm_half, hdiff_sq]; linarith
  have hquad_u :
      2 * γ * μ * ‖u₁‖ ^ 2 ≤ (2 * γ * μ + 1) * (2 * γ * μ * ‖u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := by
    have htri : ‖u₁‖ ≤ ‖u₂‖ + ‖u₁ - u₂‖ :=
      calc ‖u₁‖ = ‖u₂ + (u₁ - u₂)‖ := by abel_nf
        _ ≤ ‖u₂‖ + ‖u₁ - u₂‖ := norm_add_le _ _
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)).trans
      (by nlinarith [sq_nonneg ((2 * γ * μ) * ‖u₂‖ - ‖u₁ - u₂‖)])
  have hxy_le_u₁ : ‖x - y‖ ^ 2 ≤ (1 + γ * (L : ℝ)) ^ 2 * ‖u₁‖ ^ 2 := by
    have h1 : ‖v₁‖ ≤ (γ * (L : ℝ)) * ‖u₁‖ := by
      rw [hv₁_eq, norm_smul, Real.norm_of_nonneg hγ.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [u₁, dist_eq_norm] using hA₁_lip.dist_le_mul (j₁ x) (j₁ y)) hγ.le
    calc ‖x - y‖ ^ 2 ≤ ((1 + γ * (L : ℝ)) * ‖u₁‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hxy_eq ▸ norm_add_le u₁ v₁).trans (by linarith)) 2
      _ = (1 + γ * (L : ℝ)) ^ 2 * ‖u₁‖ ^ 2 := by ring
  have hden_pos : 0 < (2 * γ * μ + 1) * (1 + γ * (L : ℝ)) ^ 2 := by positivity
  have hlower : (2 * γ * μ) / ((2 * γ * μ + 1) * (1 + γ * (L : ℝ)) ^ 2) * ‖x - y‖ ^ 2 ≤
      2 * γ * μ * ‖u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    calc 2 * γ * μ * ‖x - y‖ ^ 2
        ≤ (1 + γ * (L : ℝ)) ^ 2 * (2 * γ * μ * ‖u₁‖ ^ 2) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hxy_le_u₁ (by positivity)
      _ ≤ (2 * γ * μ * ‖u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) * ((2 * γ * μ + 1) * (1 + γ * (L : ℝ)) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hquad_u (by positivity : 0 ≤ (1 + γ * (L : ℝ)) ^ 2)]
  linarith

/-- **Uniform Moursi–Vandenberghe contraction bound** on `Set.Icc γ_low γ_high`: when
`A₁ : H → H` is monotone and `L`-Lipschitz (`L : ℝ≥0`) and `A₂ : H → Set H` is maximally monotone
and `μ`-strongly monotone (`0 < μ`), every `douglasRachfordForwardOp (ofFun A₁) A₂ γ` with
`γ ∈ Set.Icc γ_low γ_high` (`0 < γ_low`) is a Banach contraction with uniform constant
`Real.toNNReal (douglasRachfordContractionRate (L : ℝ) μ γ_low γ_high)`. -/
theorem contractingWith_douglasRachfordOp_of_mem_Icc
    {A₁ : H → H} {L : ℝ≥0} (hA₁_mono : IsMonotoneOperator A₁) (hA₁_lip : LipschitzWith L A₁)
    {A₂ : H → Set H} (hA₂ : IsMaximalMonotone A₂) {μ : ℝ} (hμ : 0 < μ)
    (hA₂_strong : IsSetStronglyMonotone μ A₂) {γ_low γ_high : ℝ} (hγ_low : 0 < γ_low)
    {γ : ℝ} (hγ : γ ∈ Set.Icc γ_low γ_high) :
    ContractingWith (Real.toNNReal (douglasRachfordContractionRate (L : ℝ) μ γ_low γ_high))
      (douglasRachfordForwardOp (ofFun A₁) A₂ γ) := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hγ_le : γ_low ≤ γ_high := hγ.1.trans hγ.2
  have hγ_high : 0 < γ_high := hγ_low.trans_le hγ_le
  have hβ_lt := douglasRachfordContractionRate_lt_one hL hμ hγ_low hγ_le
  have hβ_nn := douglasRachfordContractionRate_nonneg (L : ℝ) μ γ_low γ_high
  refine ⟨Real.toNNReal_lt_one.mpr hβ_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ hβ_nn, dist_eq_norm, dist_eq_norm]
  have hγ_pos : 0 < γ := hγ_low.trans_le hγ.1
  have hden_γ_pos : 0 < (2 * γ * μ + 1) * (1 + γ * (L : ℝ)) ^ 2 := by positivity
  have hden_le : (2 * γ * μ + 1) * (1 + γ * (L : ℝ)) ^ 2 ≤
      (2 * γ_high * μ + 1) * (1 + γ_high * (L : ℝ)) ^ 2 :=
    mul_le_mul (by gcongr; exact hγ.2)
      (pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ.2) 2) (by positivity) (by positivity)
  have hq_le : (2 * γ_low * μ) / ((2 * γ_high * μ + 1) * (1 + γ_high * (L : ℝ)) ^ 2) ≤
      (2 * γ * μ) / ((2 * γ * μ + 1) * (1 + γ * (L : ℝ)) ^ 2) :=
    div_le_div₀ (by positivity) (by gcongr; exact hγ.1) hden_γ_pos hden_le
  have h1q_pos := (douglasRachfordContractionRate_radicand_bounds hL hμ hγ_low hγ_le).1
  have hbound := douglasRachfordOp_norm_sq_le hA₁_mono hA₁_lip hA₂ hμ hA₂_strong hγ_pos x y
  have hsq :
      ‖douglasRachfordForwardOp (ofFun A₁) A₂ γ x -
        douglasRachfordForwardOp (ofFun A₁) A₂ γ y‖ ^ 2 ≤
      (douglasRachfordContractionRate (L : ℝ) μ γ_low γ_high * ‖x - y‖) ^ 2 := by
    calc
      ‖douglasRachfordForwardOp (ofFun A₁) A₂ γ x - douglasRachfordForwardOp (ofFun A₁) A₂ γ y‖ ^ 2
        ≤ (1 - (2 * γ_low * μ) / ((2 * γ_high * μ + 1) * (1 + γ_high * (L : ℝ)) ^ 2)) *
            ‖x - y‖ ^ 2 := hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      _ = (douglasRachfordContractionRate (L : ℝ) μ γ_low γ_high * ‖x - y‖) ^ 2 := by
          rw [douglasRachfordContractionRate_apply, mul_pow, Real.sq_sqrt h1q_pos.le]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hβ_nn (norm_nonneg _))] at habs

/-- **Moursi–Vandenberghe contraction bound** at a fixed stepsize `γ > 0`. -/
theorem contractingWith_douglasRachfordOp
    {A₁ : H → H} {L : ℝ≥0} (hA₁_mono : IsMonotoneOperator A₁) (hA₁_lip : LipschitzWith L A₁)
    {A₂ : H → Set H} (hA₂ : IsMaximalMonotone A₂) {μ : ℝ} (hμ : 0 < μ)
    (hA₂_strong : IsSetStronglyMonotone μ A₂) {γ : ℝ} (hγ : 0 < γ) :
    ContractingWith (Real.toNNReal (douglasRachfordContractionRate (L : ℝ) μ γ γ))
      (douglasRachfordForwardOp (ofFun A₁) A₂ γ) :=
  contractingWith_douglasRachfordOp_of_mem_Icc
    hA₁_mono hA₁_lip hA₂ hμ hA₂_strong hγ ⟨le_rfl, le_rfl⟩

end DouglasRachfordContraction

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- Closed-form evaluation on `(ofFun id, ofFun id)`: for `0 < γ`,
`douglasRachfordForwardOp (ofFun id) (ofFun id) γ x = ((γ ^ 2 + 1) / (1 + γ) ^ 2) • x`. -/
theorem douglasRachfordOp_ofFun_id_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    douglasRachfordForwardOp (ofFun (id : H → H)) (ofFun (id : H → H)) γ x =
      ((γ ^ 2 + 1) / (1 + γ) ^ 2) • x := by
  have h1γ : 0 < 1 + γ := by positivity
  rw [douglasRachfordForwardOp_apply, resolvent_ofFun_id (by positivity) x,
    show (2 : ℝ) • ((1 + γ)⁻¹ • x) - x = (2 * (1 + γ)⁻¹ - 1) • x by
      rw [smul_smul, sub_smul, one_smul],
    resolvent_ofFun_id (by positivity) _, smul_smul,
    show x - (1 + γ)⁻¹ • x + ((1 + γ)⁻¹ * (2 * (1 + γ)⁻¹ - 1)) • x =
      ((1 : ℝ) - (1 + γ)⁻¹ + (1 + γ)⁻¹ * (2 * (1 + γ)⁻¹ - 1)) • x by
      rw [add_smul, sub_smul, one_smul],
    show (1 : ℝ) - (1 + γ)⁻¹ + (1 + γ)⁻¹ * (2 * (1 + γ)⁻¹ - 1) = (γ ^ 2 + 1) / (1 + γ) ^ 2 by
      field_simp [h1γ.ne']; ring]

/-- **Positive contraction and splitting witness** on `(ofFun id, ofFun id)` in any nontrivial real
Hilbert space: both primal and dual zero sets equal `{0}`, the Douglas–Rachford fixed-point set
equals `{0}`, `douglasRachfordForwardOp` is uniformly contracting on `[γ_low, γ_high]` with rate
`douglasRachfordContractionRate 1 1 γ_low γ_high < 1`, and `douglasRachfordForwardOp ≠ id`
and `≠ 0`. -/
theorem exists_nontrivial_douglasRachfordOp_ofFun_id_contraction (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {γ_low γ_high : ℝ} (hγ_low : 0 < γ_low) (hγ_le : γ_low ≤ γ_high) :
    let A₁ : H → Set H := ofFun (id : H → H)
    let A₂ : H → Set H := ofFun (id : H → H)
    IsMaximalMonotone A₁ ∧ IsMaximalMonotone A₂ ∧
      zeroSet (opAdd A₁ A₂) = {0} ∧ zeroSet (attouchTheraDualOp A₁ A₂) = {0} ∧
      douglasRachfordContractionRate 1 1 γ_low γ_high < 1 ∧
      (∀ γ ∈ Set.Icc γ_low γ_high,
        Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ) = {0} ∧
        ContractingWith (Real.toNNReal (douglasRachfordContractionRate 1 1 γ_low γ_high))
          (douglasRachfordForwardOp A₁ A₂ γ) ∧
        douglasRachfordForwardOp A₁ A₂ γ ≠ id ∧ douglasRachfordForwardOp A₁ A₂ γ ≠ 0) := by
  intro A₁ A₂; obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h1_mono : IsMonotoneOperator (id : H → H) :=
    isSetMonotone_ofFun_iff.mp isSetMonotone_ofFun_id
  have hS : IsSetStronglyMonotone (1 : ℝ) A₂ := by
    rw [isSetStronglyMonotone_ofFun_iff, isStronglyMonotoneOperator_iff]
    intro x y; rw [one_mul, id_eq, id_eq, real_inner_self_eq_norm_sq]
  have hP_eq : zeroSet (opAdd A₁ A₂) = {0} := by
    ext x; simp only [A₁, A₂, mem_zeroSet_opAdd_iff, mem_ofFun_iff, id_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hu1, hu2⟩ ↦ (smul_eq_zero.mp ?_).resolve_left (two_ne_zero : (2 : ℝ) ≠ 0),
      fun hx ↦ ⟨0, hx.symm, by simp [hx]⟩⟩
    rw [two_smul]; nth_rw 2 [← hu2]; rw [← hu1, add_neg_cancel]
  have hD_eq : zeroSet (attouchTheraDualOp A₁ A₂) = {0} := by
    ext y; simp only [A₁, A₂, mem_zeroSet_attouchTheraDualOp_iff, mem_ofFun_iff, id_eq,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hy1, hy2⟩ ↦ (smul_eq_zero.mp ?_).resolve_left (two_ne_zero : (2 : ℝ) ≠ 0),
      fun hy ↦ ⟨0, hy, by simp [hy]⟩⟩
    rw [two_smul]; nth_rw 2 [hy1.trans hy2.symm]; exact add_neg_cancel y
  refine ⟨isMaximalMonotone_ofFun_id, isMaximalMonotone_ofFun_id, hP_eq, hD_eq,
    douglasRachfordContractionRate_lt_one zero_le_one zero_lt_one hγ_low hγ_le, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ_low.trans_le hγ.1
  have hC : ContractingWith (Real.toNNReal (douglasRachfordContractionRate 1 1 γ_low γ_high))
      (douglasRachfordForwardOp A₁ A₂ γ) := by
    simpa using contractingWith_douglasRachfordOp_of_mem_Icc h1_mono LipschitzWith.id
      isMaximalMonotone_ofFun_id zero_lt_one hS hγ_low hγ
  have hfix_eq : Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ) = {0} := by
    rw [IsMaximalMonotone.fixedPoints_douglasRachfordOp_eq_add_smul isMaximalMonotone_ofFun_id
      isMaximalMonotone_ofFun_id isParamonotone_ofFun_id isParamonotone_ofFun_id hγ_pos,
      hP_eq, hD_eq]; ext z; simp
  have hcoeff_lt : (γ ^ 2 + 1) / (1 + γ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  refine ⟨hfix_eq, hC, fun hid ↦ ?_, fun h0 ↦ ?_⟩
  · have hv_eq := congrFun hid v; rw [douglasRachfordOp_ofFun_id_id hγ_pos v, id_eq] at hv_eq
    exact hv ((smul_eq_zero.mp (by rw [sub_smul, one_smul, hv_eq, sub_self] :
      ((γ ^ 2 + 1) / (1 + γ) ^ 2 - 1) • v = 0)).resolve_left (sub_ne_zero.mpr hcoeff_lt.ne))
  · have hv_eq := congrFun h0 v; rw [douglasRachfordOp_ofFun_id_id hγ_pos v] at hv_eq
    exact hv ((smul_eq_zero.mp hv_eq).resolve_left (by positivity :
      (γ ^ 2 + 1) / (1 + γ) ^ 2 ≠ 0))

/-- **Moving-fixed-point positive witness**: for any nonzero `v : H` in a real Hilbert space,
`A₁ = ofFun (· + v)` and `A₂ = ofFun (· - v)` have fixed-point sets
`Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ) = {γ • v}` that are pairwise disjoint
across distinct `γ, δ > 0`. -/
private theorem douglasRachfordOp_movingFixedPoints_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : H} (hv : v ≠ 0) :
    let A₁ : H → Set H := ofFun (fun x ↦ x + v)
    let A₂ : H → Set H := ofFun (fun x ↦ x - v)
    IsMaximalMonotone A₁ ∧ IsMaximalMonotone A₂ ∧ IsParamonotone A₁ ∧ IsParamonotone A₂ ∧
      zeroSet (opAdd A₁ A₂) = {0} ∧ zeroSet (attouchTheraDualOp A₁ A₂) = {v} ∧
      (∀ γ : ℝ, 0 < γ → Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ) = {γ • v}) ∧
      (∀ γ δ : ℝ, 0 < γ → 0 < δ → γ ≠ δ →
        Disjoint (Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ))
          (Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ δ))) ∧
      (∀ γ : ℝ, 0 < γ → ∃ K : ℝ≥0, ContractingWith K (douglasRachfordForwardOp A₁ A₂ γ)) := by
  intro A₁ A₂
  have h1_mono : IsMonotoneOperator (fun x : H ↦ x + v) := fun x y ↦ by
    rw [show (x + v) - (y + v) = x - y by abel, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have h2_mono : IsMonotoneOperator (fun x : H ↦ x - v) := fun x y ↦ by
    rw [show (x - v) - (y - v) = x - y by abel, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hA₁ := isMaximalMonotone_ofFun_of_continuous h1_mono (continuous_id.add continuous_const)
  have hA₂ := isMaximalMonotone_ofFun_of_continuous h2_mono (continuous_id.sub continuous_const)
  have hS₁ : IsSetStronglyMonotone 1 A₁ := by
    rw [isSetStronglyMonotone_ofFun_iff, isStronglyMonotoneOperator_iff]
    intro x y; rw [one_mul, show (x + v) - (y + v) = x - y by abel, real_inner_self_eq_norm_sq]
  have hS₂ : IsSetStronglyMonotone 1 A₂ := by
    rw [isSetStronglyMonotone_ofFun_iff, isStronglyMonotoneOperator_iff]
    intro x y; rw [one_mul, show (x - v) - (y - v) = x - y by abel, real_inner_self_eq_norm_sq]
  have hP₁ := (hS₁.isSetStrictlyMonotone zero_lt_one).isParamonotone
  have hP₂ := (hS₂.isSetStrictlyMonotone zero_lt_one).isParamonotone
  have hP_eq : zeroSet (opAdd A₁ A₂) = {0} := by
    ext x; simp only [A₁, A₂, mem_zeroSet_opAdd_iff, mem_ofFun_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hu1, hu2⟩ ↦ ?_, fun hx ↦ ⟨v, by simp [hx], by simp [hx]⟩⟩
    exact (smul_eq_zero.mp (show (2 : ℝ) • x = 0 by
      calc (2 : ℝ) • x = (x + v) + (x - v) := by rw [two_smul]; abel
        _ = u + -u := by rw [← hu1, ← hu2]
        _ = 0 := add_neg_cancel u)).resolve_left two_ne_zero
  have hD_eq : zeroSet (attouchTheraDualOp A₁ A₂) = {v} := by
    ext y; simp only [A₁, A₂, mem_zeroSet_attouchTheraDualOp_iff, mem_ofFun_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨w, hy1, hy2⟩ ↦ ?_, fun hy ↦ ⟨0, by simp [hy], by simp [hy]⟩⟩
    have hw0 : w = 0 := (smul_eq_zero.mp (show (2 : ℝ) • w = 0 by
      calc (2 : ℝ) • w = (w + v) + (w - v) := by rw [two_smul]; abel
        _ = y + -y := by rw [← hy1, ← hy2]
        _ = 0 := add_neg_cancel y)).resolve_left two_ne_zero
    subst hw0; simpa using hy1
  have hfix :
      ∀ γ : ℝ, 0 < γ → Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ) = {γ • v} := by
    intro γ hγ
    rw [IsMaximalMonotone.fixedPoints_douglasRachfordOp_eq_add_smul hA₁ hA₂ hP₁ hP₂ hγ,
      hP_eq, hD_eq]
    ext x; simp
  refine ⟨hA₁, hA₂, hP₁, hP₂, hP_eq, hD_eq, hfix, fun γ δ hγ hδ hne ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [hfix γ hγ, hfix δ hδ, Set.disjoint_singleton]
    exact fun heq ↦ hne (sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, heq, sub_self])).resolve_right hv))
  · exact ⟨_, contractingWith_douglasRachfordOp h1_mono (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        show (x + v) - (y + v) = x - y by abel]) hA₂ zero_lt_one hS₂ hγ⟩

/-- Existence of a moving-fixed-point Douglas–Rachford witness on any nontrivial real Hilbert
space. -/
theorem exists_nontrivial_douglasRachfordOp_movingFixedPoints (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ A₁ A₂ : H → Set H, IsMaximalMonotone A₁ ∧ IsMaximalMonotone A₂ ∧
      IsParamonotone A₁ ∧ IsParamonotone A₂ ∧
      (∀ γ δ : ℝ, 0 < γ → 0 < δ → γ ≠ δ →
        (Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ)).Nonempty ∧
        Disjoint (Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ γ))
          (Function.fixedPoints (douglasRachfordForwardOp A₁ A₂ δ))) ∧
      (∀ γ : ℝ, 0 < γ → ∃ K : ℝ≥0, ContractingWith K (douglasRachfordForwardOp A₁ A₂ γ)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨hA₁, hA₂, hP₁, hP₂, _, _, hfix, hdisj, hcontr⟩ :=
    douglasRachfordOp_movingFixedPoints_witness hv
  exact ⟨_, _, hA₁, hA₂, hP₁, hP₂, fun γ δ hγ hδ hne ↦
    ⟨by rw [hfix γ hγ]; exact Set.singleton_nonempty _, hdisj γ δ hγ hδ hne⟩, hcontr⟩

/-- Evaluation of the Douglas–Rachford operator on zero operators:
`douglasRachfordForwardOp (ofFun 0) (ofFun 0) γ = id` for all `γ > 0`. -/
theorem douglasRachfordOp_ofFun_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {γ : ℝ} (hγ : 0 < γ) :
    douglasRachfordForwardOp (ofFun (0 : H → H)) (ofFun (0 : H → H)) γ = id := by
  have hres : ∀ x : H, resolvent (ofFun (0 : H → H)) γ x = x := fun x ↦
    ((isMaximalMonotone_zero.eq_resolvent_iff hγ).mpr ⟨0, rfl, by simp⟩).symm
  funext x; rw [douglasRachfordForwardOp_apply, hres x, show (2 : ℝ) • x - x = x by module, hres x,
    sub_self, zero_add, id_eq]

/-- **Sharpness failure witness when `μ = 0`**: on any nontrivial real Hilbert space,
`A₁ = 0` (monotone and `0`-Lipschitz) and `A₂ = ofFun 0` (maximally monotone and
`0`-strongly monotone) yield `douglasRachfordForwardOp (ofFun 0) (ofFun 0) γ = id`, which has
distinct fixed points and fails `ContractingWith K` for every `γ > 0` and every `K : ℝ≥0`. -/
theorem exists_nontrivial_not_contractingWith_douglasRachfordOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ A₁_fun : H → H, ∃ A₂ : H → Set H,
      IsMonotoneOperator A₁_fun ∧ LipschitzWith (0 : ℝ≥0) A₁_fun ∧
      IsMaximalMonotone A₂ ∧ IsSetStronglyMonotone 0 A₂ ∧
      ∀ γ : ℝ, 0 < γ → ∀ K : ℝ≥0,
        ¬ ContractingWith K (douglasRachfordForwardOp (ofFun A₁_fun) A₂ γ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hS0 : IsSetStronglyMonotone 0 (ofFun (0 : H → H)) := by
    rw [isSetStronglyMonotone_iff]; intro x y u v hu hv
    simp only [mem_ofFun_iff, Pi.zero_apply] at hu hv; subst hu; subst hv; simp
  refine ⟨0, ofFun 0, fun _ _ ↦ by simp, LipschitzWith.const' 0, isMaximalMonotone_zero, hS0,
    fun γ hγ K hK ↦ ?_⟩
  exact hv (hK.fixedPoint_unique'
    (by rw [douglasRachfordOp_ofFun_zero hγ]; rfl) (by rw [douglasRachfordOp_ofFun_zero hγ]; rfl))

end Witnesses

end PaperLib.MonotoneOperator
