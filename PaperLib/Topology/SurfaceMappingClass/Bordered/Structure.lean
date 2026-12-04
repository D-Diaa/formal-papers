module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.SurfaceMappingClass.Bordered.Orientation

import PaperLib.Dynamics.Circle.TranslationQuasimorphism
import PaperLib.Topology.SurfaceMappingClass.AnnulusIsotopy
import PaperLib.LowDimTopology.MappingClassGroup.Bordered.StandardAction

/-!
# Capping Exact Sequence and $2g$-Chain Structure of $\mathrm{Mod}(\Sigma_g^1)$

This pillar leaf module develops the two structural mapping class group theorems for the
once-bordered surface `TopologicalSpace.StandardSurface g 1 0` ($\Sigma_g^1$, $g \ge 1$):

1. **Capping exact sequence (`@[megatheorem_corollary]`, proved from
   `PaperLib.Topology.SurfaceMappingClass.exists_standardBoundaryAction_capping`)**:
   - `TopologicalSpace.capping_exact_and_central_twist`: for $g \ge 1$, the boundary Dehn twist
     $T_d$ is central of infinite order in $\mathrm{Mod}(\Sigma_g^1)$, and `cappingOrientedHom g`
     fits into the central short exact sequence
     $1 \to \langle T_d \rangle \to \mathrm{Mod}(\Sigma_g^1) \to \mathrm{Mod}^+(\Sigma_{g, 1})
     \to 1$ (Farb--Margalit, *A Primer on Mapping Class Groups*, Prop. 3.19, Fact 3.8, Thm. 4.6).
2. **Canonical megatheorem**:
   - `TopologicalSpace.chain_relation_and_abelianization`: for $g \ge 1$, existence of a $2g$-chain
     of twists satisfying the braid, commutation, and $2g$-chain relations
     $(a_1 \cdots a_{2g})^{4g + 2} = (a_1^2 a_2 \cdots a_{2g})^{4g} = T_d$ whose first twist
     normally generates $\mathrm{Mod}(\Sigma_g^1)$, finite generation of $\mathrm{Mod}(\Sigma_g^1)$,
     and vanishing of $\mathrm{Hom}(\mathrm{Mod}(\Sigma_g^1), \mathbb{Z})$ for $g \ge 2$
     (Farb--Margalit, Prop. 4.12, Sec. 4.4.1, Ch. 4, Thm. 5.2; Humphries 1979; Powell 1978;
     Harer 1983; Korkmaz 2002).
3. **Standard `@[megatheorem_corollary]` consequences**:
   - Centrality, normality of $\langle T_d \rangle$, infinite order, nontriviality, quotient
     isomorphism `cappingQuotientMulEquiv`, finite generation and countability of
     $\mathrm{Mod}(\Sigma_g^1)$ and $\mathrm{Mod}^+(\Sigma_{g, 1})$, vanishing of homomorphisms
     into `Multiplicative ℤ` and $\langle T_d \rangle$ for $g \ge 2$, root-generating sets
     `exists_root_generating_set_bordered`, and automatic rigidity of capping-trivial automorphisms
     `mulAut_eq_one_of_cappingOrientedHom_eq`.
4. **Unmarked base cases under standard Lean axioms and sharpness witnesses**:
   - `TopologicalSpace.subsingleton_relMappingClassGroup_closedUnitDisk`: Alexander's trick on the
     closed unit disk rel unit circle, establishing the $g = 0$ sharpness witness for $1 \le g$.
   - `TopologicalSpace.annulus_relMappingClassGroup_central_infinite_order`: centrality, infinite
     order, and cyclic generation of the model twist on `(CompactAnnulus, annulusBoundary)`.
   - `TopologicalSpace.boundaryTwist_mem_ker_cappingOrientedHom`: unconditional containment
     $T_d \in \ker(\mathrm{Cap})$ for all $g \in \mathbb{N}$.

## Main declarations

- `TopologicalSpace.capping_exact_and_central_twist`,
  `TopologicalSpace.chain_relation_and_abelianization`
- `TopologicalSpace.boundaryTwist_mem_center`, `TopologicalSpace.normal_zpowers_boundaryTwist`,
  `TopologicalSpace.zpow_boundaryTwist_injective`, `TopologicalSpace.boundaryTwist_ne_one`,
  `TopologicalSpace.boundaryTwist_sq_ne_one`, `TopologicalSpace.cappingOrientedHom_surjective`,
  `TopologicalSpace.ker_cappingOrientedHom`, `TopologicalSpace.cappingQuotientMulEquiv`,
  `TopologicalSpace.cappingQuotientMulEquiv_mk`, `TopologicalSpace.fg_borderedMappingClassGroup`,
  `TopologicalSpace.countable_borderedMappingClassGroup`,
  `TopologicalSpace.countable_orientedPuncturedMod`,
  `TopologicalSpace.hom_multiplicative_int_eq_one`,
  `TopologicalSpace.hom_zpowers_boundaryTwist_eq_one`,
  `TopologicalSpace.exists_root_generating_set_bordered`,
  `TopologicalSpace.nontrivial_borderedMappingClassGroup`,
  `TopologicalSpace.mulAut_eq_one_of_cappingOrientedHom_eq`
- `TopologicalSpace.subsingleton_relMappingClassGroup_closedUnitDisk`,
  `TopologicalSpace.annulus_relMappingClassGroup_central_infinite_order`,
  `TopologicalSpace.boundaryTwist_mem_ker_cappingOrientedHom`

## Source correspondence

- `\label{thm:bordered-capping-exact-sequence}`:
  `TopologicalSpace.capping_exact_and_central_twist`,
  `TopologicalSpace.boundaryTwist_mem_center`, `TopologicalSpace.normal_zpowers_boundaryTwist`,
  `TopologicalSpace.zpow_boundaryTwist_injective`, `TopologicalSpace.boundaryTwist_ne_one`,
  `TopologicalSpace.boundaryTwist_sq_ne_one`, `TopologicalSpace.cappingOrientedHom_surjective`,
  `TopologicalSpace.ker_cappingOrientedHom`, `TopologicalSpace.cappingQuotientMulEquiv`,
  `TopologicalSpace.cappingQuotientMulEquiv_mk`,
  `TopologicalSpace.nontrivial_borderedMappingClassGroup`.
- `\label{thm:bordered-chain-relation}`:
  `TopologicalSpace.chain_relation_and_abelianization`,
  `TopologicalSpace.fg_borderedMappingClassGroup`,
  `TopologicalSpace.countable_borderedMappingClassGroup`,
  `TopologicalSpace.countable_orientedPuncturedMod`,
  `TopologicalSpace.hom_multiplicative_int_eq_one`,
  `TopologicalSpace.hom_zpowers_boundaryTwist_eq_one`.
- `\label{cor:bordered-chain-corollaries}`:
  `TopologicalSpace.exists_root_generating_set_bordered`,
  `TopologicalSpace.mulAut_eq_one_of_cappingOrientedHom_eq`.
- `\label{prop:bordered-g0-annulus-sharpness}`:
  `TopologicalSpace.subsingleton_relMappingClassGroup_closedUnitDisk`,
  `TopologicalSpace.annulus_relMappingClassGroup_central_infinite_order`,
  `TopologicalSpace.boundaryTwist_mem_ker_cappingOrientedHom`.
-/

public section

noncomputable section

namespace TopologicalSpace

/-! ### 1. Base Cases and Sharpness Witnesses (under standard Lean axioms) -/

/-- **Alexander's trick on the closed unit disk (`g = 0` sharpness witness)**: the relative mapping
class group of the closed unit disk `Metric.closedBall (0 : ℂ) 1` fixing the unit circle
`Metric.sphere (0 : ℂ) 1` pointwise is trivial. This demonstrates that the genus hypothesis
`1 ≤ g` in `capping_exact_and_central_twist` is strictly necessary for infinite order of the
boundary Dehn twist. -/
theorem subsingleton_relMappingClassGroup_closedUnitDisk :
    Subsingleton (Homeomorph.RelMappingClassGroup (Metric.closedBall (0 : ℂ) 1)
      ((Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ⁻¹' Metric.sphere (0 : ℂ) 1)) := by
  have hset : ((Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ⁻¹' Metric.sphere (0 : ℂ) 1) =
      Homeomorph.closedBallBoundarySphere ℂ := by
    ext z; simp
  exact Equiv.subsingleton (Homeomorph.RelMappingClassGroup.setCongr hset).toEquiv

/-- **Under standard Lean axioms, compact annulus base case**: on `(CompactAnnulus,
annulusBoundary)`, the fundamental
annular Dehn twist `annulusTwistHom (Multiplicative.ofAdd 1)` is central, has infinite order, and
generates the entire relative mapping class group. -/
theorem annulus_relMappingClassGroup_central_infinite_order :
    annulusTwistHom (Multiplicative.ofAdd 1) ∈
      Subgroup.center (Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary) ∧
    Function.Injective (fun k : ℤ ↦ (annulusTwistHom (Multiplicative.ofAdd 1)) ^ k) ∧
    Subgroup.zpowers (annulusTwistHom (Multiplicative.ofAdd 1)) = ⊤ := by
  have hzpow (k : ℤ) :
      (annulusTwistHom (Multiplicative.ofAdd 1)) ^ k =
        annulusTwistHom (Multiplicative.ofAdd k) := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨Subgroup.mem_center_iff.mpr fun y ↦ ?_, fun k₁ k₂ hk ↦ ?_, eq_top_iff.mpr fun y _ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := relMappingClassGroupCompactAnnulusMulEquiv.surjective y
    rw [relMappingClassGroupCompactAnnulusMulEquiv_apply, ← map_mul, ← map_mul, mul_comm]
  · dsimp only at hk
    rw [hzpow, hzpow] at hk
    exact Multiplicative.ofAdd.injective (annulusTwistHom_injective hk)
  · obtain ⟨g, rfl⟩ := relMappingClassGroupCompactAnnulusMulEquiv.surjective y
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨Multiplicative.toAdd g, ?_⟩
    rw [hzpow, ofAdd_toAdd, relMappingClassGroupCompactAnnulusMulEquiv_apply]

/-- For every genus `g : ℕ`, the boundary Dehn twist `boundaryTwist g 1 0 0` lies in the kernel of
`cappingOrientedHom g`. -/
theorem boundaryTwist_mem_ker_cappingOrientedHom (g : ℕ) :
    boundaryTwist g 1 0 0 ∈ (cappingOrientedHom g).ker := by
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  rw [coe_cappingOrientedHom_apply, Subgroup.coe_one]
  exact cappingHom_boundaryTwist g

/-! ### 2. Capping Exact Sequence (Derived) and $2g$-Chain Megatheorem -/

/-- **Capping Exact Sequence and Centrality of the Boundary Twist** (Farb--Margalit, *A Primer on
Mapping Class Groups*, Prop. 3.19, Fact 3.8, and Thm. 4.6; Rourke--Wiest 2000, Thm. 1.1): for
every genus $g \ge 1$, the boundary Dehn twist `boundaryTwist g 1 0 0` lies in the center of
`BorderedMappingClassGroup g 1 0` and has infinite order, and the capping homomorphism
`cappingOrientedHom g : BorderedMappingClassGroup g 1 0 →* orientedPuncturedMod g` is surjective
with kernel `Subgroup.zpowers (boundaryTwist g 1 0 0)`. Proved from
`PaperLib.Topology.SurfaceMappingClass.exists_standardBoundaryAction_capping`. -/
@[megatheorem_corollary]
theorem capping_exact_and_central_twist (g : ℕ) (hg : 1 ≤ g) :
    boundaryTwist g 1 0 0 ∈ Subgroup.center (BorderedMappingClassGroup g 1 0) ∧
    Function.Injective (fun k : ℤ ↦ (boundaryTwist g 1 0 0) ^ k) ∧
    Function.Surjective (cappingOrientedHom g) ∧
    (cappingOrientedHom g).ker = Subgroup.zpowers (boundaryTwist g 1 0 0) := by
  obtain ⟨ρ, hstd, -, -, hcap⟩ :=
    PaperLib.Topology.SurfaceMappingClass.exists_standardBoundaryAction_capping g 1 0
      (by omega) (by omega) 0
  obtain ⟨hρ_inj, hρ_td, -⟩ :=
    (PaperLib.TopologicalSpace.isStandardBoundaryAction_iff g 1 0 0 ρ).mp hstd
  obtain ⟨ρbar, hρbar_inj, hρbar_op, hcomm, hpull⟩ :=
    (PaperLib.Topology.SurfaceMappingClass.isCappingLiftAction_iff g ρ).mp (hcap rfl rfl)
  have hρ_zpow (k : ℤ) :
      ρ ((boundaryTwist g 1 0 0) ^ k) = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd k) := by
    rw [map_zpow, hρ_td, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro y
    apply hρ_inj
    rw [map_mul, map_mul, hρ_td]
    exact Subgroup.mem_center_iff.mp (CircleDeg1Lift.intShiftHom_mem_center _) (ρ y)
  · intro k₁ k₂ hk
    have h1 := congrArg ρ hk
    rw [hρ_zpow k₁, hρ_zpow k₂] at h1
    exact Multiplicative.ofAdd.injective (CircleDeg1Lift.injective_intShiftHom h1)
  · intro y
    obtain ⟨F, hF⟩ := (CircleDeg1Lift.mem_range_toUnitAddCircleHomeo_iff (ρbar y)).mpr (hρbar_op y)
    obtain ⟨x, hx⟩ := hpull F ⟨y, hF⟩
    refine ⟨x, hρbar_inj ?_⟩
    rw [← hcomm x, hx, hF]
  · ext x
    constructor
    · intro hx
      rw [MonoidHom.mem_ker] at hx
      have h1 : CircleDeg1Lift.toUnitAddCircleHomeo (ρ x) = 1 := by
        rw [hcomm x, hx, map_one]
      obtain ⟨k, hk⟩ := (CircleDeg1Lift.toUnitAddCircleHomeo_eq_one_iff (ρ x)).mp h1
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨k, hρ_inj ?_⟩
      rw [hρ_zpow, hk]
    · intro hx
      exact Subgroup.zpowers_le.mpr (boundaryTwist_mem_ker_cappingOrientedHom g) hx

/-- **$2g$-Chain Relation, Normal Generation, Finite Generation, and Abelianization**
(Farb--Margalit, *A Primer on Mapping Class Groups*, Prop. 4.12, Sec. 4.4.1, Ch. 4, and Thm. 5.2;
Humphries 1979; Powell 1978; Harer 1983; Korkmaz 2002): for every genus $g \ge 1$,
`BorderedMappingClassGroup g 1 0` is finitely generated and admits a $2g$-chain of mapping classes
$a_0, \dots, a_{2g - 1}$ satisfying the braid relations, distant commutation relations, the
$2g$-chain relations $(a_0 \cdots a_{2g - 1})^{4g + 2} = T_d$ and
$(a_0^2 a_1 \cdots a_{2g - 1})^{4g} = T_d$, and normal generation by $a_0$; moreover, when
$g \ge 2$, every homomorphism `BorderedMappingClassGroup g 1 0 →* Multiplicative ℤ` is trivial. -/
megatheorem chain_relation_and_abelianization (g : ℕ) (hg : 1 ≤ g) :
    (∃ a : Fin (2 * g) → BorderedMappingClassGroup g 1 0,
      (∀ i : Fin (2 * g), (hi : i.1 + 1 < 2 * g) →
        a i * a ⟨i.1 + 1, hi⟩ * a i = a ⟨i.1 + 1, hi⟩ * a i * a ⟨i.1 + 1, hi⟩) ∧
      (∀ i j : Fin (2 * g), i.1 + 1 < j.1 → Commute (a i) (a j)) ∧
      (List.ofFn a).prod ^ (4 * g + 2) = boundaryTwist g 1 0 0 ∧
      (a ⟨0, by omega⟩ * (List.ofFn a).prod) ^ (4 * g) = boundaryTwist g 1 0 0 ∧
      Subgroup.closure
        {x : BorderedMappingClassGroup g 1 0 |
          ∃ h, x = h * a ⟨0, by omega⟩ * h⁻¹} = ⊤) ∧
    Group.FG (BorderedMappingClassGroup g 1 0) ∧
    (2 ≤ g → ∀ (η : BorderedMappingClassGroup g 1 0 →* Multiplicative ℤ) (x), η x = 1)

/-! ### 3. Standard Corollaries -/

/-- For `1 ≤ g`, the boundary Dehn twist `boundaryTwist g 1 0 0` lies in the center of
`BorderedMappingClassGroup g 1 0`. -/
@[megatheorem_corollary]
theorem boundaryTwist_mem_center (g : ℕ) (hg : 1 ≤ g) :
    boundaryTwist g 1 0 0 ∈ Subgroup.center (BorderedMappingClassGroup g 1 0) :=
  (capping_exact_and_central_twist g hg).1

/-- For `1 ≤ g`, the cyclic subgroup `Subgroup.zpowers (boundaryTwist g 1 0 0)` is normal in
`BorderedMappingClassGroup g 1 0`. -/
@[megatheorem_corollary]
theorem normal_zpowers_boundaryTwist (g : ℕ) (hg : 1 ≤ g) :
    (Subgroup.zpowers (boundaryTwist g 1 0 0)).Normal := by
  rw [← (capping_exact_and_central_twist g hg).2.2.2]
  exact (cappingOrientedHom g).normal_ker

/-- For `1 ≤ g`, the integer powers of `boundaryTwist g 1 0 0` are pairwise distinct. -/
@[megatheorem_corollary]
theorem zpow_boundaryTwist_injective (g : ℕ) (hg : 1 ≤ g) :
    Function.Injective (fun k : ℤ ↦ (boundaryTwist g 1 0 0) ^ k) :=
  (capping_exact_and_central_twist g hg).2.1

/-- For `1 ≤ g`, the boundary Dehn twist `boundaryTwist g 1 0 0` is nontrivial. -/
@[megatheorem_corollary]
theorem boundaryTwist_ne_one (g : ℕ) (hg : 1 ≤ g) : boundaryTwist g 1 0 0 ≠ 1 := fun h ↦
  one_ne_zero <| zpow_boundaryTwist_injective g hg (by simpa using h)

/-- For `1 ≤ g`, the square `(boundaryTwist g 1 0 0) ^ 2` is nontrivial. -/
@[megatheorem_corollary]
theorem boundaryTwist_sq_ne_one (g : ℕ) (hg : 1 ≤ g) : boundaryTwist g 1 0 0 ^ 2 ≠ 1 := fun h ↦
  (by decide : (2 : ℤ) ≠ 0) <| zpow_boundaryTwist_injective g hg (by
    change (boundaryTwist g 1 0 0) ^ ((2 : ℕ) : ℤ) = (boundaryTwist g 1 0 0) ^ (0 : ℤ)
    simpa [zpow_natCast] using h)

/-- For `1 ≤ g`, the bordered mapping class group `BorderedMappingClassGroup g 1 0` is
nontrivial. -/
@[megatheorem_corollary]
theorem nontrivial_borderedMappingClassGroup (g : ℕ) (hg : 1 ≤ g) :
    Nontrivial (BorderedMappingClassGroup g 1 0) :=
  ⟨⟨boundaryTwist g 1 0 0, 1, boundaryTwist_ne_one g hg⟩⟩

/-- For `1 ≤ g`, `cappingOrientedHom g` is surjective onto `orientedPuncturedMod g`. -/
@[megatheorem_corollary]
theorem cappingOrientedHom_surjective (g : ℕ) (hg : 1 ≤ g) :
    Function.Surjective (cappingOrientedHom g) :=
  (capping_exact_and_central_twist g hg).2.2.1

/-- For `1 ≤ g`, the kernel of `cappingOrientedHom g` equals
`Subgroup.zpowers (boundaryTwist g 1 0 0)`. -/
@[megatheorem_corollary]
theorem ker_cappingOrientedHom (g : ℕ) (hg : 1 ≤ g) :
    (cappingOrientedHom g).ker = Subgroup.zpowers (boundaryTwist g 1 0 0) :=
  (capping_exact_and_central_twist g hg).2.2.2

/-- Canonical group isomorphism
`BorderedMappingClassGroup g 1 0 ⧸ Subgroup.zpowers (boundaryTwist g 1 0 0) ≃*`
`orientedPuncturedMod g` induced by `cappingOrientedHom g` for `1 ≤ g`. -/
@[megatheorem_corollary]
def cappingQuotientMulEquiv (g : ℕ) (hg : 1 ≤ g) :
    @MulEquiv
      (BorderedMappingClassGroup g 1 0 ⧸ Subgroup.zpowers (boundaryTwist g 1 0 0))
      (orientedPuncturedMod g)
      (@QuotientGroup.Quotient.group _ _ _ (normal_zpowers_boundaryTwist g hg)).toMul
      inferInstance :=
  @MulEquiv.trans _ _ _
    (@QuotientGroup.Quotient.group _ _ _ (normal_zpowers_boundaryTwist g hg)).toMul _ _
    (@QuotientGroup.quotientMulEquivOfEq _ _ _ _
      (normal_zpowers_boundaryTwist g hg) inferInstance (ker_cappingOrientedHom g hg).symm)
    (QuotientGroup.quotientKerEquivOfSurjective (cappingOrientedHom g)
      (cappingOrientedHom_surjective g hg))

/-- Evaluation of `cappingQuotientMulEquiv g hg` on a coset `QuotientGroup.mk x`. -/
@[megatheorem_corollary, simp, grind =]
theorem cappingQuotientMulEquiv_mk (g : ℕ) (hg : 1 ≤ g) (x : BorderedMappingClassGroup g 1 0) :
    cappingQuotientMulEquiv g hg (QuotientGroup.mk x) = cappingOrientedHom g x := by rfl

/-- For `1 ≤ g`, `BorderedMappingClassGroup g 1 0` is finitely generated. -/
@[megatheorem_corollary]
theorem fg_borderedMappingClassGroup (g : ℕ) (hg : 1 ≤ g) :
    Group.FG (BorderedMappingClassGroup g 1 0) :=
  (chain_relation_and_abelianization g hg).2.1

/-- For `1 ≤ g`, `BorderedMappingClassGroup g 1 0` is countable. -/
@[megatheorem_corollary]
theorem countable_borderedMappingClassGroup (g : ℕ) (hg : 1 ≤ g) :
    Countable (BorderedMappingClassGroup g 1 0) := by
  obtain ⟨S, hS⟩ := (fg_borderedMappingClassGroup g hg).out
  let eval : List S → BorderedMappingClassGroup g 1 0 := fun w ↦ (w.map Subtype.val).prod
  have hsurj : Function.Surjective eval := fun x ↦ by
    have hx : x ∈ Subsemigroup.closure (S : Set (BorderedMappingClassGroup g 1 0)) := by
      rw [hS]; trivial
    refine Subsemigroup.closure_induction (p := fun y _ ↦ ∃ w, eval w = y)
      (fun y hy ↦ ⟨[⟨y, hy⟩], by simp [eval]⟩)
      (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ ++ w₂, by rw [← hw₁, ← hw₂]; simp [eval]⟩) hx
  exact hsurj.countable

/-- For `1 ≤ g`, `orientedPuncturedMod g` is countable. -/
@[megatheorem_corollary]
theorem countable_orientedPuncturedMod (g : ℕ) (hg : 1 ≤ g) :
    Countable (orientedPuncturedMod g) := by
  have := countable_borderedMappingClassGroup g hg
  exact (cappingOrientedHom_surjective g hg).countable

/-- For `2 ≤ g`, every group homomorphism `BorderedMappingClassGroup g 1 0 →* Multiplicative ℤ`
is trivial. -/
@[megatheorem_corollary]
theorem hom_multiplicative_int_eq_one (g : ℕ) (hg : 2 ≤ g)
    (η : BorderedMappingClassGroup g 1 0 →* Multiplicative ℤ)
    (x : BorderedMappingClassGroup g 1 0) : η x = 1 :=
  (chain_relation_and_abelianization g (by omega)).2.2 hg η x

/-- Under standard Lean axioms, isomorphism `Multiplicative ℤ ≃* Subgroup.zpowers z` for any
infinite-order `z`. -/
private noncomputable def zpowersMulEquivOfInjective {G : Type*} [Group G] (z : G)
    (hinj : Function.Injective (fun k : ℤ ↦ z ^ k)) : Multiplicative ℤ ≃* Subgroup.zpowers z :=
  MulEquiv.ofBijective
    ((zpowersHom G z).codRestrict (Subgroup.zpowers z) fun k ↦
      Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd k, rfl⟩)
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective <| hinj (congrArg Subtype.val h),
      fun ⟨_, hy⟩ ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        exact ⟨Multiplicative.ofAdd k, Subtype.ext (by simp)⟩⟩

/-- For `2 ≤ g`, every group homomorphism
`BorderedMappingClassGroup g 1 0 →* Subgroup.zpowers (boundaryTwist g 1 0 0)` is trivial. -/
@[megatheorem_corollary]
theorem hom_zpowers_boundaryTwist_eq_one (g : ℕ) (hg : 2 ≤ g)
    (η : BorderedMappingClassGroup g 1 0 →* Subgroup.zpowers (boundaryTwist g 1 0 0))
    (x : BorderedMappingClassGroup g 1 0) : η x = 1 := by
  let e := (zpowersMulEquivOfInjective (boundaryTwist g 1 0 0)
    (zpow_boundaryTwist_injective g (by omega))).symm
  have h1 : e (η x) = 1 := hom_multiplicative_int_eq_one g hg (e.toMonoidHom.comp η) x
  exact e.injective (h1.trans e.map_one.symm)

/-- For `1 ≤ g`, `BorderedMappingClassGroup g 1 0` is generated by a set `S` every element of
which has a nonzero integer power equal to a nonzero integer power of `boundaryTwist g 1 0 0`. -/
@[megatheorem_corollary]
theorem exists_root_generating_set_bordered (g : ℕ) (hg : 1 ≤ g) :
    ∃ S : Set (BorderedMappingClassGroup g 1 0),
      Subgroup.closure S = ⊤ ∧
      ∀ s ∈ S, ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ s ^ m = (boundaryTwist g 1 0 0) ^ n := by
  obtain ⟨a, -, -, hX, hY, hcl⟩ := (chain_relation_and_abelianization g hg).1
  set X : BorderedMappingClassGroup g 1 0 := (List.ofFn a).prod
  set Y : BorderedMappingClassGroup g 1 0 := a ⟨0, by omega⟩ * X
  let S : Set (BorderedMappingClassGroup g 1 0) :=
    {x | ∃ h, x = h * X * h⁻¹} ∪ {x | ∃ h, x = h * Y * h⁻¹}
  have hcent (h : BorderedMappingClassGroup g 1 0) :
      h * boundaryTwist g 1 0 0 * h⁻¹ = boundaryTwist g 1 0 0 := by
    rw [Subgroup.mem_center_iff.mp (boundaryTwist_mem_center g hg) h, mul_inv_cancel_right]
  refine ⟨S, eq_top_iff.mpr ?_, ?_⟩
  · rw [← hcl, Subgroup.closure_le]
    rintro _ ⟨h, rfl⟩
    have hmul : h * a ⟨0, by omega⟩ * h⁻¹ = (h * Y * h⁻¹) * (h * X * h⁻¹)⁻¹ := by
      simp only [Y]; group
    rw [hmul]
    exact mul_mem (Subgroup.subset_closure (Or.inr ⟨h, rfl⟩))
      (inv_mem (Subgroup.subset_closure (Or.inl ⟨h, rfl⟩)))
  · rintro s (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨((4 * g + 2 : ℕ) : ℤ), 1, by omega, one_ne_zero, ?_⟩
      rw [zpow_natCast, zpow_one, conj_pow, hX, hcent]
    · refine ⟨((4 * g : ℕ) : ℤ), 1, by omega, one_ne_zero, ?_⟩
      rw [zpow_natCast, zpow_one, conj_pow, hY, hcent]

/-- **Automatic rigidity of capping-trivial automorphisms**: for every `1 ≤ g`, any automorphism
`Φ` of `BorderedMappingClassGroup g 1 0` satisfying `cappingOrientedHom g (Φ x) =
cappingOrientedHom g x` for all `x` is the identity (in particular, it fixes `boundaryTwist g 1 0 0`
and cannot invert it). -/
@[megatheorem_corollary]
theorem mulAut_eq_one_of_cappingOrientedHom_eq (g : ℕ) (hg : 1 ≤ g)
    (Φ : MulAut (BorderedMappingClassGroup g 1 0))
    (hΦ : ∀ x, cappingOrientedHom g (Φ x) = cappingOrientedHom g x) : Φ = 1 := by
  have hmem (x : BorderedMappingClassGroup g 1 0) :
      Φ x * x⁻¹ ∈ Subgroup.zpowers (boundaryTwist g 1 0 0) := by
    rw [← ker_cappingOrientedHom g hg, MonoidHom.mem_ker, map_mul, map_inv, hΦ, mul_inv_cancel]
  let ψ : BorderedMappingClassGroup g 1 0 →* Subgroup.zpowers (boundaryTwist g 1 0 0) :=
    { toFun := fun x ↦ ⟨Φ x * x⁻¹, hmem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hmem y)
        have hc := Subgroup.mem_center_iff.mp
          (hk ▸ zpow_mem (boundaryTwist_mem_center g hg) k) x⁻¹
        change Φ (x * y) * (x * y)⁻¹ = (Φ x * x⁻¹) * (Φ y * y⁻¹)
        rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (Φ y) y⁻¹ x⁻¹, hc.symm, mul_assoc]) }
  let e := zpowersMulEquivOfInjective (boundaryTwist g 1 0 0) (zpow_boundaryTwist_injective g hg)
  let η : BorderedMappingClassGroup g 1 0 →* Multiplicative ℤ := e.symm.toMonoidHom.comp ψ
  have hη_spec (x : BorderedMappingClassGroup g 1 0) :
      (boundaryTwist g 1 0 0) ^ Multiplicative.toAdd (η x) = Φ x * x⁻¹ :=
    congrArg Subtype.val (e.apply_symm_apply (ψ x))
  obtain ⟨a, hbraid, -, hX, -, hcl⟩ := (chain_relation_and_abelianization g hg).1
  have hη_eq : ∀ i : Fin (2 * g), η (a i) = η (a ⟨0, by omega⟩) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm : m < 2 * g := by omega
      have hbr := congrArg η (hbraid ⟨m, hm⟩ hk)
      simp only [map_mul] at hbr
      have h2 : η (a ⟨m, hm⟩) * (η (a ⟨m + 1, hk⟩) * η (a ⟨m, hm⟩)) =
          η (a ⟨m + 1, hk⟩) * (η (a ⟨m + 1, hk⟩) * η (a ⟨m, hm⟩)) := by
        rw [← mul_assoc, hbr]; ac_rfl
      exact (mul_right_cancel h2).symm.trans (ih hm)
  have hη_prod :
      Multiplicative.toAdd (η (List.ofFn a).prod) =
        (2 * g : ℤ) * Multiplicative.toAdd (η (a ⟨0, by omega⟩)) := by
    have hconst : (List.ofFn (fun i ↦ η (a i))).prod = η (a ⟨0, by omega⟩) ^ (2 * g) := by
      rw [show (fun i ↦ η (a i)) = fun _ : Fin (2 * g) ↦ η (a ⟨0, by omega⟩) from funext hη_eq,
        List.ofFn_const, List.prod_replicate]
    rw [map_list_prod, List.map_ofFn, show (η ∘ a) = (fun i ↦ η (a i)) from rfl, hconst,
      toAdd_pow, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hη_td :
      Multiplicative.toAdd (η (boundaryTwist g 1 0 0)) =
        ((4 * g + 2 : ℤ) * (2 * g : ℤ)) * Multiplicative.toAdd (η (a ⟨0, by omega⟩)) := by
    rw [← hX, map_pow, toAdd_pow, nsmul_eq_mul, hη_prod]; push_cast; ring
  have hΦ_td_inv : Φ (boundaryTwist g 1 0 0) = boundaryTwist g 1 0 0 ∨
      Φ (boundaryTwist g 1 0 0) = (boundaryTwist g 1 0 0)⁻¹ := by
    have hker := ker_cappingOrientedHom g hg
    have hmem_fwd : Φ (boundaryTwist g 1 0 0) ∈ Subgroup.zpowers (boundaryTwist g 1 0 0) := by
      rw [← hker, MonoidHom.mem_ker, hΦ, ← MonoidHom.mem_ker, hker]; exact Subgroup.mem_zpowers _
    have hmem_inv : Φ.symm (boundaryTwist g 1 0 0) ∈ Subgroup.zpowers (boundaryTwist g 1 0 0) := by
      rw [← hker, MonoidHom.mem_ker, ← hΦ, MulEquiv.apply_symm_apply, ← MonoidHom.mem_ker, hker]
      exact Subgroup.mem_zpowers _
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem_fwd
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem_inv
    have hmn : (boundaryTwist g 1 0 0) ^ (m * n) = (boundaryTwist g 1 0 0) ^ (1 : ℤ) := by
      rw [zpow_mul, hm, ← map_zpow, hn, MulEquiv.apply_symm_apply, zpow_one]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (zpow_boundaryTwist_injective g hg hmn) with
      rfl | rfl <;> [left; right] <;> simpa using hm.symm
  have hη_a0 : η (a ⟨0, by omega⟩) = 1 := by
    have hcase : Multiplicative.toAdd (η (boundaryTwist g 1 0 0)) = 0 ∨
        Multiplicative.toAdd (η (boundaryTwist g 1 0 0)) = -2 := by
      have hspec := hη_spec (boundaryTwist g 1 0 0)
      rcases hΦ_td_inv with h1 | hneg
      · left; rw [h1, mul_inv_cancel] at hspec
        exact zpow_boundaryTwist_injective g hg (hspec.trans (zpow_zero _).symm)
      · right; rw [hneg] at hspec
        have h2 : (boundaryTwist g 1 0 0)⁻¹ * (boundaryTwist g 1 0 0)⁻¹ =
            (boundaryTwist g 1 0 0) ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by decide, zpow_add, zpow_neg_one]
        exact zpow_boundaryTwist_injective g hg (hspec.trans h2)
    have hge12 : (12 : ℤ) ≤ (4 * g + 2 : ℤ) * (2 * g : ℤ) := by nlinarith
    have hzero : Multiplicative.toAdd (η (a ⟨0, by omega⟩)) = 0 := by
      set k := Multiplicative.toAdd (η (a ⟨0, by omega⟩))
      rcases hcase with h0 | hm2
      · rw [hη_td] at h0; rcases mul_eq_zero.mp h0 with hbad | hok <;> [omega; exact hok]
      · rw [hη_td] at hm2
        have : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k := by omega
        rcases this with hk | hk | hk <;> [nlinarith; (rw [hk, mul_zero] at hm2; omega); nlinarith]
    exact Multiplicative.toAdd.injective (hzero.trans toAdd_one.symm)
  have hη_all : ∀ x, η x = 1 := by
    have hle : (⊤ : Subgroup (BorderedMappingClassGroup g 1 0)) ≤ η.ker := by
      rw [← hcl, Subgroup.closure_le]
      rintro _ ⟨h, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_inv, hη_a0, mul_one,
        mul_inv_cancel]
    exact fun x ↦ hle trivial
  ext x
  have h1 := hη_spec x
  rw [hη_all x, toAdd_one, zpow_zero] at h1
  exact mul_inv_eq_one.mp h1.symm

end TopologicalSpace
