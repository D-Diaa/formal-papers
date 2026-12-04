module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Subgroup.NormalGeneration

import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.GroupTheory.Perm.Recognition
import TauCeti.GroupTheory.Solvable
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.Subgroup.NormalClosure

/-!
# Normal Closures in Subgroups, Finite Normal Generation, and Perfect Groups

For `R ⊆ G` and a subgroup `H ≤ G`, normal generation interacts with `H` in four regimes:

1. **Transversal normal generation (`normalClosure R ≤ H`)**: extending right-coset factorizations
   `G = H T`, left factorizations `G = T H` identify `(normalClosure R).subgroupOf H` via inverse
   conjugates `t⁻¹ * r * t`, specializing to sections `σ : G ⧸ H → G` and `Quotient.out`.
2. **Finite normal generation and relator bounds**: for `N ◁ G` with `N ≤ H`, finite normal
   generation transfers unconditionally from `H` to `G` and, under `[H.FiniteIndex]`, from `G` to
   `H` with `S.ncard ≤ H.index * R.ncard`.
3. **Two-stage normal closures (`S ⊆ H`)**: `(normalClosure S).map H.subtype` equals
   `normalClosure (H.subtype '' S)` iff normal in `G`, which holds under `G = H · C_G(H)`, central
   retractions, and direct factors, but fails strictly on the Klein four-subgroup of `D₄`.
4. **Perfect groups (`[Group.IsPerfect G]`)**: solvable supplements force `normalClosure S = ⊤`,
   yielding twisted-generator normal generation (`m : S → ℤ` and `m : G → ℤ`), rank reduction
   `r + 1 → ≤ r`, and commutator normal generation, witnessed on `A₅` versus `S₃`.

## Main declarations

- `Subgroup.map_subtype_normalClosure_conjugates`,
  `Subgroup.normalClosure_invConjugates_eq_subgroupOf`,
  `Subgroup.map_subtype_normalClosure_invConjugates`,
  `Subgroup.normalClosure_section_invConjugates_eq_subgroupOf`,
  `Subgroup.normalClosure_out_invConjugates_eq_subgroupOf`: transversal normal generation.
- `Subgroup.IsFinitelyNormallyGenerated.normal`,
  `Subgroup.isFinitelyNormallyGenerated_of_subgroupOf`,
  `Subgroup.exists_finite_normalClosure_eq_subgroupOf_ncard_le`,
  `Subgroup.IsFinitelyNormallyGenerated.subgroupOf`,
  `Subgroup.isFinitelyNormallyGenerated_subgroupOf_iff`: two-way finite normal generation and bound.
- `Subgroup.map_subtype_normalClosure_le`, `Subgroup.map_subtype_normalClosure_eq_iff_normal`,
  `Subgroup.normalClosure_map_subtype_normalClosure`,
  `Subgroup.sup_centralizer_eq_top_iff_forall_mul`,
  `Subgroup.map_subtype_normalClosure_eq_of_sup_centralizer_eq_top`,
  `Subgroup.map_subtype_normalClosure_eq_of_forall_mul_centralizer`,
  `Subgroup.map_subtype_normalClosure_eq_of_retract_ker_le_centralizer`,
  `Subgroup.map_inl_normalClosure`, `Subgroup.map_inr_normalClosure`,
  `Subgroup.mem_closure_r_two_sr_zero_dihedralFour_iff`,
  `Subgroup.normal_closure_r_two_sr_zero_dihedralFour`,
  `Subgroup.dihedralFour_twoStage_normalClosure_strict_witness`: two-stage normal closure theory.
- `Subgroup.normalClosure_eq_top_of_closure_union_solvable`,
  `Subgroup.normalClosure_zpow_mul_range_eq_top`, `Subgroup.normalClosure_mul_zpow_range_eq_top`,
  `Subgroup.normalClosure_zpow_mul_image_eq_top`, `Subgroup.normalClosure_mul_zpow_image_eq_top`,
  `Subgroup.normalClosure_zpow_mul_singleton_eq_top`,
  `Subgroup.normalClosure_mul_zpow_singleton_eq_top`,
  `Subgroup.normalClosure_left_of_closure_pair_eq_top`,
  `Subgroup.normalClosure_right_of_closure_pair_eq_top`,
  `Subgroup.exists_finite_normalClosure_eq_top_ncard_le`,
  `Subgroup.exists_normalClosure_eq_top_ncard_le_pred`,
  `Subgroup.normalClosure_image2_commutator_eq_top`,
  `Subgroup.normalClosure_singleton_commutator_eq_top`: normal generation in perfect groups.
- `Subgroup.alternatingFinFive_perfect_commutator_normalClosure_witness`,
  `Subgroup.permFinThree_commutator_normalClosure_ne_top_witness`: witnesses in `A₅` and `S₃`.
-/

@[expose] public section

open scoped commutatorElement

namespace Subgroup

/-! ### 1. Left- and Right-Transversal Normal Generation in Subgroups -/

section TransversalNormalGeneration

variable {G : Type*} [Group G]

/-- If `normalClosure R = N` with `N ≤ H` and every `g : G` factors as `(h : G) * t` with `h : H`
and `t ∈ T`, then the conjugates `t * r * t⁻¹` (`t ∈ T`, `r ∈ R`) normally generate
`N.subgroupOf H` inside `H`. -/
theorem normalClosure_conjugates_eq_subgroupOf_of_normalClosure_eq {N H : Subgroup G}
    {R T : Set G} (hNH : N ≤ H) (hRN : normalClosure R = N)
    (hT : ∀ g : G, ∃ h : H, ∃ t ∈ T, (h : G) * t = g) :
    normalClosure {x : H | ∃ t ∈ T, ∃ r ∈ R, t * r * t⁻¹ = (x : G)} = N.subgroupOf H := by
  rw [normalClosure_conjugates_eq_subgroupOf H R T (hRN.trans_le hNH) hT, hRN]

/-- Ambient subgroup form of right-transversal normal generation: if `normalClosure R ≤ H` and
every `g : G` factors as `(h : G) * t` with `h : H` and `t ∈ T`, then pushing the relative normal
closure of `{t * r * t⁻¹ | t ∈ T, r ∈ R}` in `H` forward into `G` recovers `normalClosure R`. -/
theorem map_subtype_normalClosure_conjugates (H : Subgroup G) (R T : Set G)
    (hR : normalClosure R ≤ H) (hT : ∀ g : G, ∃ h : H, ∃ t ∈ T, (h : G) * t = g) :
    (normalClosure {x : H | ∃ t ∈ T, ∃ r ∈ R, t * r * t⁻¹ = (x : G)}).map H.subtype =
      normalClosure R := by
  rw [normalClosure_conjugates_eq_subgroupOf H R T hR hT, map_subgroupOf_eq_of_le hR]

/-- Dual to `Subgroup.normalClosure_conjugates_eq_subgroupOf`: if `normalClosure R ≤ H` and every
element `g : G` factors as `t * (h : G)` with `t ∈ T` and `h : H` (i.e., `G = T H`), then the
inverse conjugates `t⁻¹ * r * t` (`t ∈ T`, `r ∈ R`) normally generate
`(normalClosure R).subgroupOf H` inside `H`. Neither coset uniqueness nor normality of `H` in `G`
is required. -/
theorem normalClosure_invConjugates_eq_subgroupOf (H : Subgroup G) (R T : Set G)
    (hR : normalClosure R ≤ H) (hT : ∀ g : G, ∃ t ∈ T, ∃ h : H, t * (h : G) = g) :
    normalClosure {x : H | ∃ t ∈ T, ∃ r ∈ R, t⁻¹ * r * t = (x : G)} =
      (normalClosure R).subgroupOf H := by
  let T' : Set G := {u : G | u⁻¹ ∈ T}
  have hT' : ∀ g : G, ∃ h : H, ∃ u ∈ T', (h : G) * u = g := fun g ↦ by
    obtain ⟨t, ht, h, hth⟩ := hT g⁻¹
    refine ⟨h⁻¹, t⁻¹, by change (t⁻¹)⁻¹ ∈ T; rwa [inv_inv], ?_⟩
    calc
      ((h⁻¹ : H) : G) * t⁻¹ = (t * (h : G))⁻¹ := by rw [mul_inv_rev, coe_inv]
      _ = (g⁻¹)⁻¹ := congrArg Inv.inv hth
      _ = g := inv_inv g
  have hset : {x : H | ∃ t ∈ T, ∃ r ∈ R, t⁻¹ * r * t = (x : G)} =
      {x : H | ∃ u ∈ T', ∃ r ∈ R, u * r * u⁻¹ = (x : G)} := by
    ext x; refine ⟨fun ⟨t, ht, r, hr, htr⟩ ↦
      ⟨t⁻¹, by change (t⁻¹)⁻¹ ∈ T; rwa [inv_inv], r, hr, by rwa [inv_inv]⟩,
      fun ⟨u, hu, r, hr, hur⟩ ↦ ⟨u⁻¹, hu, r, hr, by rwa [inv_inv]⟩⟩
  rw [hset]
  exact normalClosure_conjugates_eq_subgroupOf H R T' hR hT'

/-- If `normalClosure R = N` with `N ≤ H` and every `g : G` factors as `t * (h : G)` with `t ∈ T`
and `h : H`, then the inverse conjugates `t⁻¹ * r * t` (`t ∈ T`, `r ∈ R`) normally generate
`N.subgroupOf H` inside `H`. -/
theorem normalClosure_invConjugates_eq_subgroupOf_of_normalClosure_eq {N H : Subgroup G}
    {R T : Set G} (hNH : N ≤ H) (hRN : normalClosure R = N)
    (hT : ∀ g : G, ∃ t ∈ T, ∃ h : H, t * (h : G) = g) :
    normalClosure {x : H | ∃ t ∈ T, ∃ r ∈ R, t⁻¹ * r * t = (x : G)} = N.subgroupOf H := by
  rw [normalClosure_invConjugates_eq_subgroupOf H R T (hRN.trans_le hNH) hT, hRN]

/-- Ambient subgroup form of left-transversal normal generation: if `normalClosure R ≤ H` and
every `g : G` factors as `t * (h : G)` with `t ∈ T` and `h : H`, then pushing the relative normal
closure of `{t⁻¹ * r * t | t ∈ T, r ∈ R}` in `H` forward into `G` recovers `normalClosure R`. -/
theorem map_subtype_normalClosure_invConjugates (H : Subgroup G) (R T : Set G)
    (hR : normalClosure R ≤ H) (hT : ∀ g : G, ∃ t ∈ T, ∃ h : H, t * (h : G) = g) :
    (normalClosure {x : H | ∃ t ∈ T, ∃ r ∈ R, t⁻¹ * r * t = (x : G)}).map H.subtype =
      normalClosure R := by
  rw [normalClosure_invConjugates_eq_subgroupOf H R T hR hT, map_subgroupOf_eq_of_le hR]

/-- Left-coset section specialization of `Subgroup.normalClosure_invConjugates_eq_subgroupOf`: for
any section `σ : G ⧸ H → G` satisfying `∀ c : G ⧸ H, (σ c : G ⧸ H) = c` and any `R : Set G` with
`normalClosure R ≤ H`, the family `(σ c)⁻¹ * r * σ c` (`c : G ⧸ H`, `r ∈ R`) normally generates
`(normalClosure R).subgroupOf H` inside `H`. -/
theorem normalClosure_section_invConjugates_eq_subgroupOf (H : Subgroup G) (R : Set G)
    (σ : G ⧸ H → G) (hσ : ∀ c : G ⧸ H, (σ c : G ⧸ H) = c) (hR : normalClosure R ≤ H) :
    normalClosure {x : H | ∃ c : G ⧸ H, ∃ r ∈ R, (σ c)⁻¹ * r * σ c = (x : G)} =
      (normalClosure R).subgroupOf H := by
  have hT : ∀ g : G, ∃ t ∈ Set.range σ, ∃ h : H, t * (h : G) = g := fun g ↦
    ⟨σ (g : G ⧸ H), ⟨(g : G ⧸ H), rfl⟩, ⟨(σ (g : G ⧸ H))⁻¹ * g, QuotientGroup.eq.mp (hσ _)⟩,
      mul_inv_cancel_left (σ (g : G ⧸ H)) g⟩
  have hset : {x : H | ∃ c : G ⧸ H, ∃ r ∈ R, (σ c)⁻¹ * r * σ c = (x : G)} =
      {x : H | ∃ t ∈ Set.range σ, ∃ r ∈ R, t⁻¹ * r * t = (x : G)} :=
    Set.ext fun _ ↦ ⟨fun ⟨c, r, hr, hcr⟩ ↦ ⟨σ c, ⟨c, rfl⟩, r, hr, hcr⟩,
      fun ⟨_, ⟨c, rfl⟩, r, hr, hcr⟩ ↦ ⟨c, r, hr, hcr⟩⟩
  rw [hset]
  exact normalClosure_invConjugates_eq_subgroupOf H R (Set.range σ) hR hT

/-- Canonical `Quotient.out` left-transversal specialization: if `normalClosure R ≤ H`, then the
elements `(Quotient.out c)⁻¹ * r * Quotient.out c` (`c : G ⧸ H`, `r ∈ R`) normally generate
`(normalClosure R).subgroupOf H` inside `H`. -/
theorem normalClosure_out_invConjugates_eq_subgroupOf (H : Subgroup G) (R : Set G)
    (hR : normalClosure R ≤ H) :
    normalClosure
        {x : H | ∃ c : G ⧸ H, ∃ r ∈ R, (Quotient.out c)⁻¹ * r * Quotient.out c = (x : G)} =
      (normalClosure R).subgroupOf H :=
  normalClosure_section_invConjugates_eq_subgroupOf H R Quotient.out Quotient.out_eq hR

end TransversalNormalGeneration

/-! ### 2. Two-Way Finite Normal Generation and Quantitative Relator Bound -/

section FiniteNormalGeneration

variable {G : Type*} [Group G]

/-- Every finitely normally generated subgroup `N : Subgroup G` is automatically normal in `G`. -/
theorem IsFinitelyNormallyGenerated.normal {N : Subgroup G}
    (hN : N.IsFinitelyNormallyGenerated) : N.Normal := by
  obtain ⟨S, -, rfl⟩ := hN; exact normalClosure_normal

/-- If `N ◁ G` satisfies `N ≤ H` and `S : Set H` normally generates `N.subgroupOf H` inside `H`,
then the ambient image `H.subtype '' S` normally generates `N` in `G`. -/
theorem normalClosure_image_subtype_eq_of_normalClosure_eq_subgroupOf {N H : Subgroup G}
    [N.Normal] (hNH : N ≤ H) {S : Set H} (hS : normalClosure S = N.subgroupOf H) :
    normalClosure (H.subtype '' S) = N := by
  refine le_antisymm (normalClosure_le_normal ?_) fun g hg ↦ ?_
  · rintro g ⟨x, hxS, rfl⟩; exact mem_subgroupOf.mp (hS ▸ subset_normalClosure hxS)
  · exact map_normalClosure_le S H.subtype ⟨⟨g, hNH hg⟩, hS ▸ mem_subgroupOf.mpr hg, rfl⟩

/-- Unconditional upward transfer of finite normal generation: if `N ◁ G` lies in a subgroup
`H ≤ G` (without any finite-index assumption on `H`) and `N.subgroupOf H` is finitely normally
generated in `H`, then `N` is finitely normally generated in `G`. -/
theorem isFinitelyNormallyGenerated_of_subgroupOf {N H : Subgroup G} [N.Normal] (hNH : N ≤ H)
    (h : (N.subgroupOf H).IsFinitelyNormallyGenerated) : N.IsFinitelyNormallyGenerated := by
  obtain ⟨S, hSfin, hS⟩ := h
  exact ⟨H.subtype '' S, hSfin.image H.subtype,
    normalClosure_image_subtype_eq_of_normalClosure_eq_subgroupOf hNH hS⟩

/-- Quantitative downward relator bound in finite-index subgroups: if `N ≤ H` with
`[H.FiniteIndex]` and `R : Set G` is a finite subset satisfying `normalClosure R = N`, then there
exists a finite subset `S : Set H` normally generating `N.subgroupOf H` in `H` with
`S.ncard ≤ H.index * R.ncard`. Note that `N.Normal` holds automatically from `normalClosure R = N`.
-/
theorem exists_finite_normalClosure_eq_subgroupOf_ncard_le {N H : Subgroup G} (hNH : N ≤ H)
    [H.FiniteIndex] {R : Set G} (hR : R.Finite) (hRN : normalClosure R = N) :
    ∃ S : Set H, S.Finite ∧ normalClosure S = N.subgroupOf H ∧ S.ncard ≤ H.index * R.ncard := by
  have hRH : normalClosure R ≤ H := hRN.trans_le hNH
  let f : (G ⧸ H) × R → H := fun p ↦
    ⟨(Quotient.out p.1)⁻¹ * p.2.1 * Quotient.out p.1, hRH (by
      simpa only [inv_inv] using
        normalClosure_normal.conj_mem p.2.1 (subset_normalClosure p.2.2) (Quotient.out p.1)⁻¹)⟩
  have hq : Finite (G ⧸ H) := finite_quotient_of_finiteIndex
  have hRsub : Finite R := hR.to_subtype
  have hrange : Set.range f =
      {x : H | ∃ c : G ⧸ H, ∃ r ∈ R, (Quotient.out c)⁻¹ * r * Quotient.out c = (x : G)} :=
    Set.ext fun _ ↦ ⟨fun ⟨⟨c, ⟨r, hr⟩⟩, h⟩ ↦ ⟨c, r, hr, congrArg Subtype.val h⟩,
      fun ⟨c, r, hr, hcr⟩ ↦ ⟨(c, ⟨r, hr⟩), Subtype.ext hcr⟩⟩
  refine ⟨Set.range f, Set.finite_range f, ?_, ?_⟩
  · rw [hrange, normalClosure_out_invConjugates_eq_subgroupOf H R hRH, hRN]
  · calc
      (Set.range f).ncard = (f '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set ((G ⧸ H) × R)).ncard := Set.ncard_image_le Set.finite_univ
      _ = Nat.card ((G ⧸ H) × R) := Set.ncard_univ _
      _ = Nat.card (G ⧸ H) * Nat.card R := Nat.card_prod _ _
      _ = H.index * R.ncard := by rw [index, Nat.card_coe_set_eq]

/-- Downward transfer of finite normal generation to a finite-index overgroup `H` of `N`: if
`[H.FiniteIndex]`, `N ≤ H`, and `N.IsFinitelyNormallyGenerated`, then
`(N.subgroupOf H).IsFinitelyNormallyGenerated`. -/
theorem IsFinitelyNormallyGenerated.subgroupOf {N H : Subgroup G} [H.FiniteIndex] (hNH : N ≤ H)
    (hN : N.IsFinitelyNormallyGenerated) : (N.subgroupOf H).IsFinitelyNormallyGenerated := by
  obtain ⟨R, hR, hRN⟩ := hN
  obtain ⟨S, hSfin, hSeq, -⟩ := exists_finite_normalClosure_eq_subgroupOf_ncard_le hNH hR hRN
  exact ⟨S, hSfin, hSeq⟩

/-- Two-way finite normal generation equivalence for finite-index subgroups: for `N ◁ G` and
`H ≤ G` with `N ≤ H` and `[H.FiniteIndex]`, `N.subgroupOf H` is finitely normally generated in `H`
if and only if `N` is finitely normally generated in `G`. -/
theorem isFinitelyNormallyGenerated_subgroupOf_iff {N H : Subgroup G} [N.Normal] (hNH : N ≤ H)
    [H.FiniteIndex] :
    (N.subgroupOf H).IsFinitelyNormallyGenerated ↔ N.IsFinitelyNormallyGenerated :=
  ⟨isFinitelyNormallyGenerated_of_subgroupOf hNH, fun hN ↦ hN.subgroupOf hNH⟩

end FiniteNormalGeneration

/-! ### 3. Two-Stage Normal Closure Comparison, Centralizers, Retracts, and `DihedralGroup 4` -/

section TwoStageNormalClosure

variable {G : Type*} [Group G]

/-- For any subgroup `H ≤ G` and subset `S ⊆ H`, the image in `G` of the relative normal closure
`normalClosure S ≤ H` is contained in the ambient normal closure `normalClosure (H.subtype '' S)`.
-/
theorem map_subtype_normalClosure_le (H : Subgroup G) (S : Set H) :
    (normalClosure S).map H.subtype ≤ normalClosure (H.subtype '' S) :=
  map_normalClosure_le S H.subtype

/-- For `H ≤ G` and `S ⊆ H`, the relative normal closure `(normalClosure S).map H.subtype` equals
the ambient normal closure `normalClosure (H.subtype '' S)` if and only if
`(normalClosure S).map H.subtype` is normal in `G`. -/
theorem map_subtype_normalClosure_eq_iff_normal (H : Subgroup G) (S : Set H) :
    (normalClosure S).map H.subtype = normalClosure (H.subtype '' S) ↔
      ((normalClosure S).map H.subtype).Normal :=
  ⟨fun h ↦ h ▸ normalClosure_normal, fun _ ↦ le_antisymm (map_subtype_normalClosure_le H S)
    (normalClosure_le_normal (Set.image_mono subset_normalClosure))⟩

/-- Taking the ambient normal closure in `G` of the subgroup `(normalClosure S).map H.subtype`
recovers the single-stage ambient normal closure `normalClosure (H.subtype '' S)`. -/
theorem normalClosure_map_subtype_normalClosure (H : Subgroup G) (S : Set H) :
    normalClosure (((normalClosure S).map H.subtype : Subgroup G) : Set G) =
      normalClosure (H.subtype '' S) :=
  le_antisymm (normalClosure_le_normal (map_subtype_normalClosure_le H S))
    (normalClosure_mono (by rw [coe_map]; exact Set.image_mono subset_normalClosure))

/-- `H` and its centralizer `centralizer (H : Set G)` join to `⊤` if and only if every element
`g : G` factors as `h * z` with `h ∈ H` and `z ∈ centralizer (H : Set G)` (i.e., `G = H · C_G(H)`).
-/
theorem sup_centralizer_eq_top_iff_forall_mul (H : Subgroup G) :
    H ⊔ centralizer (H : Set G) = ⊤ ↔
      ∀ g : G, ∃ h ∈ H, ∃ z ∈ centralizer (H : Set G), h * z = g := by
  refine ⟨fun htop g ↦ ?_, fun hmul ↦ (eq_top_iff' _).mpr fun g ↦ ?_⟩
  · let P : Subgroup G :=
      { carrier := {x : G | ∃ h ∈ H, ∃ z ∈ centralizer (H : Set G), h * z = x}
        one_mem' := ⟨1, one_mem H, 1, one_mem _, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, z₁, hz₁, rfl⟩ ⟨h₂, hh₂, z₂, hz₂, rfl⟩
          refine ⟨h₁ * h₂, mul_mem hh₁ hh₂, z₁ * z₂, mul_mem hz₁ hz₂, ?_⟩
          calc
            h₁ * h₂ * (z₁ * z₂) = h₁ * (h₂ * z₁) * z₂ := by simp only [mul_assoc]
            _ = h₁ * (z₁ * h₂) * z₂ := by rw [mem_centralizer_iff.mp hz₁ h₂ hh₂]
            _ = h₁ * z₁ * (h₂ * z₂) := by simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨h, hh, z, hz, rfl⟩
          have hz' : z⁻¹ ∈ centralizer (H : Set G) := inv_mem hz
          exact ⟨h⁻¹, inv_mem hh, z⁻¹, hz', by
            rw [mul_inv_rev, ← mem_centralizer_iff.mp hz' h⁻¹ (inv_mem hh)]⟩ }
    have hHP : H ⊔ centralizer (H : Set G) ≤ P :=
      sup_le (fun h hh ↦ ⟨h, hh, 1, one_mem _, mul_one h⟩)
        (fun z hz ↦ ⟨1, one_mem H, z, hz, one_mul z⟩)
    exact hHP (htop ▸ mem_top g)
  · obtain ⟨h, hh, z, hz, rfl⟩ := hmul g; exact mul_mem (mem_sup_left hh) (mem_sup_right hz)

/-- If `G` is generated by `H` and its centralizer `centralizer (H : Set G)`, then every normal
subgroup `N ◁ H` pushes forward to a normal subgroup `N.map H.subtype ◁ G`. -/
theorem normal_map_subtype_of_sup_centralizer_eq_top {H : Subgroup G}
    (hH : H ⊔ centralizer (H : Set G) = ⊤) (N : Subgroup H) [N.Normal] :
    (N.map H.subtype).Normal := by
  rw [← normalizer_eq_top_iff, eq_top_iff, ← hH]
  refine sup_le ?_ ((centralizer_le (map_subtype_le N)).trans
    (centralizer_le_normalizer (N.map H.subtype : Set G)))
  have htop : (normalizer (N : Set H)).map H.subtype ≤ normalizer (N.map H.subtype : Set G) :=
    le_normalizer_map H.subtype
  rwa [normalizer_eq_top_iff.mpr inferInstance, Subgroup.map_top, range_subtype] at htop

/-- When `H ⊔ centralizer (H : Set G) = ⊤`, the relative normal closure in `H` and the ambient
normal closure in `G` coincide for every subset `S ⊆ H`. -/
theorem map_subtype_normalClosure_eq_of_sup_centralizer_eq_top {H : Subgroup G}
    (hH : H ⊔ centralizer (H : Set G) = ⊤) (S : Set H) :
    (normalClosure S).map H.subtype = normalClosure (H.subtype '' S) :=
  (map_subtype_normalClosure_eq_iff_normal H S).mpr
    (normal_map_subtype_of_sup_centralizer_eq_top hH (normalClosure S))

/-- When every `g : G` factors as `h * z` with `h ∈ H` and `z ∈ centralizer (H : Set G)` (i.e.,
`G = H · C_G(H)`), the relative normal closure in `H` and the ambient normal closure in `G`
coincide for every subset `S ⊆ H`. -/
theorem map_subtype_normalClosure_eq_of_forall_mul_centralizer {H : Subgroup G}
    (hH : ∀ g : G, ∃ h ∈ H, ∃ z ∈ centralizer (H : Set G), h * z = g) (S : Set H) :
    (normalClosure S).map H.subtype = normalClosure (H.subtype '' S) :=
  map_subtype_normalClosure_eq_of_sup_centralizer_eq_top
    ((sup_centralizer_eq_top_iff_forall_mul H).mpr hH) S

/-- If `ρ : G →* H` is a retraction onto `H` (`∀ x : H, ρ x = x`) whose kernel centralizes `H`
(`ρ.ker ≤ centralizer (H : Set G)`), then `H ⊔ centralizer (H : Set G) = ⊤`. -/
theorem sup_centralizer_eq_top_of_retract_ker_le_centralizer {H : Subgroup G} (ρ : G →* H)
    (hρ : ∀ x : H, ρ x = x) (hker : ρ.ker ≤ centralizer (H : Set G)) :
    H ⊔ centralizer (H : Set G) = ⊤ := by
  refine (eq_top_iff' _).mpr fun g ↦ ?_
  have hmem_ker : ((ρ g : H) : G)⁻¹ * g ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hρ (ρ g), inv_mul_cancel]
  have hmul : ((ρ g : H) : G) * (((ρ g : H) : G)⁻¹ * g) ∈ H ⊔ centralizer (H : Set G) :=
    mul_mem (mem_sup_left (ρ g).2) (mem_sup_right (hker hmem_ker))
  rwa [mul_inv_cancel_left] at hmul

/-- Retract equality criterion for two-stage normal closure: if `ρ : G →* H` satisfies
`∀ x : H, ρ x = x` and `ρ.ker ≤ centralizer (H : Set G)`, then
`(normalClosure S).map H.subtype = normalClosure (H.subtype '' S)` for every `S : Set H`. -/
theorem map_subtype_normalClosure_eq_of_retract_ker_le_centralizer {H : Subgroup G} (ρ : G →* H)
    (hρ : ∀ x : H, ρ x = x) (hker : ρ.ker ≤ centralizer (H : Set G)) (S : Set H) :
    (normalClosure S).map H.subtype = normalClosure (H.subtype '' S) :=
  map_subtype_normalClosure_eq_of_sup_centralizer_eq_top
    (sup_centralizer_eq_top_of_retract_ker_le_centralizer ρ hρ hker) S

end TwoStageNormalClosure

section DirectProductFactors

variable {G K : Type*} [Group G] [Group K]

/-- In a direct product `G × K`, the left factor `(MonoidHom.inl G K).range` and its centralizer
join to `⊤`. -/
theorem sup_centralizer_inl_range_eq_top :
    (MonoidHom.inl G K).range ⊔ centralizer ((MonoidHom.inl G K).range : Set (G × K)) = ⊤ := by
  let ρ : G × K →* (MonoidHom.inl G K).range :=
    (MonoidHom.inl G K).rangeRestrict.comp (MonoidHom.fst G K)
  refine sup_centralizer_eq_top_of_retract_ker_le_centralizer ρ (fun x ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨g, hg⟩ := x.2; exact Subtype.ext (by simp [ρ, ← hg])
  · have hp1 : p.1 = 1 := by
      simpa [ρ] using congrArg (fun y : (MonoidHom.inl G K).range ↦ (y : G × K).1)
        (MonoidHom.mem_ker.mp hp)
    refine mem_centralizer_iff.mpr fun q hq ↦ ?_
    obtain ⟨g, rfl⟩ := hq; ext <;> simp [hp1]

/-- In a direct product `G × K`, the right factor `(MonoidHom.inr G K).range` and its centralizer
join to `⊤`. -/
theorem sup_centralizer_inr_range_eq_top :
    (MonoidHom.inr G K).range ⊔ centralizer ((MonoidHom.inr G K).range : Set (G × K)) = ⊤ := by
  let ρ : G × K →* (MonoidHom.inr G K).range :=
    (MonoidHom.inr G K).rangeRestrict.comp (MonoidHom.snd G K)
  refine sup_centralizer_eq_top_of_retract_ker_le_centralizer ρ (fun x ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨k, hk⟩ := x.2; exact Subtype.ext (by simp [ρ, ← hk])
  · have hp2 : p.2 = 1 := by
      simpa [ρ] using congrArg (fun y : (MonoidHom.inr G K).range ↦ (y : G × K).2)
        (MonoidHom.mem_ker.mp hp)
    refine mem_centralizer_iff.mpr fun q hq ↦ ?_
    obtain ⟨k, rfl⟩ := hq; ext <;> simp [hp2]

/-- Direct-product left-factor specialization of two-stage normal closure equality: for every
subset `S` of `(MonoidHom.inl G K).range ≤ G × K`, relative and ambient normal closures agree. -/
theorem map_subtype_normalClosure_inl_range (S : Set (MonoidHom.inl G K).range) :
    (normalClosure S).map (MonoidHom.inl G K).range.subtype =
      normalClosure ((MonoidHom.inl G K).range.subtype '' S) :=
  map_subtype_normalClosure_eq_of_sup_centralizer_eq_top sup_centralizer_inl_range_eq_top S

/-- Direct-product right-factor specialization of two-stage normal closure equality: for every
subset `S` of `(MonoidHom.inr G K).range ≤ G × K`, relative and ambient normal closures agree. -/
theorem map_subtype_normalClosure_inr_range (S : Set (MonoidHom.inr G K).range) :
    (normalClosure S).map (MonoidHom.inr G K).range.subtype =
      normalClosure ((MonoidHom.inr G K).range.subtype '' S) :=
  map_subtype_normalClosure_eq_of_sup_centralizer_eq_top sup_centralizer_inr_range_eq_top S

/-- Pushing the normal closure of `S ⊆ G` into `G × K` along `MonoidHom.inl G K` equals the ambient
normal closure of `MonoidHom.inl G K '' S` in `G × K`. -/
theorem map_inl_normalClosure (S : Set G) :
    (normalClosure S).map (MonoidHom.inl G K) = normalClosure (MonoidHom.inl G K '' S) := by
  have hcomp : MonoidHom.inl G K =
      (MonoidHom.inl G K).range.subtype.comp (MonoidHom.inl G K).rangeRestrict := rfl
  rw [hcomp, ← map_map, map_normalClosure S _ (MonoidHom.inl G K).rangeRestrict_surjective,
    map_subtype_normalClosure_inl_range]
  congr 1; ext p; simp

/-- Pushing the normal closure of `S ⊆ K` into `G × K` along `MonoidHom.inr G K` equals the ambient
normal closure of `MonoidHom.inr G K '' S` in `G × K`. -/
theorem map_inr_normalClosure (S : Set K) :
    (normalClosure S).map (MonoidHom.inr G K) = normalClosure (MonoidHom.inr G K '' S) := by
  have hcomp : MonoidHom.inr G K =
      (MonoidHom.inr G K).range.subtype.comp (MonoidHom.inr G K).rangeRestrict := rfl
  rw [hcomp, ← map_map, map_normalClosure S _ (MonoidHom.inr G K).rangeRestrict_surjective,
    map_subtype_normalClosure_inr_range]
  congr 1; ext p; simp

end DirectProductFactors

section DihedralFourNonTransitivity

/-- Membership characterization of the Klein four-subgroup `closure {r 2, sr 0}` in
`DihedralGroup 4`. -/
theorem mem_closure_r_two_sr_zero_dihedralFour_iff (g : DihedralGroup 4) :
    g ∈ closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)) ↔
      g = 1 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 2 := by
  let S : Set (DihedralGroup 4) := {DihedralGroup.r 2, DihedralGroup.sr 0}
  constructor
  · intro hg; refine closure_induction ?_ (Or.inl rfl) ?_ ?_ hg
    · rintro x (rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
    · rintro x y - - (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
    · rintro x - (rfl | rfl | rfl | rfl) <;> decide
  · have hr2 : DihedralGroup.r 2 ∈ closure S := subset_closure (by simp [S])
    have hsr0 : DihedralGroup.sr 0 ∈ closure S := subset_closure (by simp [S])
    rintro (rfl | rfl | rfl | rfl)
    exacts [one_mem _, hr2, hsr0, (show DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r 2 =
      DihedralGroup.sr 2 by decide) ▸ mul_mem hsr0 hr2]

/-- In `DihedralGroup 4`, the Klein four-subgroup generated by `r 2` and `sr 0` is normal. -/
theorem normal_closure_r_two_sr_zero_dihedralFour :
    (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))).Normal where
  conj_mem n hn g := by
    rw [mem_closure_r_two_sr_zero_dihedralFour_iff] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl <;> revert g <;> decide

/-- Inside the commutative normal Klein four-subgroup `H = closure {r 2, sr 0}` of
`DihedralGroup 4`, the relative normal closure of `{sr 0}` pushes forward in `DihedralGroup 4` to
the order-2 reflection subgroup `zpowers (sr 0)`. -/
theorem map_subtype_normalClosure_sr_zero_kleinFour_dihedralFour :
    (normalClosure
        ({⟨DihedralGroup.sr 0, subset_closure (Set.mem_insert_of_mem _ rfl)⟩} :
          Set (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))))).map
      (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))).subtype =
      zpowers (DihedralGroup.sr (0 : ZMod 4)) := by
  let H : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
  let sH : H := ⟨DihedralGroup.sr 0, subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have hHcomm : ∀ x y : H, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩; apply Subtype.ext; simp only [coe_mul]
    rw [mem_closure_r_two_sr_zero_dihedralFour_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hN : (zpowers sH).Normal := ⟨fun n hn g ↦ by rw [hHcomm g n, mul_inv_cancel_right]; exact hn⟩
  have hnc : normalClosure ({sH} : Set H) = zpowers sH :=
    le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr (mem_zpowers sH)))
      (zpowers_le.mpr (subset_normalClosure rfl))
  change (normalClosure ({sH} : Set H)).map H.subtype = zpowers (DihedralGroup.sr 0)
  rw [hnc]; exact MonoidHom.map_zpowers H.subtype sH

/-- In `DihedralGroup 4`, the ambient normal closure of `{sr 0}` (viewed as the image of `{sr 0}`
from `H = closure {r 2, sr 0}`) equals the entire Klein four-subgroup `H`. -/
theorem normalClosure_image_subtype_sr_zero_kleinFour_dihedralFour :
    normalClosure
      ((closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))).subtype ''
        ({⟨DihedralGroup.sr 0, subset_closure (Set.mem_insert_of_mem _ rfl)⟩} :
          Set (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))))) =
      closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)) := by
  let H : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
  let sH : H := ⟨DihedralGroup.sr 0, subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  change normalClosure (H.subtype '' ({sH} : Set H)) = H
  rw [Set.image_singleton]
  have hHnorm : H.Normal := normal_closure_r_two_sr_zero_dihedralFour
  refine le_antisymm (normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (subset_closure (Set.mem_insert_of_mem _ rfl)))) ?_
  rw [closure_le]; rintro g (rfl | rfl)
  · have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈
        normalClosure ({DihedralGroup.sr 0} : Set (DihedralGroup 4)) := subset_normalClosure rfl
    have hconj : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ =
        DihedralGroup.sr 2 := by decide
    have hsr2 : DihedralGroup.sr (2 : ZMod 4) ∈
        normalClosure ({DihedralGroup.sr 0} : Set (DihedralGroup 4)) :=
      hconj ▸ normalClosure_normal.conj_mem _ hsr0 (DihedralGroup.r 1)
    exact (show DihedralGroup.sr (2 : ZMod 4) * DihedralGroup.sr 0 = DihedralGroup.r 2 by
      decide) ▸ mul_mem hsr2 hsr0
  · exact subset_normalClosure rfl

/-- Concrete nontrivial non-transitivity witness in `DihedralGroup 4`: the Klein four-subgroup
`H = closure {r 2, sr 0}` is normal in the nontrivial group `DihedralGroup 4`, and for
`S = {⟨sr 0, ...⟩} ⊆ H` one has `(normalClosure S).map H.subtype = zpowers (sr 0)`,
`normalClosure (H.subtype '' S) = H`, and strict containment
`(normalClosure S).map H.subtype < normalClosure (H.subtype '' S)`. -/
theorem dihedralFour_twoStage_normalClosure_strict_witness :
    let H : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
    let S : Set H := {⟨DihedralGroup.sr 0, subset_closure (Set.mem_insert_of_mem _ rfl)⟩}
    Nontrivial (DihedralGroup 4) ∧ H.Normal ∧
      (normalClosure S).map H.subtype = zpowers (DihedralGroup.sr 0) ∧
      normalClosure (H.subtype '' S) = H ∧
      (normalClosure S).map H.subtype < normalClosure (H.subtype '' S) := by
  intro H S
  have hnt : Nontrivial (DihedralGroup 4) := ⟨⟨DihedralGroup.sr 0, 1, TauCeti.dihedralSr_ne_one 0⟩⟩
  have hstage1 : (normalClosure S).map H.subtype = zpowers (DihedralGroup.sr 0) :=
    map_subtype_normalClosure_sr_zero_kleinFour_dihedralFour
  have hstage2 : normalClosure (H.subtype '' S) = H :=
    normalClosure_image_subtype_sr_zero_kleinFour_dihedralFour
  refine ⟨hnt, normal_closure_r_two_sr_zero_dihedralFour, hstage1, hstage2, ?_⟩
  refine lt_of_le_of_ne (map_subtype_normalClosure_le H S) fun heq ↦ ?_
  rw [hstage1, hstage2] at heq
  have hr2_mem : DihedralGroup.r (2 : ZMod 4) ∈ zpowers (DihedralGroup.sr (0 : ZMod 4)) :=
    heq ▸ subset_closure (Set.mem_insert _ _)
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hr2_mem with h | h <;> exact absurd h (by decide)

/-- Existential non-transitivity witness in `DihedralGroup 4`: there exist a normal subgroup
`H ◁ DihedralGroup 4` and a singleton `S ⊆ H` with
`(normalClosure S).map H.subtype < normalClosure (H.subtype '' S)`. -/
theorem exists_normal_map_subtype_normalClosure_lt_dihedralFour :
    ∃ (H : Subgroup (DihedralGroup 4)) (S : Set H),
      H.Normal ∧ (normalClosure S).map H.subtype < normalClosure (H.subtype '' S) := by
  have hw := dihedralFour_twoStage_normalClosure_strict_witness
  exact ⟨_, _, hw.2.1, hw.2.2.2.2⟩

end DihedralFourNonTransitivity

/-! ### 4. Solvable Supplements, Twisted Products, and Commutators in Perfect Groups -/

section PerfectNormalGeneration

variable {G : Type*} [Group G] [Group.IsPerfect G]

/-- In a perfect group `G`, if a subset `S ⊆ G` together with a solvable subgroup `K ≤ G`
generates `G` (`closure (S ∪ K) = ⊤`), then `S` alone normally generates `G`. -/
theorem normalClosure_eq_top_of_closure_union_solvable {S : Set G} {K : Subgroup G}
    [Group.IsSolvable K] (hgen : closure (S ∪ (K : Set G)) = ⊤) :
    normalClosure S = ⊤ := by
  have hsup : normalClosure S ⊔ K = ⊤ := by
    rw [eq_top_iff, ← hgen, closure_le]
    exact Set.union_subset (subset_normalClosure.trans (SetLike.coe_subset_coe.mpr le_sup_left))
      (SetLike.coe_subset_coe.mpr le_sup_right)
  exact Normal.eq_top_of_self_sup_eq_top_of_isSolvable hsup

/-- Subtype-domain left-twisted normal generation in a perfect group: if
`closure (insert x₀ S) = ⊤`, then for every integer exponent assignment `m : S → ℤ` defined on `S`,
the family `Set.range (fun s : S ↦ x₀ ^ m s * (s : G))` normally generates `G`. -/
theorem normalClosure_zpow_mul_range_eq_top {x₀ : G} {S : Set G} (m : S → ℤ)
    (hgen : closure (insert x₀ S) = ⊤) :
    normalClosure (Set.range fun s : S ↦ x₀ ^ m s * (s : G)) = ⊤ := by
  let R : Set G := Set.range fun s : S ↦ x₀ ^ m s * (s : G)
  refine normalClosure_eq_top_of_closure_union_solvable (K := zpowers x₀) ?_
  rw [eq_top_iff, ← hgen, closure_le, Set.insert_subset_iff]
  refine ⟨subset_closure (Or.inr (mem_zpowers x₀)), fun s hs ↦ ?_⟩
  have hpow : x₀ ^ (-m ⟨s, hs⟩) ∈ closure (R ∪ (zpowers x₀ : Set G)) :=
    subset_closure (Or.inr (zpow_mem_zpowers x₀ (-m ⟨s, hs⟩)))
  have htw : x₀ ^ m ⟨s, hs⟩ * s ∈ closure (R ∪ (zpowers x₀ : Set G)) :=
    subset_closure (Or.inl ⟨⟨s, hs⟩, rfl⟩)
  have hmul : x₀ ^ (-m ⟨s, hs⟩) * (x₀ ^ m ⟨s, hs⟩ * s) = s := by
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  exact hmul ▸ mul_mem hpow htw

/-- Subtype-domain right-twisted normal generation in a perfect group: if
`closure (insert x₀ S) = ⊤`, then for every integer exponent assignment `m : S → ℤ` defined on `S`,
the family `Set.range (fun s : S ↦ (s : G) * x₀ ^ m s)` normally generates `G`. -/
theorem normalClosure_mul_zpow_range_eq_top {x₀ : G} {S : Set G} (m : S → ℤ)
    (hgen : closure (insert x₀ S) = ⊤) :
    normalClosure (Set.range fun s : S ↦ (s : G) * x₀ ^ m s) = ⊤ := by
  let R : Set G := Set.range fun s : S ↦ (s : G) * x₀ ^ m s
  refine normalClosure_eq_top_of_closure_union_solvable (K := zpowers x₀) ?_
  rw [eq_top_iff, ← hgen, closure_le, Set.insert_subset_iff]
  refine ⟨subset_closure (Or.inr (mem_zpowers x₀)), fun s hs ↦ ?_⟩
  have htw : s * x₀ ^ m ⟨s, hs⟩ ∈ closure (R ∪ (zpowers x₀ : Set G)) :=
    subset_closure (Or.inl ⟨⟨s, hs⟩, rfl⟩)
  have hpow : x₀ ^ (-m ⟨s, hs⟩) ∈ closure (R ∪ (zpowers x₀ : Set G)) :=
    subset_closure (Or.inr (zpow_mem_zpowers x₀ (-m ⟨s, hs⟩)))
  have hmul : s * x₀ ^ m ⟨s, hs⟩ * x₀ ^ (-m ⟨s, hs⟩) = s := by
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  exact hmul ▸ mul_mem htw hpow

/-- Multi-generator left-twisted normal generation in a perfect group: if
`closure (insert x₀ S) = ⊤`, then for every integer exponent assignment `m : G → ℤ`, the family
`(fun s ↦ x₀ ^ m s * s) '' S` normally generates `G`. -/
theorem normalClosure_zpow_mul_image_eq_top {x₀ : G} {S : Set G} (m : G → ℤ)
    (hgen : closure (insert x₀ S) = ⊤) :
    normalClosure ((fun s ↦ x₀ ^ m s * s) '' S) = ⊤ := by
  rw [Set.image_eq_range]; exact normalClosure_zpow_mul_range_eq_top (fun s : S ↦ m s) hgen

/-- Multi-generator right-twisted normal generation in a perfect group: if
`closure (insert x₀ S) = ⊤`, then for every integer exponent assignment `m : G → ℤ`, the family
`(fun s ↦ s * x₀ ^ m s) '' S` normally generates `G`. -/
theorem normalClosure_mul_zpow_image_eq_top {x₀ : G} {S : Set G} (m : G → ℤ)
    (hgen : closure (insert x₀ S) = ⊤) :
    normalClosure ((fun s ↦ s * x₀ ^ m s) '' S) = ⊤ := by
  rw [Set.image_eq_range]; exact normalClosure_mul_zpow_range_eq_top (fun s : S ↦ m s) hgen

/-- In a 2-generated perfect group `G = closure {a, b}`, the twisted product `a ^ m * b` normally
generates `G` for every integer `m : ℤ`. -/
theorem normalClosure_zpow_mul_singleton_eq_top {a b : G} (m : ℤ)
    (hgen : closure ({a, b} : Set G) = ⊤) :
    normalClosure ({a ^ m * b} : Set G) = ⊤ := by
  simpa only [Set.image_singleton] using
    normalClosure_zpow_mul_image_eq_top (x₀ := a) (S := {b}) (fun _ ↦ m) hgen

/-- In a 2-generated perfect group `G = closure {a, b}`, the twisted product `a * b ^ m` normally
generates `G` for every integer `m : ℤ`. -/
theorem normalClosure_mul_zpow_singleton_eq_top {a b : G} (m : ℤ)
    (hgen : closure ({a, b} : Set G) = ⊤) :
    normalClosure ({a * b ^ m} : Set G) = ⊤ := by
  have hba : closure (insert b ({a} : Set G)) = ⊤ := by rwa [Set.pair_comm] at hgen
  simpa only [Set.image_singleton] using
    normalClosure_mul_zpow_image_eq_top (x₀ := b) (S := {a}) (fun _ ↦ m) hba

/-- In a 2-generated perfect group `G = closure {a, b}`, the first generator `a` alone normally
generates `G`. -/
theorem normalClosure_left_of_closure_pair_eq_top {a b : G}
    (hgen : closure ({a, b} : Set G) = ⊤) :
    normalClosure ({a} : Set G) = ⊤ := by
  simpa only [zpow_zero, mul_one] using normalClosure_mul_zpow_singleton_eq_top (0 : ℤ) hgen

/-- In a 2-generated perfect group `G = closure {a, b}`, the second generator `b` alone normally
generates `G`. -/
theorem normalClosure_right_of_closure_pair_eq_top {a b : G}
    (hgen : closure ({a, b} : Set G) = ⊤) :
    normalClosure ({b} : Set G) = ⊤ := by
  simpa only [zpow_zero, one_mul] using normalClosure_zpow_mul_singleton_eq_top (0 : ℤ) hgen

/-- Deleting any single element `x₀` from a generating set `F` of a perfect group `G` leaves a
subset `F \ {x₀}` that still normally generates `G`. -/
theorem normalClosure_diff_singleton_eq_top {F : Set G} (x₀ : G) (hgen : closure F = ⊤) :
    normalClosure (F \ {x₀}) = ⊤ := by
  have hins : closure (insert x₀ (F \ {x₀})) = ⊤ := by
    rw [Set.insert_sdiff_singleton, eq_top_iff, ← hgen]
    exact closure_mono (Set.subset_insert x₀ F)
  simpa only [zpow_zero, one_mul, Set.image_id'] using
    normalClosure_zpow_mul_image_eq_top (x₀ := x₀) (S := F \ {x₀}) (fun _ ↦ 0) hins

/-- Sharp subset weight reduction for finite generating sets of perfect groups: if `F` is a finite
nonempty subset generating a perfect group `G`, there exists `R ⊆ F` with `R.Finite`,
`normalClosure R = ⊤`, and `R.ncard + 1 = F.ncard`. -/
theorem exists_subset_normalClosure_eq_top_ncard_add_one_eq {F : Set G} (hF : F.Finite)
    (hne : F.Nonempty) (hgen : closure F = ⊤) :
    ∃ R ⊆ F, R.Finite ∧ normalClosure R = ⊤ ∧ R.ncard + 1 = F.ncard := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨F \ {x₀}, Set.sdiff_subset, hF.sdiff, normalClosure_diff_singleton_eq_top x₀ hgen,
    Set.ncard_sdiff_singleton_add_one hx₀ hF⟩

/-- Finite generating-rank weight reduction in a perfect group: if `G` is generated by a finite
subset `F` of cardinality `r + 1` (`r : ℕ`), then `G` is normally generated by a finite subset `R`
of cardinality at most `r`. -/
theorem exists_finite_normalClosure_eq_top_ncard_le {F : Set G} {r : ℕ} (hF : F.Finite)
    (hcard : F.ncard = r + 1) (hgen : closure F = ⊤) :
    ∃ R : Set G, R.Finite ∧ normalClosure R = ⊤ ∧ R.ncard ≤ r := by
  have hne : F.Nonempty := (Set.ncard_pos hF).mp (by omega)
  obtain ⟨R, -, hRfin, hRtop, hRcard⟩ :=
    exists_subset_normalClosure_eq_top_ncard_add_one_eq hF hne hgen
  exact ⟨R, hRfin, hRtop, by omega⟩

/-- Finite generating-rank weight reduction in a perfect group: every finite nonempty generating
set `F` of `G` admits a finite subset `R` normally generating `G` with `R.ncard ≤ F.ncard - 1`. -/
theorem exists_normalClosure_eq_top_ncard_le_pred {F : Set G} (hF : F.Finite) (hne : F.Nonempty)
    (hgen : closure F = ⊤) :
    ∃ R : Set G, R.Finite ∧ normalClosure R = ⊤ ∧ R.ncard ≤ F.ncard - 1 := by
  obtain ⟨R, -, hRfin, hRtop, hRcard⟩ :=
    exists_subset_normalClosure_eq_top_ncard_add_one_eq hF hne hgen
  exact ⟨R, hRfin, hRtop, by omega⟩

/-- Commutator normal generation in perfect groups: for any generating set `S` of a perfect group
`G` (`closure S = ⊤`), the set of pairwise commutators `Set.image2 (fun x y ↦ ⁅x, y⁆) S S`
normally generates `G`. -/
theorem normalClosure_image2_commutator_eq_top {S : Set G} (hgen : closure S = ⊤) :
    normalClosure (Set.image2 (fun x y ↦ ⁅x, y⁆) S S) = ⊤ := by
  let N : Subgroup G := normalClosure (Set.image2 (fun x y ↦ ⁅x, y⁆) S S)
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let T : Set (G ⧸ N) := π '' S
  have hTgen : closure T = ⊤ := by
    rw [← MonoidHom.map_closure, hgen,
      Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)]
  have hTcomm : ∀ u ∈ T, ∀ v ∈ T, u * v = v * u := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff ⁅x, y⁆).mpr (subset_normalClosure ⟨x, hx, y, hy, rfl⟩)
  have hcentT : centralizer T = ⊤ := by
    rw [eq_top_iff, ← hTgen, closure_le]
    exact fun v hv ↦ mem_centralizer_iff.mpr fun u hu ↦ hTcomm u hu v hv
  have hcommQ : IsMulCommutative (G ⧸ N) :=
    ⟨⟨fun a b ↦ by
      have haT : a ∈ centralizer T := hcentT ▸ mem_top a
      have hb_cent : centralizer ({a} : Set (G ⧸ N)) = ⊤ := by
        rw [eq_top_iff, ← hTgen, closure_le]
        exact fun u hu ↦ mem_centralizer_iff.mpr fun z hz ↦
          Set.mem_singleton_iff.mp hz ▸ (mem_centralizer_iff.mp haT u hu).symm
      exact mem_centralizer_iff.mp (hb_cent ▸ mem_top b) a rfl⟩⟩
  have hsub : Subsingleton (G ⧸ N) := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact (eq_top_iff' _).mpr fun g ↦ (QuotientGroup.eq_one_iff g).mp (Subsingleton.elim (π g) 1)

/-- Single-commutator normal generation in 2-generated perfect groups: if `G` is perfect and
`closure ({a, b} : Set G) = ⊤`, then the single commutator `⁅a, b⁆` normally generates `G`. -/
theorem normalClosure_singleton_commutator_eq_top {a b : G}
    (hgen : closure ({a, b} : Set G) = ⊤) :
    normalClosure ({⁅a, b⁆} : Set G) = ⊤ := by
  have hab : ⁅a, b⁆ ∈ normalClosure ({⁅a, b⁆} : Set G) :=
    subset_normalClosure (Set.mem_singleton ⁅a, b⁆)
  refine top_unique ?_
  rw [← normalClosure_image2_commutator_eq_top hgen]
  refine normalClosure_le_normal ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe]; dsimp only
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [hx, Set.mem_singleton_iff.mp hy, commutatorElement_self]; exact one_mem _
  · rw [hx, Set.mem_singleton_iff.mp hy]; exact hab
  · rw [Set.mem_singleton_iff.mp hx, hy, ← commutatorElement_inv a b]; exact inv_mem hab
  · rw [Set.mem_singleton_iff.mp hx, hy, commutatorElement_self]; exact one_mem _

end PerfectNormalGeneration

/-! ### 5. Concrete Witnesses: Perfect `alternatingGroup (Fin 5)` vs Non-Perfect `Perm (Fin 3)` -/

section ConcreteWitnesses

/-- The alternating group `alternatingGroup (Fin 5)` of degree `5` is a perfect group. -/
theorem isPerfect_alternatingFinFive : Group.IsPerfect (alternatingGroup (Fin 5)) :=
  ⟨commutator_alternatingGroup_eq_top (by simp)⟩

/-- The `3`-cycle `(0 1 2)` as an explicit element of `alternatingGroup (Fin 5)`. -/
def threeCycleAlternatingFinFive : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- Definitional expansion of `Subgroup.threeCycleAlternatingFinFive`. -/
theorem threeCycleAlternatingFinFive_def :
    threeCycleAlternatingFinFive =
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩ := rfl

/-- Coercion of `Subgroup.threeCycleAlternatingFinFive` to `Equiv.Perm (Fin 5)`. -/
@[simp, grind =]
theorem coe_threeCycleAlternatingFinFive :
    (threeCycleAlternatingFinFive : Equiv.Perm (Fin 5)) = Equiv.swap 0 1 * Equiv.swap 1 2 := rfl

/-- The `5`-cycle `finRotate 5 = (0 1 2 3 4)` as an explicit element of
`alternatingGroup (Fin 5)`. -/
def fiveCycleAlternatingFinFive : alternatingGroup (Fin 5) :=
  ⟨finRotate 5, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- Definitional expansion of `Subgroup.fiveCycleAlternatingFinFive`. -/
theorem fiveCycleAlternatingFinFive_def :
    fiveCycleAlternatingFinFive =
      ⟨finRotate 5, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩ := rfl

/-- Coercion of `Subgroup.fiveCycleAlternatingFinFive` to `Equiv.Perm (Fin 5)`. -/
@[simp, grind =]
theorem coe_fiveCycleAlternatingFinFive :
    (fiveCycleAlternatingFinFive : Equiv.Perm (Fin 5)) = finRotate 5 := rfl

/-- The `3`-cycle `(0 1 2)` and the `5`-cycle `finRotate 5` generate `alternatingGroup (Fin 5)`. -/
theorem closure_threeCycle_fiveCycle_alternatingFinFive_eq_top :
    closure ({threeCycleAlternatingFinFive, fiveCycleAlternatingFinFive} :
        Set (alternatingGroup (Fin 5))) = ⊤ := by
  let K : Subgroup (Equiv.Perm (Fin 5)) :=
    (closure ({threeCycleAlternatingFinFive, fiveCycleAlternatingFinFive} :
        Set (alternatingGroup (Fin 5)))).map (alternatingGroup (Fin 5)).subtype
  have haK : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) ∈ K :=
    mem_map.mpr ⟨threeCycleAlternatingFinFive, subset_closure (Set.mem_insert _ _), rfl⟩
  have hbK : finRotate 5 ∈ K :=
    mem_map.mpr ⟨fiveCycleAlternatingFinFive, subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
  have hpow : ∀ i : Fin 5, ((finRotate 5 : Equiv.Perm (Fin 5)) ^ (i : ℕ)) 0 = i := by decide
  have htrans : MulAction.IsPretransitive K (Fin 5) := ⟨fun x y ↦ by
    refine ⟨⟨finRotate 5 ^ (y : ℕ) * (finRotate 5 ^ (x : ℕ))⁻¹,
      mul_mem (pow_mem hbK _) (inv_mem (pow_mem hbK _))⟩, ?_⟩
    change (finRotate 5 ^ (y : ℕ)) (((finRotate 5 ^ (x : ℕ))⁻¹ : Equiv.Perm (Fin 5)) x) = y
    have hx : ((finRotate 5 ^ (x : ℕ))⁻¹ : Equiv.Perm (Fin 5)) x = 0 := by
      simpa using
        congrArg (fun z ↦ ((finRotate 5 ^ (x : ℕ))⁻¹ : Equiv.Perm (Fin 5)) z) (hpow x).symm
    rw [hx, hpow]⟩
  have hord : orderOf (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have hle : alternatingGroup (Fin 5) ≤ K :=
    TauCeti.alternatingGroup_le_of_isPretransitive_of_orderOf_eq_three rfl htrans hord haK
  have hKeq : K = (⊤ : Subgroup (alternatingGroup (Fin 5))).map
      (alternatingGroup (Fin 5)).subtype := by
    rw [Subgroup.map_top, range_subtype]; exact le_antisymm (map_subtype_le _) hle
  exact map_injective (subtype_injective _) hKeq

/-- Concrete nontrivial witness in `alternatingGroup (Fin 5)`: `A₅` is nontrivial and perfect, and
its generating pair `a = (0 1 2)`, `b = (0 1 2 3 4)` satisfies `closure {a, b} = ⊤` together with
`normalClosure {a} = ⊤`, `normalClosure {b} = ⊤`, `normalClosure {a * b} = ⊤`, and
`normalClosure {⁅a, b⁆} = ⊤`. -/
theorem alternatingFinFive_perfect_commutator_normalClosure_witness :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      Group.IsPerfect (alternatingGroup (Fin 5)) ∧
      ∃ a b : alternatingGroup (Fin 5),
        closure ({a, b} : Set (alternatingGroup (Fin 5))) = ⊤ ∧
        normalClosure ({a} : Set (alternatingGroup (Fin 5))) = ⊤ ∧
        normalClosure ({b} : Set (alternatingGroup (Fin 5))) = ⊤ ∧
        normalClosure ({a * b} : Set (alternatingGroup (Fin 5))) = ⊤ ∧
        normalClosure ({⁅a, b⁆} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  have hnt : Nontrivial (alternatingGroup (Fin 5)) :=
    alternatingGroup.nontrivial_of_three_le_card (by simp)
  have hperf : Group.IsPerfect (alternatingGroup (Fin 5)) := isPerfect_alternatingFinFive
  have hgen := closure_threeCycle_fiveCycle_alternatingFinFive_eq_top
  exact ⟨hnt, hperf, threeCycleAlternatingFinFive, fiveCycleAlternatingFinFive, hgen,
    normalClosure_left_of_closure_pair_eq_top hgen,
    normalClosure_right_of_closure_pair_eq_top hgen,
    normalClosure_singleton_mul_eq_top _ _ hgen,
    normalClosure_singleton_commutator_eq_top hgen⟩

/-- The symmetric group `Equiv.Perm (Fin 3)` of order `6` is not perfect. -/
theorem not_isPerfect_permFinThree : ¬ Group.IsPerfect (Equiv.Perm (Fin 3)) := fun hperf ↦ by
  have htop : alternatingGroup (Fin 3) = ⊤ := by
    rw [← TauCeti.commutator_perm_fin_three_eq_alternatingGroup]; exact hperf.commutator_eq_top
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := htop ▸ mem_top _
  rw [Equiv.Perm.mem_alternatingGroup] at hmem; exact absurd hmem (by decide)

/-- In `Equiv.Perm (Fin 3)`, the transposition `(0 1)` and the `3`-cycle `finRotate 3 = (0 1 2)`
generate the full symmetric group. -/
theorem closure_swap_zero_one_finRotate_three_eq_top :
    closure ({Equiv.swap (0 : Fin 3) 1, finRotate 3} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  have hall : ∀ g : Equiv.Perm (Fin 3),
      g = 1 ∨ g = Equiv.swap 0 1 ∨ g = finRotate 3 ∨ g = (finRotate 3)⁻¹ ∨
        g = Equiv.swap 0 1 * finRotate 3 ∨ g = finRotate 3 * Equiv.swap 0 1 := by decide
  have ha : Equiv.swap (0 : Fin 3) 1 ∈
      closure ({Equiv.swap (0 : Fin 3) 1, finRotate 3} : Set (Equiv.Perm (Fin 3))) :=
    subset_closure (Set.mem_insert _ _)
  have hb : finRotate 3 ∈
      closure ({Equiv.swap (0 : Fin 3) 1, finRotate 3} : Set (Equiv.Perm (Fin 3))) :=
    subset_closure (Set.mem_insert_of_mem _ rfl)
  refine (eq_top_iff' _).mpr fun g ↦ ?_
  rcases hall g with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [one_mem _, ha, hb, inv_mem hb, mul_mem ha hb, mul_mem hb ha]

/-- In `Equiv.Perm (Fin 3)`, the normal closure of the single commutator
`⁅Equiv.swap 0 1, finRotate 3⁆` equals `alternatingGroup (Fin 3)`. -/
theorem normalClosure_commutator_swap_zero_one_finRotate_three :
    normalClosure ({⁅Equiv.swap (0 : Fin 3) 1, finRotate 3⁆} : Set (Equiv.Perm (Fin 3))) =
      alternatingGroup (Fin 3) := by
  have hcomm : ⁅Equiv.swap (0 : Fin 3) 1, finRotate 3⁆ = finRotate 3 := by decide
  rw [hcomm]
  refine le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)) ?_
  · rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]; decide
  · have heven : ∀ g : Equiv.Perm (Fin 3),
        Equiv.Perm.sign g = 1 → g = 1 ∨ g = finRotate 3 ∨ g = (finRotate 3)⁻¹ := by decide
    intro g hg
    rcases heven g (Equiv.Perm.mem_alternatingGroup.mp hg) with rfl | rfl | rfl
    exacts [one_mem _, subset_normalClosure rfl, inv_mem (subset_normalClosure rfl)]

/-- In `Equiv.Perm (Fin 3)`, the normal closure of `⁅Equiv.swap 0 1, finRotate 3⁆` is a proper
subgroup (`≠ ⊤`), showing that perfection of `G` in
`Subgroup.normalClosure_singleton_commutator_eq_top` cannot be omitted. -/
theorem normalClosure_commutator_swap_zero_one_finRotate_three_ne_top :
    normalClosure ({⁅Equiv.swap (0 : Fin 3) 1, finRotate 3⁆} : Set (Equiv.Perm (Fin 3))) ≠ ⊤ := by
  rw [normalClosure_commutator_swap_zero_one_finRotate_three]
  intro htop
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := htop ▸ mem_top _
  rw [Equiv.Perm.mem_alternatingGroup] at hmem; exact absurd hmem (by decide)

/-- Non-perfect counterexample witness in `Equiv.Perm (Fin 3)`: `S₃` is nontrivial and not perfect,
and its generating pair `a = Equiv.swap 0 1`, `b = finRotate 3` satisfies `closure {a, b} = ⊤` yet
`normalClosure {⁅a, b⁆} = alternatingGroup (Fin 3) ≠ ⊤`. -/
theorem permFinThree_commutator_normalClosure_ne_top_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ Group.IsPerfect (Equiv.Perm (Fin 3)) ∧
      ∃ a b : Equiv.Perm (Fin 3),
        closure ({a, b} : Set (Equiv.Perm (Fin 3))) = ⊤ ∧
        normalClosure ({⁅a, b⁆} : Set (Equiv.Perm (Fin 3))) = alternatingGroup (Fin 3) ∧
        normalClosure ({⁅a, b⁆} : Set (Equiv.Perm (Fin 3))) ≠ ⊤ :=
  ⟨inferInstance, not_isPerfect_permFinThree, Equiv.swap 0 1, finRotate 3,
    closure_swap_zero_one_finRotate_three_eq_top,
    normalClosure_commutator_swap_zero_one_finRotate_three,
    normalClosure_commutator_swap_zero_one_finRotate_three_ne_top⟩

end ConcreteWitnesses

end Subgroup

end
