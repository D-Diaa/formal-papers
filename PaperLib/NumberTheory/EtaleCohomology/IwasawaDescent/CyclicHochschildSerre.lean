module

public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.CyclicHerbrandExactness
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Cyclic Tower Hochschild–Serre Filtration and Concrete Witnesses

Building on `CyclicHerbrandExactness`, this module establishes multi-step Hochschild–Serre
inflation functoriality, intermediate step exactness, tame intermediate step isomorphisms, and
explicit degree-`2` cyclic `p`-power kernel filtration along normal subgroup chains
`S : ℕ → Subgroup G` for genuine representations `A : Rep k G`. It then constructs explicit
non-abelian dihedral (`DihedralGroup 3` over `ZMod 3` and `ZMod 2`) and unipotent `ZMod 9`
witnesses together with an explicit sharpness counterexample showing that degree-`2` inflation can
vanish on a nontrivial `H²(G ⧸ S, A^S)` when `H¹(S, A) ≠ 0`.

## Main declarations

- **Normal and cyclic tower filtration control**:
  `quotientFactorHom`, `quotientFactorHom_surjective`, `ker_quotientFactorHom`,
  `towerInvariantsHom`, `towerInflation`, `towerInflation_refl`, `towerInflation_trans`,
  `towerInflation_comp_ambient`, `towerInflation_comp_HInfRes_f`, `subquotientEmbedHom`,
  `towerSubquotientCoeffHom`, `towerSubquotientRes`, `towerInflation_succ_injective_and_exact`,
  `towerInflation_one_injective_and_exact`, `towerInflation_two_injective_and_exact`,
  `isIso_towerInflation_succ_of_invertible`, `isIso_towerInflation_succ_zmod_prime_pow`,
  `chainInflation`, `chainInflation_refl`, `chainInflation_trans`, `chainInflation_comp_ambient`,
  `chainInflation_comp_HInfRes_f`, `chainInflation_one_injective_and_exact`,
  `chainInflation_two_injective_and_exact`, `isIso_chainInflation_succ_of_invertible`,
  `chainInflation_two_cyclicQuotientH2Equiv_mk`, `mem_ker_chainInflation_two_iff`,
  `mem_ker_chainInflation_two_prime_pow_iff`.
- **Non-abelian dihedral witnesses (tame & wild)**:
  `not_isMulCommutative_dihedralThree`, `dihedralThreeQuotientEquiv`, `dihedralSignUnitsHom`,
  `dihedralSignRep`, `isZero_dihedralSignRep_quotient_succ`, `natCard_h1_dihedralSignRep_eq_three`,
  `dihedralTrivialRepF2`, `isZero_res_dihedralTrivialRepF2_succ`,
  `natCard_h1_dihedralTrivialRepF2_eq_two`, `natCard_h2_dihedralTrivialRepF2_eq_two`,
  `natCard_h2_eq_h1_dihedralTrivialRepF2_quotient`.
- **Unipotent `ZMod 9` witness and degree-`2` inflation sharpness**:
  `zmodNineToThreeHom`, `zmodNineToThreeHom_surjective`, `zmodNineOrderThreeSubgroup`,
  `unipotentShearMat`, `unipotentShearZMod9Rep`, `unipotentShearZMod9Rep_nontrivial_invariants`,
  `natCard_h1_unipotentShearZMod9Rep_eq_three`, `natCard_h2_unipotentShearZMod9Rep_eq_three`,
  `natCard_h1_quotient_unipotentShearZMod9Rep_eq_three`,
  `natCard_h2_quotient_unipotentShearZMod9Rep_eq_three`,
  `HInfRes_two_f_eq_zero_unipotentShearZMod9Rep`,
  `not_mono_HInfRes_two_unipotentShearZMod9Rep`,
  `not_isZero_res_h1_unipotentShearZMod9Rep`.

## References

- J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Springer, Chapter II (§§2.1–2.4), Chapter VIII (Proposition 8.4.8.4), and Chapter XI
  (Theorem 11.1.8).
- C. Soulé (1999), *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517**,
  209–221 (§1.3).
- K. S. Brown (1982), *Cohomology of Groups*, GTM 87, Springer, Chapter III §§9–10.
-/

@[expose] public section

namespace EtaleCohomology.TowerDescent

universe u

open CategoryTheory Limits Rep
open scoped IsMulCommutative

/-! ### Section 1: Multi-Step Normal and Cyclic Tower Filtration Control -/

section TowerFiltration

variable {k G : Type u} [CommRing k] [Group G]

/-- Canonical quotient projection `G ⧸ K →* G ⧸ H` for normal subgroups `K ≤ H` of `G`. -/
def quotientFactorHom {K H : Subgroup G} [K.Normal] [H.Normal] (hKH : K ≤ H) :
    G ⧸ K →* G ⧸ H :=
  QuotientGroup.map K H (MonoidHom.id G) (Subgroup.comap_id H ▸ hKH)

/-- Evaluation of `quotientFactorHom` on coset representatives. -/
@[scoped simp]
theorem quotientFactorHom_mk {K H : Subgroup G} [K.Normal] [H.Normal] (hKH : K ≤ H) (g : G) :
    quotientFactorHom hKH (QuotientGroup.mk g) = QuotientGroup.mk g :=
  rfl

/-- Surjectivity of `quotientFactorHom hKH : G ⧸ K →* G ⧸ H`. -/
theorem quotientFactorHom_surjective {K H : Subgroup G} [K.Normal] [H.Normal] (hKH : K ≤ H) :
    Function.Surjective (quotientFactorHom hKH) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H g => exact ⟨QuotientGroup.mk g, rfl⟩

/-- The kernel of `quotientFactorHom hKH : G ⧸ K →* G ⧸ H` is `H.map (QuotientGroup.mk' K)`. -/
theorem ker_quotientFactorHom {K H : Subgroup G} [K.Normal] [H.Normal] (hKH : K ≤ H) :
    (quotientFactorHom hKH).ker = H.map (QuotientGroup.mk' K) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [MonoidHom.mem_ker, quotientFactorHom_mk, QuotientGroup.eq_one_iff, Subgroup.mem_map]
    constructor
    · intro hg
      exact ⟨g, hg, rfl⟩
    · rintro ⟨h, hh, hgh⟩
      have hrel : h⁻¹ * g ∈ K := QuotientGroup.eq.1 hgh
      have hmem : h * (h⁻¹ * g) ∈ H := H.mul_mem hh (hKH hrel)
      simpa using hmem

/-- Equivariant coefficient inclusion `A^H ⟶ A^K` along `quotientFactorHom hKH`. -/
noncomputable def towerInvariantsHom (A : Rep.{u} k G) {K H : Subgroup G} [K.Normal] [H.Normal]
    (hKH : K ≤ H) :
    Rep.res (quotientFactorHom hKH) (A.quotientToInvariants H) ⟶ A.quotientToInvariants K :=
  Rep.ofHom ⟨Submodule.inclusion (fun _ hx s ↦ hx ⟨s.1, hKH s.2⟩), fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H _ => rfl⟩

/-- Underlying carrier evaluation of `towerInvariantsHom`. -/
theorem coe_towerInvariantsHom_apply (A : Rep.{u} k G) {K H : Subgroup G} [K.Normal] [H.Normal]
    (hKH : K ≤ H) (x : Representation.invariants (A.ρ.comp H.subtype)) :
    ((towerInvariantsHom A hKH).hom x : A.V) = x.1 :=
  rfl

/-- Injectivity of `towerInvariantsHom`. -/
theorem towerInvariantsHom_injective (A : Rep.{u} k G) {K H : Subgroup G} [K.Normal] [H.Normal]
    (hKH : K ≤ H) :
    Function.Injective (towerInvariantsHom A hKH).hom := by
  intro x y h
  apply Subtype.ext
  change ((towerInvariantsHom A hKH).hom x : A.V) = ((towerInvariantsHom A hKH).hom y : A.V)
  rw [h]

/-- The image of `towerInvariantsHom A hKH` inside `A^K` equals the invariants of `A^K` under
`(quotientFactorHom hKH).ker`. -/
theorem range_towerInvariantsHom (A : Rep.{u} k G) {K H : Subgroup G} [K.Normal] [H.Normal]
    (hKH : K ≤ H) :
    LinearMap.range (towerInvariantsHom A hKH).hom.toLinearMap =
      Representation.invariants
        ((A.quotientToInvariants K).ρ.comp (quotientFactorHom hKH).ker.subtype) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ ⟨q, hq⟩
    rw [ker_quotientFactorHom hKH, Subgroup.mem_map] at hq
    obtain ⟨h, hh, rfl⟩ := hq
    exact Subtype.ext (x.2 ⟨h, hh⟩)
  · intro hy
    refine ⟨⟨y.1, fun ⟨h, hh⟩ ↦ ?_⟩, Subtype.ext rfl⟩
    have hmem : (QuotientGroup.mk h : G ⧸ K) ∈ (quotientFactorHom hKH).ker := by
      rw [ker_quotientFactorHom hKH, Subgroup.mem_map]
      exact ⟨h, hh, rfl⟩
    exact congrArg Subtype.val (hy ⟨QuotientGroup.mk h, hmem⟩)

/-- Tower inflation morphism `H^q(G ⧸ H, A^H) ⟶ H^q(G ⧸ K, A^K)` for normal subgroups `K ≤ H`. -/
noncomputable def towerInflation (A : Rep.{u} k G) {K H : Subgroup G} [K.Normal] [H.Normal]
    (hKH : K ≤ H) (q : ℕ) :
    groupCohomology (A.quotientToInvariants H) q ⟶
      groupCohomology (A.quotientToInvariants K) q :=
  groupCohomology.map (quotientFactorHom hKH) (towerInvariantsHom A hKH) q

/-- Reflexivity of `towerInflation`: `inf_{H, H}^q = 𝟙`. -/
theorem towerInflation_refl (A : Rep.{u} k G) (H : Subgroup G) [H.Normal] (q : ℕ) :
    towerInflation A (le_refl H) q = 𝟙 (groupCohomology (A.quotientToInvariants H) q) := by
  rw [towerInflation, ← groupCohomology.map_id]
  refine groupCohomology.map_congr ?_ ?_ q
  · ext x
    rfl
  · ext x
    rfl

/-- Functorial transitivity of `towerInflation` along `L ≤ K ≤ H`. -/
theorem towerInflation_trans (A : Rep.{u} k G) {L K H : Subgroup G}
    [L.Normal] [K.Normal] [H.Normal] (hLK : L ≤ K) (hKH : K ≤ H) (q : ℕ) :
    towerInflation A hKH q ≫ towerInflation A hLK q =
      towerInflation A (hLK.trans hKH) q := by
  rw [towerInflation, towerInflation, towerInflation, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ q
  · ext x
    rfl
  · ext x
    rfl

/-- Compatibility of `towerInflation` with ambient inflation into `H^q(G, A)`. -/
theorem towerInflation_comp_ambient (A : Rep.{u} k G) {K H : Subgroup G} [K.Normal] [H.Normal]
    (hKH : K ≤ H) (q : ℕ) :
    towerInflation A hKH q ≫
      groupCohomology.map (QuotientGroup.mk' K) (Rep.ofHom (A.ρ.quotientToInvariants_lift K)) q =
    groupCohomology.map (QuotientGroup.mk' H) (Rep.ofHom (A.ρ.quotientToInvariants_lift H)) q := by
  rw [towerInflation, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ q
  · ext g
    rfl
  · ext x
    rfl

/-- Positive-degree `HInfRes` form of `towerInflation_comp_ambient`. -/
theorem towerInflation_comp_HInfRes_f (A : Rep.{u} k G) {K H : Subgroup G} [K.Normal] [H.Normal]
    (hKH : K ≤ H) (n : ℕ) :
    towerInflation A hKH (n + 1) ≫ (groupCohomology.HInfRes A K (n + 1)).f =
      (groupCohomology.HInfRes A H (n + 1)).f :=
  towerInflation_comp_ambient A hKH (n + 1)

/-- Canonical injective group homomorphism `H ⧸ K.subgroupOf H →* G ⧸ K` for normal `K`. -/
def subquotientEmbedHom (K H : Subgroup G) [K.Normal] :
    H ⧸ K.subgroupOf H →* G ⧸ K :=
  QuotientGroup.lift (K.subgroupOf H) ((QuotientGroup.mk' K).comp H.subtype) fun s hs ↦
    (QuotientGroup.eq_one_iff (s : G)).2 (Subgroup.mem_subgroupOf.1 hs)

private lemma subquotientEmbedHom_injective (K H : Subgroup G) [K.Normal] :
    Function.Injective (subquotientEmbedHom K H) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H h =>
    have hmem : (h : G) ∈ K := (QuotientGroup.eq_one_iff (h : G)).1 hq
    exact (QuotientGroup.eq_one_iff h).2 (Subgroup.mem_subgroupOf.2 hmem)

private lemma range_subquotientEmbedHom {K H : Subgroup G} [K.Normal] [H.Normal] (hKH : K ≤ H) :
    (subquotientEmbedHom K H).range = (quotientFactorHom hKH).ker := by
  rw [ker_quotientFactorHom hKH]
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    induction r using QuotientGroup.induction_on with
    | H h => exact ⟨h.1, h.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨QuotientGroup.mk ⟨h, hh⟩, rfl⟩

/-- Equivariant morphism `A^K ⟶ (Rep.res H.subtype A)^{K ∩ H}` along `subquotientEmbedHom K H`. -/
noncomputable def towerSubquotientCoeffHom (A : Rep.{u} k G) (K H : Subgroup G) [K.Normal] :
    Rep.res (subquotientEmbedHom K H) (A.quotientToInvariants K) ⟶
      (Rep.res H.subtype A).quotientToInvariants (K.subgroupOf H) :=
  Rep.ofHom
    { toFun := fun x ↦ ⟨x.1, fun s ↦ x.2 ⟨s.1.1, Subgroup.mem_subgroupOf.1 s.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      isIntertwining' := fun r ↦ by
        induction r using QuotientGroup.induction_on with
        | H _ => rfl }

private lemma towerSubquotientCoeffHom_bijective (A : Rep.{u} k G) {K H : Subgroup G} [K.Normal]
    (hKH : K ≤ H) :
    Function.Bijective (towerSubquotientCoeffHom A K H).hom := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · apply Subtype.ext
    change ((towerSubquotientCoeffHom A K H).hom x : A.V) =
      ((towerSubquotientCoeffHom A K H).hom y : A.V)
    rw [h]
  · refine ⟨⟨y.1, fun ⟨k₀, hk₀⟩ ↦ ?_⟩, rfl⟩
    exact y.2 ⟨⟨k₀, hKH hk₀⟩, Subgroup.mem_subgroupOf.2 hk₀⟩

/-- Subquotient restriction map `H^q(G ⧸ K, A^K) ⟶ H^q(H ⧸ K, A^K)` for normal `K`. -/
noncomputable def towerSubquotientRes (A : Rep.{u} k G) (K H : Subgroup G) [K.Normal] (q : ℕ) :
    groupCohomology (A.quotientToInvariants K) q ⟶
      groupCohomology ((Rep.res H.subtype A).quotientToInvariants (K.subgroupOf H)) q :=
  groupCohomology.map (subquotientEmbedHom K H) (towerSubquotientCoeffHom A K H) q

/-- General positive-degree tower inflation injectivity and exactness along normal `K ≤ H`: if
`H^{i+1}(H ⧸ K, A^K) = 0` for all `i < q`, then `inf_{H, K}^{q+1}` is injective with image
`ker (res_{K, H}^{q+1})`. -/
theorem towerInflation_succ_injective_and_exact (A : Rep.{u} k G) {K H : Subgroup G}
    [K.Normal] [H.Normal] (hKH : K ≤ H) (q : ℕ)
    (hC : ∀ i < q, IsZero (groupCohomology
      ((Rep.res H.subtype A).quotientToInvariants (K.subgroupOf H)) (i + 1))) :
    Function.Injective (towerInflation A hKH (q + 1)).hom ∧
      LinearMap.range (towerInflation A hKH (q + 1)).hom =
        LinearMap.ker (towerSubquotientRes A K H (q + 1)).hom :=
  ⟨TauCeti.groupCohomology.map_succ_injective_of_extension
      (quotientFactorHom_surjective hKH) (towerInvariantsHom_injective A hKH)
      (range_towerInvariantsHom A hKH) (subquotientEmbedHom_injective K H)
      (range_subquotientEmbedHom hKH) (towerSubquotientCoeffHom_bijective A hKH) q hC,
    TauCeti.groupCohomology.range_map_succ_eq_ker_map_succ
      (quotientFactorHom_surjective hKH) (towerInvariantsHom_injective A hKH)
      (range_towerInvariantsHom A hKH) (subquotientEmbedHom_injective K H)
      (range_subquotientEmbedHom hKH) (towerSubquotientCoeffHom_bijective A hKH) q hC⟩

/-- Unconditional degree-`1` tower inflation injectivity and exactness:
`0 → H¹(G ⧸ H, A^H) → H¹(G ⧸ K, A^K) → H¹(H ⧸ K, A^K)`. -/
theorem towerInflation_one_injective_and_exact (A : Rep.{u} k G) {K H : Subgroup G}
    [K.Normal] [H.Normal] (hKH : K ≤ H) :
    Function.Injective (towerInflation A hKH 1).hom ∧
      LinearMap.range (towerInflation A hKH 1).hom =
        LinearMap.ker (towerSubquotientRes A K H 1).hom :=
  towerInflation_succ_injective_and_exact A hKH 0 fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Conditional degree-`2` tower inflation injectivity and exactness when
`H¹(H ⧸ K, A^K) = 0`. -/
theorem towerInflation_two_injective_and_exact (A : Rep.{u} k G) {K H : Subgroup G}
    [K.Normal] [H.Normal] (hKH : K ≤ H)
    (h1 : IsZero (groupCohomology
      ((Rep.res H.subtype A).quotientToInvariants (K.subgroupOf H)) 1)) :
    Function.Injective (towerInflation A hKH 2).hom ∧
      LinearMap.range (towerInflation A hKH 2).hom =
        LinearMap.ker (towerSubquotientRes A K H 2).hom := by
  refine towerInflation_succ_injective_and_exact A hKH 1 fun i hi ↦ ?_
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  exact h1

/-- Tame intermediate tower isomorphism: when `|H ⧸ K|` is invertible in `k`, tower inflation
`H^{q+1}(G ⧸ H, A^H) ⟶ H^{q+1}(G ⧸ K, A^K)` is an isomorphism in every positive degree `q + 1`. -/
theorem isIso_towerInflation_succ_of_invertible (A : Rep.{u} k G) {K H : Subgroup G}
    [K.Normal] [H.Normal] (hKH : K ≤ H)
    [Fintype (H ⧸ K.subgroupOf H)] [Invertible (Fintype.card (H ⧸ K.subgroupOf H) : k)]
    (q : ℕ) :
    IsIso (towerInflation A hKH (q + 1)) := by
  have hC : ∀ i : ℕ, IsZero (groupCohomology
      ((Rep.res H.subtype A).quotientToInvariants (K.subgroupOf H)) (i + 1)) :=
    fun i ↦ isZero_quotientToInvariants_succ (Rep.res H.subtype A) (K.subgroupOf H) i
  obtain ⟨hinj, hexact⟩ := towerInflation_succ_injective_and_exact A hKH q fun i _ ↦ hC i
  have hker_top : LinearMap.ker (towerSubquotientRes A K H (q + 1)).hom = ⊤ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact (ModuleCat.subsingleton_of_isZero (hC q)).elim _ 0
  have hsurj : Function.Surjective (towerInflation A hKH (q + 1)).hom :=
    LinearMap.range_eq_top.1 (hexact.trans hker_top)
  have hmono : Mono (towerInflation A hKH (q + 1)) := (ModuleCat.mono_iff_injective _).2 hinj
  have hepi : Epi (towerInflation A hKH (q + 1)) := (ModuleCat.epi_iff_surjective _).2 hsurj
  exact isIso_of_mono_of_epi _

/-- `ℓ ≠ p` prime-power specialization of `isIso_towerInflation_succ_of_invertible` when
`|H ⧸ K| = p ^ n` and `k = ZMod (ℓ ^ m)` for distinct primes `p ≠ ℓ`. -/
theorem isIso_towerInflation_succ_zmod_prime_pow {G₀ : Type} [Group G₀] {p ℓ m n : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (A : Rep (ZMod (ℓ ^ m)) G₀) {K H : Subgroup G₀} [K.Normal] [H.Normal] (hKH : K ≤ H)
    [Fintype (H ⧸ K.subgroupOf H)]
    (hcard : Fintype.card (H ⧸ K.subgroupOf H) = p ^ n) (q : ℕ) :
    IsIso (towerInflation A hKH (q + 1)) := by
  have hinv : Invertible (Fintype.card (H ⧸ K.subgroupOf H) : ZMod (ℓ ^ m)) :=
    invertibleCardQuotientZModPrimePow hp hℓ hpℓ m hcard
  exact isIso_towerInflation_succ_of_invertible A hKH q

/-- Chain inflation morphism `H^q(G ⧸ S m, A^{S m}) ⟶ H^q(G ⧸ S n, A^{S n})` (`m ≤ n`) along an
antitone filtration `S : ℕ → Subgroup G` of normal subgroups. -/
noncomputable def chainInflation (A : Rep.{u} k G) {S : ℕ → Subgroup G} [∀ t, (S t).Normal]
    (hS : Antitone S) {m n : ℕ} (hmn : m ≤ n) (q : ℕ) :
    groupCohomology (A.quotientToInvariants (S m)) q ⟶
      groupCohomology (A.quotientToInvariants (S n)) q :=
  towerInflation A (hS hmn) q

/-- Reflexivity of `chainInflation` at level `m`. -/
theorem chainInflation_refl (A : Rep.{u} k G) {S : ℕ → Subgroup G} [∀ t, (S t).Normal]
    (hS : Antitone S) (m q : ℕ) :
    chainInflation A hS (le_refl m) q =
      𝟙 (groupCohomology (A.quotientToInvariants (S m)) q) :=
  towerInflation_refl A (S m) q

/-- Transitivity of `chainInflation` across `m ≤ n ≤ r`. -/
theorem chainInflation_trans (A : Rep.{u} k G) {S : ℕ → Subgroup G} [∀ t, (S t).Normal]
    (hS : Antitone S) {m n r : ℕ} (hmn : m ≤ n) (hnr : n ≤ r) (q : ℕ) :
    chainInflation A hS hmn q ≫ chainInflation A hS hnr q =
      chainInflation A hS (hmn.trans hnr) q :=
  towerInflation_trans A (hS hnr) (hS hmn) q

/-- Compatibility of `chainInflation` with ambient inflation into `H^q(G, A)`. -/
theorem chainInflation_comp_ambient (A : Rep.{u} k G) {S : ℕ → Subgroup G} [∀ t, (S t).Normal]
    (hS : Antitone S) {m n : ℕ} (hmn : m ≤ n) (q : ℕ) :
    chainInflation A hS hmn q ≫
      groupCohomology.map (QuotientGroup.mk' (S n))
        (Rep.ofHom (A.ρ.quotientToInvariants_lift (S n))) q =
    groupCohomology.map (QuotientGroup.mk' (S m))
      (Rep.ofHom (A.ρ.quotientToInvariants_lift (S m))) q :=
  towerInflation_comp_ambient A (hS hmn) q

/-- Positive-degree `HInfRes` form of `chainInflation_comp_ambient`. -/
theorem chainInflation_comp_HInfRes_f (A : Rep.{u} k G) {S : ℕ → Subgroup G} [∀ t, (S t).Normal]
    (hS : Antitone S) {m n : ℕ} (hmn : m ≤ n) (q : ℕ) :
    chainInflation A hS hmn (q + 1) ≫ (groupCohomology.HInfRes A (S n) (q + 1)).f =
      (groupCohomology.HInfRes A (S m) (q + 1)).f :=
  towerInflation_comp_HInfRes_f A (hS hmn) q

/-- Unconditional degree-`1` injectivity and exactness for `chainInflation`. -/
theorem chainInflation_one_injective_and_exact (A : Rep.{u} k G) {S : ℕ → Subgroup G}
    [∀ t, (S t).Normal] (hS : Antitone S) {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (chainInflation A hS hmn 1).hom ∧
      LinearMap.range (chainInflation A hS hmn 1).hom =
        LinearMap.ker (towerSubquotientRes A (S n) (S m) 1).hom :=
  towerInflation_one_injective_and_exact A (hS hmn)

/-- Conditional degree-`2` injectivity and exactness for `chainInflation` when
`H¹(S m ⧸ S n, A^{S n}) = 0`. -/
theorem chainInflation_two_injective_and_exact (A : Rep.{u} k G) {S : ℕ → Subgroup G}
    [∀ t, (S t).Normal] (hS : Antitone S) {m n : ℕ} (hmn : m ≤ n)
    (h1 : IsZero (groupCohomology
      ((Rep.res (S m).subtype A).quotientToInvariants ((S n).subgroupOf (S m))) 1)) :
    Function.Injective (chainInflation A hS hmn 2).hom ∧
      LinearMap.range (chainInflation A hS hmn 2).hom =
        LinearMap.ker (towerSubquotientRes A (S n) (S m) 2).hom :=
  towerInflation_two_injective_and_exact A (hS hmn) h1

/-- Tame step isomorphism along a normal chain `S`: when `|S m ⧸ S n|` is invertible in `k`,
`chainInflation A hS hmn (q + 1)` is an isomorphism for every `q : ℕ`. -/
theorem isIso_chainInflation_succ_of_invertible (A : Rep.{u} k G) {S : ℕ → Subgroup G}
    [∀ t, (S t).Normal] (hS : Antitone S) {m n : ℕ} (hmn : m ≤ n)
    [Fintype (S m ⧸ (S n).subgroupOf (S m))]
    [Invertible (Fintype.card (S m ⧸ (S n).subgroupOf (S m)) : k)] (q : ℕ) :
    IsIso (chainInflation A hS hmn (q + 1)) :=
  isIso_towerInflation_succ_of_invertible A (hS hmn) q

/-- Explicit action of `chainInflation` in degree `2` on cyclic periodicity classes: when
`quotientFactorHom (hS hmn) g_n = g_m` and `|G ⧸ S n| = d * |G ⧸ S m|`, inflation multiplies the
representative `a ∈ A^G` by the relative degree `d`. -/
theorem chainInflation_two_cyclicQuotientH2Equiv_mk (A : Rep.{u} k G) {S : ℕ → Subgroup G}
    [∀ t, (S t).Normal] (hS : Antitone S) {m n : ℕ} (hmn : m ≤ n)
    [Fintype (G ⧸ S m)] [Fintype (G ⧸ S n)]
    (g_m : G ⧸ S m) (hg_m : ∀ x : G ⧸ S m, x ∈ Subgroup.zpowers g_m)
    (g_n : G ⧸ S n) (hg_n : ∀ x : G ⧸ S n, x ∈ Subgroup.zpowers g_n)
    (hgen : quotientFactorHom (hS hmn) g_n = g_m)
    (d : ℕ) (hd : Nat.card (G ⧸ S n) = d * Nat.card (G ⧸ S m))
    (a : A.ρ.invariants) :
    (chainInflation A hS hmn 2).hom
        (cyclicQuotientH2Equiv A (S m) g_m hg_m (Submodule.Quotient.mk a)) =
      cyclicQuotientH2Equiv A (S n) g_n hg_n (Submodule.Quotient.mk (d • a)) := by
  have hcyc_m : IsCyclic (G ⧸ S m) := ⟨g_m, fun x ↦ Subgroup.mem_zpowers_iff.1 (hg_m x)⟩
  have hcyc_n : IsCyclic (G ⧸ S n) := ⟨g_n, fun x ↦ Subgroup.mem_zpowers_iff.1 (hg_n x)⟩
  rw [cyclicQuotientH2Equiv_mk, cyclicQuotientH2Equiv_mk, chainInflation, towerInflation]
  refine Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two
    (A.quotientToInvariants (S n)) g_n hg_n (quotientFactorHom (hS hmn)) hg_m 1
    (by rw [hgen, pow_one]) (towerInvariantsHom A (hS hmn)) d
    (by rw [one_mul, hd]) _ _ ?_
  ext
  rfl

/-- Exact degree-`2` kernel characterization for cyclic tower inflation: a class represented by
`a ∈ A^G` at level `m` lies in `ker (chainInflation A hS hmn 2)` if and only if
`d • a.1 ∈ quotientNormSubmodule A (S n)`. -/
theorem mem_ker_chainInflation_two_iff (A : Rep.{u} k G) {S : ℕ → Subgroup G}
    [∀ t, (S t).Normal] (hS : Antitone S) {m n : ℕ} (hmn : m ≤ n)
    [Fintype (G ⧸ S m)] [Fintype (G ⧸ S n)]
    (g_m : G ⧸ S m) (hg_m : ∀ x : G ⧸ S m, x ∈ Subgroup.zpowers g_m)
    (g_n : G ⧸ S n) (hg_n : ∀ x : G ⧸ S n, x ∈ Subgroup.zpowers g_n)
    (hgen : quotientFactorHom (hS hmn) g_n = g_m)
    (d : ℕ) (hd : Nat.card (G ⧸ S n) = d * Nat.card (G ⧸ S m))
    (a : A.ρ.invariants) :
    cyclicQuotientH2Equiv A (S m) g_m hg_m (Submodule.Quotient.mk a) ∈
        LinearMap.ker (chainInflation A hS hmn 2).hom ↔
      d • a.1 ∈ quotientNormSubmodule A (S n) := by
  rw [LinearMap.mem_ker,
    chainInflation_two_cyclicQuotientH2Equiv_mk A hS hmn g_m hg_m g_n hg_n hgen d hd a,
    LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf,
    Submodule.mem_comap, Submodule.coe_subtype]
  rfl

/-- Specialization of `mem_ker_chainInflation_two_iff` to a `p`-power cyclic quotient tower
(`Nat.card (G ⧸ S t) = p ^ t` for all `t`), where `d = p ^ (n - m)` for `m ≤ n`. -/
theorem mem_ker_chainInflation_two_prime_pow_iff (A : Rep.{u} k G) {S : ℕ → Subgroup G}
    [∀ t, (S t).Normal] (hS : Antitone S) {p m n : ℕ} (hmn : m ≤ n)
    [Fintype (G ⧸ S m)] [Fintype (G ⧸ S n)]
    (g_m : G ⧸ S m) (hg_m : ∀ x : G ⧸ S m, x ∈ Subgroup.zpowers g_m)
    (g_n : G ⧸ S n) (hg_n : ∀ x : G ⧸ S n, x ∈ Subgroup.zpowers g_n)
    (hgen : quotientFactorHom (hS hmn) g_n = g_m)
    (hcard_m : Nat.card (G ⧸ S m) = p ^ m)
    (hcard_n : Nat.card (G ⧸ S n) = p ^ n)
    (a : A.ρ.invariants) :
    cyclicQuotientH2Equiv A (S m) g_m hg_m (Submodule.Quotient.mk a) ∈
        LinearMap.ker (chainInflation A hS hmn 2).hom ↔
      (p ^ (n - m)) • a.1 ∈ quotientNormSubmodule A (S n) := by
  have hd : Nat.card (G ⧸ S n) = p ^ (n - m) * Nat.card (G ⧸ S m) := by
    rw [hcard_n, hcard_m, ← pow_add, Nat.sub_add_cancel hmn]
  exact mem_ker_chainInflation_two_iff A hS hmn g_m hg_m g_n hg_n hgen (p ^ (n - m)) hd a

end TowerFiltration

/-! ### Section 2: Concrete Dihedral, Unipotent `ZMod 9`, and Sharpness Witnesses -/

section ConcreteWitnesses

/-- `DihedralGroup 3` (isomorphic to `S_3`, of order `6`) is genuinely non-abelian. -/
theorem not_isMulCommutative_dihedralThree : ¬ IsMulCommutative (DihedralGroup 3) :=
  DihedralGroup.not_commutative (by decide) (by decide)

/-- Explicit group isomorphism
`DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3 ≃* Multiplicative (ZMod 2)` induced by
`TauCeti.dihedralReflectionParity 3`. -/
noncomputable def dihedralThreeQuotientEquiv :
    DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3 ≃* Multiplicative (ZMod 2) := by
  refine MulEquiv.ofBijective
    (QuotientGroup.lift (TauCeti.dihedralRotations 3) (TauCeti.dihedralReflectionParity 3)
      fun g hg ↦ ?_)
    ⟨?_, ?_⟩
  · obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.1 hg
    exact TauCeti.dihedralReflectionParity_r i
  · rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H g =>
      cases g with
      | r i =>
        exact (QuotientGroup.eq_one_iff _).2 (TauCeti.r_mem_dihedralRotations i)
      | sr i =>
        change TauCeti.dihedralReflectionParity 3 (DihedralGroup.sr i) = 1 at hq
        rw [TauCeti.dihedralReflectionParity_sr] at hq
        exact absurd hq (by decide)
  · intro y
    obtain ⟨g, rfl⟩ := TauCeti.dihedralReflectionParity_surjective 3 y
    exact ⟨QuotientGroup.mk g, rfl⟩

private lemma natCard_dihedralThreeQuotient :
    Nat.card (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) = 2 := by
  rw [Nat.card_congr dihedralThreeQuotientEquiv.toEquiv, Nat.card_eq_fintype_card]
  decide

private lemma mem_zpowers_dihedralThreeQuotient_sr0
    (q : DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) :
    q ∈ Subgroup.zpowers (QuotientGroup.mk (DihedralGroup.sr 0)) := by
  obtain ⟨k, hk⟩ := Multiplicative.mem_zpowers_ofAdd_one (dihedralThreeQuotientEquiv q)
  refine ⟨k, dihedralThreeQuotientEquiv.injective ?_⟩
  rw [map_zpow]
  have hsr : dihedralThreeQuotientEquiv (QuotientGroup.mk (DihedralGroup.sr 0)) =
      Multiplicative.ofAdd 1 := TauCeti.dihedralReflectionParity_sr 0
  rw [hsr]
  exact hk

/-- Sign character `DihedralGroup 3 →* (ZMod 3)ˣ` sending rotations to `1` and reflections to
`-1`. -/
def dihedralSignUnitsHom : DihedralGroup 3 →* (ZMod 3)ˣ where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => -1
  map_one' := rfl
  map_mul' x y := by
    revert x y
    decide

/-- `1`-dimensional nontrivial sign representation `𝔽_3(ε)` of `DihedralGroup 3` over `ZMod 3`. -/
def dihedralSignRep : Rep (ZMod 3) (DihedralGroup 3) :=
  Rep.of
    { toFun := fun g ↦
        ((dihedralSignUnitsHom g : (ZMod 3)ˣ) : ZMod 3) •
          (1 : Module.End (ZMod 3) (ZMod 3))
      map_one' := one_smul (ZMod 3) (1 : Module.End (ZMod 3) (ZMod 3))
      map_mul' := fun g h ↦ by
        rw [map_mul, Units.val_mul, mul_smul, smul_mul_assoc, one_mul] }

/-- Tame dihedral witness (`k = ZMod 3`, `Invertible (2 : ZMod 3)`): all positive-degree quotient
cohomology groups `H^{q+1}(D_3 ⧸ C_3, 𝔽_3(ε)^{C_3})` vanish. -/
theorem isZero_dihedralSignRep_quotient_succ (q : ℕ) :
    IsZero (groupCohomology
      (dihedralSignRep.quotientToInvariants (TauCeti.dihedralRotations 3)) (q + 1)) := by
  classical
  have hcard : Fintype.card (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_dihedralThreeQuotient
  have hinv : Invertible (Fintype.card (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) : ZMod 3) :=
    { invOf := 2
      invOf_mul_self := by
        rw [hcard]
        decide
      mul_invOf_self := by
        rw [hcard]
        decide }
  exact isZero_quotientToInvariants_succ dihedralSignRep (TauCeti.dihedralRotations 3) q

/-- Tame dihedral witness (`k = ZMod 3`): `tameRestrictionH1Equiv` identifies
`H¹(D_3, 𝔽_3(ε))` with `H¹(C_3, 𝔽_3(ε))^{C_2}`, which has exact cardinality `3`. -/
theorem natCard_h1_dihedralSignRep_eq_three :
    Nat.card (groupCohomology dihedralSignRep 1) = 3 := by
  classical
  let S := TauCeti.dihedralRotations 3
  have hcardQ : Fintype.card (DihedralGroup 3 ⧸ S) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_dihedralThreeQuotient
  have hinv : Invertible (Fintype.card (DihedralGroup 3 ⧸ S) : ZMod 3) :=
    { invOf := 2
      invOf_mul_self := by
        rw [hcardQ]
        decide
      mul_invOf_self := by
        rw [hcardQ]
        decide }
  have hcard_inv :
      Nat.card (groupCohomology dihedralSignRep 1) =
        Nat.card (h1QuotientRep dihedralSignRep S).ρ.invariants :=
    Nat.card_congr (tameRestrictionH1Equiv dihedralSignRep S).toEquiv
  have htriv_S (s : S) (x : Rep.res S.subtype dihedralSignRep) :
      (Rep.res S.subtype dihedralSignRep).ρ s x = x := by
    obtain ⟨i, hi⟩ := TauCeti.mem_dihedralRotations_iff.1 s.2
    change ((dihedralSignUnitsHom (s : DihedralGroup 3) : (ZMod 3)ˣ) : ZMod 3) • x = x
    rw [hi]
    exact one_smul (ZMod 3) x
  have hinv_top : (h1QuotientRep dihedralSignRep S).ρ.invariants = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine (Representation.mem_invariants_iff_of_forall_mem_zpowers
      (h1QuotientRep dihedralSignRep S).ρ
      (QuotientGroup.mk (DihedralGroup.sr 0))
      mem_zpowers_dihedralThreeQuotient_sr0 y).2 ?_
    induction y using groupCohomology.H1_induction_on (A := Rep.res S.subtype dihedralSignRep) with
    | h c =>
      change (groupCohomology.map
          (MulAut.conjNormal (H := S) (DihedralGroup.sr 0 : DihedralGroup 3)⁻¹).toMonoidHom
          (conjResHom dihedralSignRep S (DihedralGroup.sr 0)) 1)
          (groupCohomology.H1π (Rep.res S.subtype dihedralSignRep) c) =
        groupCohomology.H1π (Rep.res S.subtype dihedralSignRep) c
      rw [groupCohomology.H1π_comp_map_apply]
      congr 1
      ext s
      have hc := (groupCohomology.mem_cocycles₁_iff c).1 c.2
      have hconj_s :
          MulAut.conjNormal (H := S) (DihedralGroup.sr 0 : DihedralGroup 3)⁻¹ s = s⁻¹ := by
        rw [DihedralGroup.inv_sr]
        exact TauCeti.conjNormal_eq_inv_of_notMem_dihedralRotations
          (TauCeti.sr_notMem_dihedralRotations 0) s
      have hinv_c : c s⁻¹ = -c s := by
        have h1 := hc s s⁻¹
        rw [mul_inv_cancel, groupCohomology.cocycles₁_map_one, htriv_S s (c s⁻¹)] at h1
        exact add_eq_zero_iff_eq_neg.1 h1.symm
      change dihedralSignRep.ρ (DihedralGroup.sr 0)
        (c (MulAut.conjNormal (H := S) (DihedralGroup.sr 0 : DihedralGroup 3)⁻¹ s)) = c s
      rw [hconj_s, hinv_c]
      change (-1 : ZMod 3) • (-c s) = c s
      rw [smul_neg, neg_one_smul, neg_neg]
  rw [hcard_inv, hinv_top, Nat.card_congr Submodule.topEquiv.toEquiv]
  let gS : S := (TauCeti.dihedralRotationsMulEquiv 3).symm (Multiplicative.ofAdd 1)
  have hgS : ∀ x : S, x ∈ Subgroup.zpowers gS := by
    intro x
    obtain ⟨m, hm⟩ := Multiplicative.mem_zpowers_ofAdd_one (TauCeti.dihedralRotationsMulEquiv 3 x)
    refine ⟨m, (TauCeti.dihedralRotationsMulEquiv 3).injective ?_⟩
    rw [map_zpow, MulEquiv.apply_symm_apply]
    exact hm
  have hcycS : IsCyclic S := TauCeti.isCyclic_dihedralRotations 3
  let B := Rep.res S.subtype dihedralSignRep
  have hker_norm : LinearMap.ker B.ρ.norm = ⊤ := by
    rw [LinearMap.ker_eq_top]
    refine LinearMap.ext fun x ↦ ?_
    rw [Representation.norm, LinearMap.sum_apply, LinearMap.zero_apply]
    have hsum : ∑ s : S, B.ρ s x = ∑ _s : S, x :=
      Finset.sum_congr rfl fun s _ ↦ htriv_S s x
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      TauCeti.card_dihedralRotations 3, ← Nat.cast_smul_eq_nsmul (ZMod 3) 3 x]
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [h3, zero_smul]
  have hrange_sub : LinearMap.range (B.ρ gS - LinearMap.id) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.sub_apply, LinearMap.id_apply, htriv_S gS x, sub_self]
  let π₁ := (Rep.FiniteCyclicGroup.groupCohomologyπOdd B gS hgS 1 odd_one).hom
  have hsurj : Function.Surjective π₁ :=
    Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective B gS hgS 1 odd_one
  have hinj : Function.Injective π₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem := (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff B gS hgS 1 odd_one x).1 hx
    change x.1 ∈ LinearMap.range (B.ρ gS - LinearMap.id) at hmem
    rw [hrange_sub, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hcard_ker : Nat.card (LinearMap.ker B.ρ.norm) = 3 := by
    rw [hker_norm, Nat.card_congr Submodule.topEquiv.toEquiv]
    exact (show Nat.card B = Nat.card (ZMod 3) from rfl).trans (Nat.card_zmod 3)
  exact (Nat.card_congr (Equiv.ofBijective π₁ ⟨hinj, hsurj⟩)).symm.trans hcard_ker

/-- `1`-dimensional trivial representation of `DihedralGroup 3` over `ZMod 2` (wild quotient). -/
noncomputable def dihedralTrivialRepF2 : Rep (ZMod 2) (DihedralGroup 3) :=
  Rep.trivial (ZMod 2) (DihedralGroup 3) (ZMod 2)

/-- Over `ZMod 2`, the order-`3` rotation subgroup `S` has invertible order (`3 = 1` in `ZMod 2`),
so `H^{i+1}(S, 𝔽_2) = 0` for all `i : ℕ`. -/
theorem isZero_res_dihedralTrivialRepF2_succ (i : ℕ) :
    IsZero (groupCohomology
      (Rep.res (TauCeti.dihedralRotations 3).subtype dihedralTrivialRepF2) (i + 1)) := by
  have hunit : IsUnit (Nat.card (TauCeti.dihedralRotations 3) : ZMod 2) := by
    rw [TauCeti.card_dihedralRotations 3]
    exact ⟨1, by decide⟩
  have hsub := groupCohomology.subsingleton_of_isUnit_natCard
    (Rep.res (TauCeti.dihedralRotations 3).subtype dihedralTrivialRepF2) hunit i
  exact ModuleCat.isZero_of_subsingleton _

/-- Wild dihedral witness (`k = ZMod 2`): `cyclicQuotientH2FullEquiv` proves
`Nat.card H²(D_3, 𝔽_2) = 2`. -/
theorem natCard_h2_dihedralTrivialRepF2_eq_two :
    Nat.card (groupCohomology dihedralTrivialRepF2 2) = 2 := by
  classical
  let S := TauCeti.dihedralRotations 3
  let gQ : DihedralGroup 3 ⧸ S := QuotientGroup.mk (DihedralGroup.sr 0)
  have heq := (Nat.card_congr (cyclicQuotientH2FullEquiv dihedralTrivialRepF2 S gQ
    mem_zpowers_dihedralThreeQuotient_sr0
    (isZero_res_dihedralTrivialRepF2_succ 0)
    (isZero_res_dihedralTrivialRepF2_succ 1)).toEquiv).symm
  rw [heq]
  have hnorm_zero : (dihedralTrivialRepF2.quotientToInvariants S).ρ.norm = 0 := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [Representation.norm, LinearMap.sum_apply, LinearMap.zero_apply, Submodule.coe_sum,
      ZeroMemClass.coe_zero]
    have hterm (q : DihedralGroup 3 ⧸ S) :
        ((dihedralTrivialRepF2.quotientToInvariants S).ρ q x).1 = x.1 := by
      induction q using QuotientGroup.induction_on with
      | H _ => rfl
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_dihedralThreeQuotient,
      ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 x.1]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  have hnorm_bot : quotientNormSubmodule dihedralTrivialRepF2 S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    obtain ⟨y, rfl⟩ := (mem_quotientNormSubmodule_iff dihedralTrivialRepF2 S a).1 ha
    rw [hnorm_zero]
    rfl
  have hsub_bot :
      (quotientNormSubmodule dihedralTrivialRepF2 S).submoduleOf
        dihedralTrivialRepF2.ρ.invariants = ⊥ := by
    rw [hnorm_bot]
    ext z
    simp [Submodule.submoduleOf]
  have hinv_top : dihedralTrivialRepF2.ρ.invariants = ⊤ := by
    rw [eq_top_iff]
    intro x _ _
    rfl
  rw [hsub_bot, Nat.card_congr (Submodule.quotEquivOfEqBot _ rfl).toEquiv, hinv_top,
    Nat.card_congr Submodule.topEquiv.toEquiv]
  exact (show Nat.card dihedralTrivialRepF2 = Nat.card (ZMod 2) from rfl).trans (Nat.card_zmod 2)

/-- Wild dihedral witness (`k = ZMod 2`): Herbrand equality
`natCard_h1_eq_normCoinvariants_of_finite` and `cyclicQuotientH2FullEquiv` prove
`Nat.card H¹(D_3, 𝔽_2) = 2`. -/
theorem natCard_h1_dihedralTrivialRepF2_eq_two :
    Nat.card (groupCohomology dihedralTrivialRepF2 1) = 2 := by
  classical
  let S := TauCeti.dihedralRotations 3
  have hcyc : IsCyclic (DihedralGroup 3 ⧸ S) :=
    ⟨QuotientGroup.mk (DihedralGroup.sr 0),
      fun q ↦ Subgroup.mem_zpowers_iff.1 (mem_zpowers_dihedralThreeQuotient_sr0 q)⟩
  have hfin : Finite (dihedralTrivialRepF2.quotientToInvariants S) := by
    change Finite (Representation.invariants (dihedralTrivialRepF2.ρ.comp S.subtype))
    have hA : Finite dihedralTrivialRepF2 := inferInstanceAs (Finite (ZMod 2))
    exact Subtype.finite
  rw [natCard_h1_eq_normCoinvariants_of_finite dihedralTrivialRepF2 S
    (isZero_res_dihedralTrivialRepF2_succ 0)]
  have heq := Nat.card_congr (cyclicQuotientH2FullEquiv dihedralTrivialRepF2 S
    (QuotientGroup.mk (DihedralGroup.sr 0)) mem_zpowers_dihedralThreeQuotient_sr0
    (isZero_res_dihedralTrivialRepF2_succ 0)
    (isZero_res_dihedralTrivialRepF2_succ 1)).toEquiv
  exact heq.trans natCard_h2_dihedralTrivialRepF2_eq_two

/-- Concrete Herbrand witness on `DihedralGroup 3`: the finite quotient module `𝔽_2^{C_3}` over
`D_3 ⧸ C_3 ≃ C_2` satisfies `|H²(D_3 ⧸ C_3, 𝔽_2^{C_3})| = |H¹(D_3 ⧸ C_3, 𝔽_2^{C_3})|`. -/
theorem natCard_h2_eq_h1_dihedralTrivialRepF2_quotient :
    Nat.card (groupCohomology
      (dihedralTrivialRepF2.quotientToInvariants (TauCeti.dihedralRotations 3)) 2) =
      Nat.card (groupCohomology
        (dihedralTrivialRepF2.quotientToInvariants (TauCeti.dihedralRotations 3)) 1) := by
  let S := TauCeti.dihedralRotations 3
  have hcyc : IsCyclic (DihedralGroup 3 ⧸ S) :=
    ⟨QuotientGroup.mk (DihedralGroup.sr 0),
      fun q ↦ Subgroup.mem_zpowers_iff.1 (mem_zpowers_dihedralThreeQuotient_sr0 q)⟩
  have hfin : Finite (dihedralTrivialRepF2.quotientToInvariants S) := by
    change Finite (Representation.invariants (dihedralTrivialRepF2.ρ.comp S.subtype))
    have hA : Finite dihedralTrivialRepF2 := inferInstanceAs (Finite (ZMod 2))
    exact Subtype.finite
  exact natCard_h2_quotient_eq_h1_quotient_of_finite dihedralTrivialRepF2 S

/-- Mod-`3` reduction homomorphism `Multiplicative (ZMod 9) →* Multiplicative (ZMod 3)`. -/
def zmodNineToThreeHom : Multiplicative (ZMod 9) →* Multiplicative (ZMod 3) where
  toFun x := Multiplicative.ofAdd
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (Multiplicative.toAdd x))
  map_one' := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (ZMod.castHom _ (ZMod 3) (x.toAdd + y.toAdd)) = _
    rw [map_add, ofAdd_add]

/-- Surjectivity of `zmodNineToThreeHom`. -/
theorem zmodNineToThreeHom_surjective : Function.Surjective zmodNineToThreeHom := by
  intro y
  refine ⟨Multiplicative.ofAdd (y.toAdd.val : ZMod 9), ?_⟩
  change Multiplicative.ofAdd (ZMod.castHom _ (ZMod 3) (y.toAdd.val : ZMod 9)) = y
  rw [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Normal subgroup `S ≤ Multiplicative (ZMod 9)` of order `3`, defined as
`zmodNineToThreeHom.ker`. -/
def zmodNineOrderThreeSubgroup : Subgroup (Multiplicative (ZMod 9)) :=
  zmodNineToThreeHom.ker

/-- `2 × 2` unipotent shear matrix `![![1, c], ![0, 1]]` over `ZMod 3`. -/
def unipotentShearMat (c : ZMod 3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  ![![1, c], ![0, 1]]

private lemma unipotentShearMat_zero : unipotentShearMat 0 = 1 := by
  decide

private lemma unipotentShearMat_add (a b : ZMod 3) :
    unipotentShearMat (a + b) = unipotentShearMat a * unipotentShearMat b := by
  revert a b
  decide

/-- `2 × 2` unipotent shear representation of `Multiplicative (ZMod 9)` on `Fin 2 → ZMod 3` over
`ZMod 3`, sending `ofAdd k` to `Matrix.mulVecLin ![![1, k mod 3], ![0, 1]]`. -/
def unipotentShearZMod9Rep : Rep (ZMod 3) (Multiplicative (ZMod 9)) :=
  Rep.of
    { toFun := fun g ↦
        Matrix.mulVecLin
          (unipotentShearMat (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) g.toAdd))
      map_one' := by
        change Matrix.mulVecLin (unipotentShearMat 0) = 1
        rw [unipotentShearMat_zero, Matrix.mulVecLin_one]
        rfl
      map_mul' := fun x y ↦ by
        change Matrix.mulVecLin
          (unipotentShearMat (ZMod.castHom _ (ZMod 3) (x.toAdd + y.toAdd))) = _
        rw [map_add, unipotentShearMat_add, Module.End.mul_eq_comp, Matrix.mulVecLin_mul] }

/-- The unipotent representation `unipotentShearZMod9Rep` acts nontrivially (`A^G ≠ ⊤`). -/
theorem unipotentShearZMod9Rep_nontrivial_invariants :
    unipotentShearZMod9Rep.ρ.invariants ≠ ⊤ := by
  intro htop
  let w : unipotentShearZMod9Rep := (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3)
  have hmem : w ∈ unipotentShearZMod9Rep.ρ.invariants := by
    rw [htop]
    trivial
  have hfix : (Matrix.mulVecLin (unipotentShearMat 1) (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3)) 0 =
      (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) 0 :=
    congrFun (hmem (Multiplicative.ofAdd 1)) 0
  revert hfix
  decide

private def secondCoordProj : unipotentShearZMod9Rep →ₗ[ZMod 3] ZMod 3 where
  toFun v := (v : Fin 2 → ZMod 3) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def firstAxisSubmodule : Submodule (ZMod 3) unipotentShearZMod9Rep :=
  LinearMap.ker secondCoordProj

private lemma mem_firstAxisSubmodule_iff (v : unipotentShearZMod9Rep) :
    v ∈ firstAxisSubmodule ↔ (v : Fin 2 → ZMod 3) 1 = 0 :=
  Iff.rfl

private lemma ker_sub_unipotentShearZMod9Rep_eq_firstAxis :
    LinearMap.ker (unipotentShearZMod9Rep.ρ (Multiplicative.ofAdd 1) - LinearMap.id) =
      firstAxisSubmodule := by
  ext v
  rw [LinearMap.mem_ker, mem_firstAxisSubmodule_iff]
  exact (by decide : ∀ vf : Fin 2 → ZMod 3,
    Matrix.mulVecLin (unipotentShearMat 1) vf - vf = 0 ↔ vf 1 = 0) v

private lemma range_sub_unipotentShearZMod9Rep_eq_firstAxis :
    LinearMap.range (unipotentShearZMod9Rep.ρ (Multiplicative.ofAdd 1) - LinearMap.id) =
      firstAxisSubmodule := by
  ext v
  rw [LinearMap.mem_range, mem_firstAxisSubmodule_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact (by decide : ∀ wf vf : Fin 2 → ZMod 3,
      Matrix.mulVecLin (unipotentShearMat 1) wf - wf = vf → vf 1 = 0) w v hw
  · intro hv1
    refine ⟨((![0, (v : Fin 2 → ZMod 3) 0] : Fin 2 → ZMod 3) : unipotentShearZMod9Rep), ?_⟩
    exact (by decide : ∀ vf : Fin 2 → ZMod 3, vf 1 = 0 →
      Matrix.mulVecLin (unipotentShearMat 1) ![0, vf 0] - ![0, vf 0] = vf) v hv1

private lemma norm_unipotentShearZMod9Rep_eq_zero :
    unipotentShearZMod9Rep.ρ.norm = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  rw [Representation.norm, LinearMap.sum_apply, LinearMap.zero_apply]
  exact (by decide : ∀ vf : Fin 2 → ZMod 3,
    (∑ g : Multiplicative (ZMod 9),
      Matrix.mulVecLin (unipotentShearMat (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) g.toAdd))
        vf) = 0) v

private noncomputable def secondCoordEquivQuotFirstAxis :
    (unipotentShearZMod9Rep ⧸ firstAxisSubmodule) ≃ₗ[ZMod 3] ZMod 3 :=
  secondCoordProj.quotKerEquivOfSurjective
    (fun c ↦ ⟨((![0, c] : Fin 2 → ZMod 3) : unipotentShearZMod9Rep), rfl⟩)

private lemma natCard_firstAxisSubmodule : Nat.card firstAxisSubmodule = 3 := by
  let vec0 (c : ZMod 3) : unipotentShearZMod9Rep := (![c, 0] : Fin 2 → ZMod 3)
  let e : ZMod 3 ≃ₗ[ZMod 3] firstAxisSubmodule :=
    { toFun := fun c ↦ ⟨vec0 c, (mem_firstAxisSubmodule_iff _).2 rfl⟩
      map_add' := fun a b ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i
        · rfl
        · exact (add_zero (0 : ZMod 3)).symm
      map_smul' := fun r a ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i
        · rfl
        · exact (mul_zero r).symm
      invFun := fun v ↦ (v.1 : Fin 2 → ZMod 3) 0
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i
        · rfl
        · exact ((mem_firstAxisSubmodule_iff v.1).1 v.2).symm }
  exact (Nat.card_congr e.toEquiv).symm.trans (Nat.card_zmod 3)

/-- Unipotent `ZMod 9` witness: `Nat.card H¹(Multiplicative (ZMod 9), A) = 3`. -/
theorem natCard_h1_unipotentShearZMod9Rep_eq_three :
    Nat.card (groupCohomology unipotentShearZMod9Rep 1) = 3 := by
  let γ : Multiplicative (ZMod 9) := Multiplicative.ofAdd 1
  have hγ := Multiplicative.mem_zpowers_ofAdd_one (N := 9)
  let π₁ : LinearMap.ker unipotentShearZMod9Rep.ρ.norm →ₗ[ZMod 3]
      groupCohomology unipotentShearZMod9Rep 1 :=
    (Rep.FiniteCyclicGroup.groupCohomologyπOdd
      unipotentShearZMod9Rep γ hγ 1 odd_one).hom
  have hsurj : Function.Surjective π₁ :=
    Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective unipotentShearZMod9Rep γ hγ 1 odd_one
  have hker_norm : LinearMap.ker unipotentShearZMod9Rep.ρ.norm = ⊤ := by
    rw [norm_unipotentShearZMod9Rep_eq_zero, LinearMap.ker_zero]
  let eTop : unipotentShearZMod9Rep ≃ₗ[ZMod 3] LinearMap.ker unipotentShearZMod9Rep.ρ.norm :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hker_norm.symm)
  have hsub :
      Submodule.map (eTop : unipotentShearZMod9Rep →ₗ[ZMod 3] _) firstAxisSubmodule =
        LinearMap.ker π₁ := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker]
      refine (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
        unipotentShearZMod9Rep γ hγ 1 odd_one (eTop v)).2 ?_
      change v ∈ LinearMap.range (unipotentShearZMod9Rep.ρ γ - LinearMap.id)
      rwa [range_sub_unipotentShearZMod9Rep_eq_firstAxis]
    · intro hz
      rw [LinearMap.mem_ker] at hz
      have hmem := (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
        unipotentShearZMod9Rep γ hγ 1 odd_one z).1 hz
      change z.1 ∈ LinearMap.range (unipotentShearZMod9Rep.ρ γ - LinearMap.id) at hmem
      rw [range_sub_unipotentShearZMod9Rep_eq_firstAxis] at hmem
      exact ⟨z.1, hmem, Subtype.ext rfl⟩
  let eqv := (Submodule.Quotient.equiv _ _ eTop hsub).trans (π₁.quotKerEquivOfSurjective hsurj)
  exact (Nat.card_congr eqv.toEquiv).symm.trans
    ((Nat.card_congr secondCoordEquivQuotFirstAxis.toEquiv).trans (Nat.card_zmod 3))

/-- Unipotent `ZMod 9` witness: `Nat.card H²(Multiplicative (ZMod 9), A) = 3`. -/
theorem natCard_h2_unipotentShearZMod9Rep_eq_three :
    Nat.card (groupCohomology unipotentShearZMod9Rep 2) = 3 := by
  let γ : Multiplicative (ZMod 9) := Multiplicative.ofAdd 1
  have hγ := Multiplicative.mem_zpowers_ofAdd_one (N := 9)
  let π₂ := (Rep.FiniteCyclicGroup.groupCohomologyπEven
    unipotentShearZMod9Rep γ hγ 2 even_two).hom
  have hsurj : Function.Surjective π₂ :=
    Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective unipotentShearZMod9Rep γ hγ 2 even_two
  have hinj : Function.Injective π₂ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem := (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff
      unipotentShearZMod9Rep γ hγ 2 even_two x).1 hx
    change x.1 ∈ LinearMap.range unipotentShearZMod9Rep.ρ.norm at hmem
    rw [norm_unipotentShearZMod9Rep_eq_zero, LinearMap.range_zero, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hker_eq :
      LinearMap.ker
        (Rep.applyAsHom unipotentShearZMod9Rep γ - 𝟙 unipotentShearZMod9Rep).hom.toLinearMap =
        firstAxisSubmodule := by
    simpa [Rep.sub_hom, Rep.applyAsHom] using ker_sub_unipotentShearZMod9Rep_eq_firstAxis
  exact (Nat.card_congr (Equiv.ofBijective π₂ ⟨hinj, hsurj⟩)).symm.trans
    ((Nat.card_congr (LinearEquiv.ofEq _ _ hker_eq).toEquiv).trans natCard_firstAxisSubmodule)

private noncomputable def zmodNineQuotientEquiv :
    (Multiplicative (ZMod 9) ⧸ zmodNineOrderThreeSubgroup) ≃* Multiplicative (ZMod 3) :=
  QuotientGroup.quotientKerEquivOfSurjective zmodNineToThreeHom zmodNineToThreeHom_surjective

private lemma mem_zpowers_zmodNineQuotient_gen
    (q : Multiplicative (ZMod 9) ⧸ zmodNineOrderThreeSubgroup) :
    q ∈ Subgroup.zpowers (QuotientGroup.mk (Multiplicative.ofAdd 1)) := by
  obtain ⟨m, hm⟩ := Multiplicative.mem_zpowers_ofAdd_one (zmodNineQuotientEquiv q)
  refine ⟨m, zmodNineQuotientEquiv.injective ?_⟩
  rw [map_zpow]
  have hgen : zmodNineQuotientEquiv (QuotientGroup.mk (Multiplicative.ofAdd 1)) =
      Multiplicative.ofAdd 1 := rfl
  rw [hgen]
  exact hm

/-- Unipotent `ZMod 9` witness: `Nat.card H²(G ⧸ S, A^S) = 3`. -/
theorem natCard_h2_quotient_unipotentShearZMod9Rep_eq_three :
    Nat.card (groupCohomology
      (unipotentShearZMod9Rep.quotientToInvariants zmodNineOrderThreeSubgroup) 2) = 3 := by
  classical
  let S := zmodNineOrderThreeSubgroup
  have hcyc : IsCyclic (Multiplicative (ZMod 9) ⧸ S) :=
    ⟨QuotientGroup.mk (Multiplicative.ofAdd 1),
      fun q ↦ Subgroup.mem_zpowers_iff.1 (mem_zpowers_zmodNineQuotient_gen q)⟩
  rw [natCard_h2_quotient_eq_normCoinvariants unipotentShearZMod9Rep S]
  have hnorm_zero : (unipotentShearZMod9Rep.quotientToInvariants S).ρ.norm = 0 := by
    let QRep := unipotentShearZMod9Rep.quotientToInvariants S
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [Representation.norm, LinearMap.sum_apply, LinearMap.zero_apply, Submodule.coe_sum,
      ZeroMemClass.coe_zero]
    have hsum :
        (∑ q : Multiplicative (ZMod 9) ⧸ S, ((QRep.ρ q x).1 : Fin 2 → ZMod 3)) =
          ∑ c : Multiplicative (ZMod 3),
            Matrix.mulVecLin (unipotentShearMat c.toAdd) (x.1 : Fin 2 → ZMod 3) := by
      refine (Equiv.sum_comp zmodNineQuotientEquiv.toEquiv.symm
        (fun q ↦ ((QRep.ρ q x).1 : Fin 2 → ZMod 3))).symm.trans ?_
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      obtain ⟨g, rfl⟩ := zmodNineToThreeHom_surjective c
      have hsymm : zmodNineQuotientEquiv.toEquiv.symm (zmodNineToThreeHom g) =
          QuotientGroup.mk g :=
        zmodNineQuotientEquiv.symm_apply_apply (QuotientGroup.mk g)
      rw [hsymm]
      rfl
    rw [hsum]
    exact (by decide : ∀ vf : Fin 2 → ZMod 3,
      (∑ c : Multiplicative (ZMod 3), Matrix.mulVecLin (unipotentShearMat c.toAdd) vf) = 0) x.1
  have hnorm_bot : quotientNormSubmodule unipotentShearZMod9Rep S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    obtain ⟨y, rfl⟩ := (mem_quotientNormSubmodule_iff unipotentShearZMod9Rep S a).1 ha
    rw [hnorm_zero]
    rfl
  have hsub_bot :
      (quotientNormSubmodule unipotentShearZMod9Rep S).submoduleOf
        unipotentShearZMod9Rep.ρ.invariants = ⊥ := by
    rw [hnorm_bot]
    ext z
    simp [Submodule.submoduleOf]
  have hinv_eq : unipotentShearZMod9Rep.ρ.invariants = firstAxisSubmodule := by
    rw [Rep.FiniteCyclicGroup.invariants_eq_ker_apply_sub unipotentShearZMod9Rep
      (Multiplicative.ofAdd 1) (Multiplicative.mem_zpowers_ofAdd_one (N := 9))]
    exact ker_sub_unipotentShearZMod9Rep_eq_firstAxis
  rw [hsub_bot, Nat.card_congr (Submodule.quotEquivOfEqBot _ rfl).toEquiv, hinv_eq]
  exact natCard_firstAxisSubmodule

/-- Unipotent `ZMod 9` witness: `Nat.card H¹(G ⧸ S, A^S) = 3`, deduced via finite-module Herbrand
equality `natCard_h2_quotient_eq_h1_quotient_of_finite` from
`natCard_h2_quotient_unipotentShearZMod9Rep_eq_three`. -/
theorem natCard_h1_quotient_unipotentShearZMod9Rep_eq_three :
    Nat.card (groupCohomology
      (unipotentShearZMod9Rep.quotientToInvariants zmodNineOrderThreeSubgroup) 1) = 3 := by
  let S := zmodNineOrderThreeSubgroup
  have hcyc : IsCyclic (Multiplicative (ZMod 9) ⧸ S) :=
    ⟨QuotientGroup.mk (Multiplicative.ofAdd 1),
      fun q ↦ Subgroup.mem_zpowers_iff.1 (mem_zpowers_zmodNineQuotient_gen q)⟩
  have hfin : Finite (unipotentShearZMod9Rep.quotientToInvariants S) := by
    change Finite (Representation.invariants (unipotentShearZMod9Rep.ρ.comp S.subtype))
    have hA : Finite unipotentShearZMod9Rep := inferInstanceAs (Finite (Fin 2 → ZMod 3))
    exact Subtype.finite
  rw [← natCard_h2_quotient_eq_h1_quotient_of_finite unipotentShearZMod9Rep S]
  exact natCard_h2_quotient_unipotentShearZMod9Rep_eq_three

/-- Sharpness witness part 1: degree-`2` inflation `H²(G ⧸ S, A^S) ⟶ H²(G, A)` vanishes
identically on the `3`-element cohomology module of `unipotentShearZMod9Rep`. -/
theorem HInfRes_two_f_eq_zero_unipotentShearZMod9Rep :
    (groupCohomology.HInfRes unipotentShearZMod9Rep zmodNineOrderThreeSubgroup 2).f = 0 := by
  classical
  let S := zmodNineOrderThreeSubgroup
  let γ : Multiplicative (ZMod 9) := Multiplicative.ofAdd 1
  let gQ : Multiplicative (ZMod 9) ⧸ S := QuotientGroup.mk γ
  have hcycQ : IsCyclic (Multiplicative (ZMod 9) ⧸ S) :=
    ⟨gQ, fun q ↦ Subgroup.mem_zpowers_iff.1 (mem_zpowers_zmodNineQuotient_gen q)⟩
  have hcardQ : Nat.card (Multiplicative (ZMod 9) ⧸ S) = 3 := by
    rw [Nat.card_congr zmodNineQuotientEquiv.toEquiv, Nat.card_eq_fintype_card]
    decide
  ext u
  obtain ⟨x, rfl⟩ := Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective
    (unipotentShearZMod9Rep.quotientToInvariants S) gQ mem_zpowers_zmodNineQuotient_gen 2 even_two u
  have hstep := Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two
    unipotentShearZMod9Rep γ (Multiplicative.mem_zpowers_ofAdd_one (N := 9))
    (QuotientGroup.mk' S) mem_zpowers_zmodNineQuotient_gen 1
    (by
      rw [pow_one]
      rfl)
    (Rep.ofHom (unipotentShearZMod9Rep.ρ.quotientToInvariants_lift S)) 3
    (by
      rw [hcardQ, one_mul, Nat.card_eq_fintype_card]
      decide)
    x 0
    (by
      change (0 : unipotentShearZMod9Rep) = (3 : ℕ) • x.1.1
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3) 3 x.1.1]
      have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
      rw [h3, zero_smul])
  exact hstep.trans (map_zero _)

/-- Sharpness witness part 2: omitting `H¹(S, A) = 0` allows degree-`2` inflation
`H²(G ⧸ S, A^S) ⟶ H²(G, A)` to fail injectivity (`¬ Mono`). -/
theorem not_mono_HInfRes_two_unipotentShearZMod9Rep :
    ¬ Mono (groupCohomology.HInfRes unipotentShearZMod9Rep zmodNineOrderThreeSubgroup 2).f ∧
      ¬ Function.Injective
        (groupCohomology.HInfRes unipotentShearZMod9Rep zmodNineOrderThreeSubgroup 2).f.hom := by
  have hnot_inj :
      ¬ Function.Injective
        (groupCohomology.HInfRes unipotentShearZMod9Rep zmodNineOrderThreeSubgroup 2).f.hom := by
    intro hinj
    have hcard_dom := natCard_h2_quotient_unipotentShearZMod9Rep_eq_three
    have hzero_hom :
        (groupCohomology.HInfRes unipotentShearZMod9Rep zmodNineOrderThreeSubgroup 2).f.hom = 0 :=
      congrArg ModuleCat.Hom.hom HInfRes_two_f_eq_zero_unipotentShearZMod9Rep
    have hsub : Subsingleton (groupCohomology
        (unipotentShearZMod9Rep.quotientToInvariants zmodNineOrderThreeSubgroup) 2) :=
      ⟨fun x y ↦ hinj (by rw [hzero_hom, LinearMap.zero_apply, LinearMap.zero_apply])⟩
    have hcard_one : Nat.card (groupCohomology
        (unipotentShearZMod9Rep.quotientToInvariants zmodNineOrderThreeSubgroup) 2) = 1 :=
      Nat.card_unique
    omega
  exact ⟨fun hmono ↦ hnot_inj ((ModuleCat.mono_iff_injective _).1 hmono), hnot_inj⟩

/-- Sharpness witness part 3: `H¹(S, A)` is nonzero on `unipotentShearZMod9Rep`. -/
theorem not_isZero_res_h1_unipotentShearZMod9Rep :
    ¬ IsZero (groupCohomology
      (Rep.res zmodNineOrderThreeSubgroup.subtype unipotentShearZMod9Rep) 1) :=
  fun hz ↦ not_mono_HInfRes_two_unipotentShearZMod9Rep.1
    (mono_and_exact_HInfRes_two unipotentShearZMod9Rep zmodNineOrderThreeSubgroup hz).1

end ConcreteWitnesses

end EtaleCohomology.TowerDescent
