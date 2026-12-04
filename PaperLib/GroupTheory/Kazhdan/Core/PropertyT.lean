module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
public import PaperLib.GroupTheory.AsymptoticRigidity.WallspaceHaagerup
public import PaperLib.GroupTheory.GeometricHyperbolic.PropertyTRigidity
public import PaperLib.GroupTheory.KazhdanConstant.Basic
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner
public import TauCeti.GroupTheory.PropertyT.KazhdanPair
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Kazhdan's Property (T), Serre's Property (FH), and Żuk's Spectral Criterion

This module develops the core theory of Kazhdan's Property `(T)` for discrete groups on canonical
`TauCeti` and `PaperLib` unitary representation carriers, establishing permanence properties,
Kazhdan's finite generation and finite abelianization theorems, amenable rigidity, the
Delorme–Guichardet `(T) ⟹ (FH)` fixed-point theorem, and the Garland–Żuk link spectral-gap
criterion `λ₁ > 1/2 ⟹ (T)`.

All results are proved completely under standard Lean axioms without external axioms or `sorry`.

## Main definitions and results

* `PaperLib.GroupTheory.KazhdanPropertyT.IsKazhdanPair`: Kazhdan pairs `(Q, ε)` with `ε > 0`.
* `PaperLib.GroupTheory.KazhdanPropertyT.HasKazhdanPropertyT`: Kazhdan's Property `(T)` for
  discrete groups.
* `PaperLib.GroupTheory.KazhdanPropertyT.hasKazhdanPropertyT_of_extension`: permanence under group
  extensions `1 → N → G → G ⧸ N → 1`.
* `PaperLib.GroupTheory.KazhdanPropertyT.hasKazhdanPropertyT_iff_of_finiteIndex`: permanence under
  passing to finite-index subgroups and finite-index overgroups.
* `PaperLib.GroupTheory.KazhdanPropertyT.kazhdanPropertyT_implies_finitelyGenerated`: every
  discrete group with Property `(T)` is finitely generated.
* `PaperLib.GroupTheory.KazhdanPropertyT.kazhdanPropertyT_implies_finite_abelianization`: every
  discrete group with Property `(T)` has finite abelianization.
* `PaperLib.GroupTheory.KazhdanPropertyT.propertyT_amenable_iff_finite`: a discrete group is both
  amenable and has Property `(T)` if and only if it is finite.
* `PaperLib.GroupTheory.KazhdanPropertyT.delormeGuichardet_oneCocycle_fixedPoint`: every
  orthogonal `1`-cocycle of a Property `(T)` group has a fixed point and bounded image.
* `PaperLib.GroupTheory.KazhdanPropertyT.zuk_linkSpectralGap_implies_propertyT`: if the link graph
  of a finite symmetric generating set `S` has normalized Laplacian spectral gap `λ > 1/2`, then
  `(S, √(2 - 1 / λ))` is a Kazhdan pair and `G` has Property `(T)`.
* `PaperLib.GroupTheory.KazhdanPropertyT.zuk_witness_zmod4`: concrete non-vacuity verification of
  Żuk's criterion on `Multiplicative (ZMod 4)` with generating set `{1, 2, 3}` and `λ = 3/2`.
-/

public section

namespace PaperLib.GroupTheory.KazhdanPropertyT

open ContRepresentation
open scoped InnerProductSpace

universe u v

/-! ### Section 1: Kazhdan Pairs and Property `(T)` -/

/-- A pair `(Q, ε)` consisting of a finite subset `Q ⊆ G` and a positive real number `ε > 0`
is a **Kazhdan pair** for a discrete group `G` if every unitary representation of `G` on a
complex Hilbert space in universe `u` admitting a `(Q, ε)`-almost-invariant unit vector has a
nonzero `G`-invariant vector. -/
def IsKazhdanPair (G : Type u) [Group G] (Q : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧ (⊤ : Subgroup G).IsKazhdanPair.{u} Q ε

/-- Definitional unfolding of `IsKazhdanPair`. -/
theorem isKazhdanPair_def (G : Type u) [Group G] (Q : Finset G) (ε : ℝ) :
    IsKazhdanPair G Q ε = (0 < ε ∧ (⊤ : Subgroup G).IsKazhdanPair.{u} Q ε) := by rfl

/-- Unitary-representation characterization of `IsKazhdanPair`. -/
theorem isKazhdanPair_iff {G : Type u} [Group G] {Q : Finset G} {ε : ℝ} :
    IsKazhdanPair G Q ε ↔
      0 < ε ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (ρ : ContRepresentation ℂ G H), ρ.IsUnitary →
            (∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ q ∈ Q, ‖ρ q ξ - ξ‖ < ε) →
              ∃ v : H, v ≠ 0 ∧ v ∈ ρ.invariants := by
  simp only [isKazhdanPair_def, Subgroup.isKazhdanPair_def,
    ContRepresentation.invariants_restrict_top]

/-- A discrete group `G` has **Kazhdan's Property `(T)`** if every unitary representation of `G`
on a complex Hilbert space in universe `u` with almost-invariant vectors admits a nonzero
invariant vector. -/
def HasKazhdanPropertyT (G : Type u) [Group G] : Prop :=
  Group.HasPropertyT G

/-- Definitional unfolding of `HasKazhdanPropertyT`. -/
theorem hasKazhdanPropertyT_def (G : Type u) [Group G] :
    HasKazhdanPropertyT G = Group.HasPropertyT G := by rfl

/-- Equivalence of `HasKazhdanPropertyT` with `Group.HasPropertyT`. -/
@[simp, grind =]
theorem hasKazhdanPropertyT_iff {G : Type u} [Group G] :
    HasKazhdanPropertyT G ↔ Group.HasPropertyT G := by rfl

/-- Unitary-representation characterization of `HasKazhdanPropertyT`. -/
theorem hasKazhdanPropertyT_iff_almostInvariant {G : Type u} [Group G] :
    HasKazhdanPropertyT G ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : ContRepresentation ℂ G H), ρ.IsUnitary → ρ.HasAlmostInvariantVectors →
          ∃ v : H, v ≠ 0 ∧ v ∈ ρ.invariants := by
  simp only [hasKazhdanPropertyT_iff, Group.hasPropertyT_iff_relativePropertyT_top,
    Subgroup.relativePropertyT_def, ContRepresentation.invariants_restrict_top]

/-- Kazhdan-pair characterization of `HasKazhdanPropertyT`. -/
theorem hasKazhdanPropertyT_iff_exists_isKazhdanPair {G : Type u} [Group G] :
    HasKazhdanPropertyT G ↔ ∃ (Q : Finset G) (ε : ℝ), IsKazhdanPair G Q ε := by
  rw [hasKazhdanPropertyT_iff, Group.hasPropertyT_iff_exists_isKazhdanPair]
  rfl

/-- Existence of a Kazhdan pair implies Kazhdan's Property `(T)`. -/
theorem IsKazhdanPair.hasKazhdanPropertyT {G : Type u} [Group G] {Q : Finset G} {ε : ℝ}
    (h : IsKazhdanPair G Q ε) : HasKazhdanPropertyT G :=
  hasKazhdanPropertyT_iff_exists_isKazhdanPair.mpr ⟨Q, ε, h⟩

/-- Enlarging the finite set preserves being a Kazhdan pair. -/
theorem IsKazhdanPair.mono_finset {G : Type u} [Group G] {Q₁ Q₂ : Finset G} {ε : ℝ}
    (h : IsKazhdanPair G Q₁ ε) (hsub : Q₁ ⊆ Q₂) : IsKazhdanPair G Q₂ ε := by
  rw [isKazhdanPair_iff] at h ⊢
  refine ⟨h.1, fun H _ _ _ ρ hu ⟨ξ, hξ1, hξ2⟩ ↦
    h.2 H ρ hu ⟨ξ, hξ1, fun q hq ↦ hξ2 q (hsub hq)⟩⟩

/-- Shrinking the positive Kazhdan constant preserves being a Kazhdan pair. -/
theorem IsKazhdanPair.mono_eps {G : Type u} [Group G] {Q : Finset G} {ε₁ ε₂ : ℝ}
    (h : IsKazhdanPair G Q ε₂) (hpos : 0 < ε₁) (hle : ε₁ ≤ ε₂) : IsKazhdanPair G Q ε₁ := by
  rw [isKazhdanPair_iff] at h ⊢
  refine ⟨hpos, fun H _ _ _ ρ hu ⟨ξ, hξ1, hξ2⟩ ↦
    h.2 H ρ hu ⟨ξ, hξ1, fun q hq ↦ (hξ2 q hq).trans_le hle⟩⟩

/-- A Kazhdan pair constant bounds `Group.kazhdanConstant` from below on nontrivial groups. -/
theorem IsKazhdanPair.le_kazhdanConstant {G : Type u} [Group G] [Nontrivial G]
    {Q : Finset G} {ε : ℝ} (h : IsKazhdanPair G Q ε) :
    ε ≤ Group.kazhdanConstant G (Q : Set G) :=
  Group.kazhdanConstant_ge_of_isKazhdanPair h.2

/-- Any positive real number at most `Group.kazhdanConstant G Q` yields a Kazhdan pair. -/
theorem isKazhdanPair_of_le_kazhdanConstant {G : Type u} [Group G] {Q : Finset G} {ε : ℝ}
    (hpos : 0 < ε) (hle : ε ≤ Group.kazhdanConstant G (Q : Set G)) :
    IsKazhdanPair G Q ε :=
  ⟨hpos, Group.isKazhdanPair_of_le_kazhdanConstant hpos hle⟩

/-- Positivity characterization of `HasKazhdanPropertyT` via `Group.kazhdanConstant`. -/
theorem hasKazhdanPropertyT_iff_exists_kazhdanConstant_pos {G : Type u} [Group G] [Nontrivial G] :
    HasKazhdanPropertyT G ↔ ∃ Q : Finset G, 0 < Group.kazhdanConstant G (Q : Set G) :=
  Group.hasPropertyT_iff_exists_kazhdanConstant_pos

/-- Kazhdan's Property `(T)` is invariant under group isomorphisms across arbitrary universes. -/
theorem hasKazhdanPropertyT_congr {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') : HasKazhdanPropertyT G ↔ HasKazhdanPropertyT G' :=
  Group.hasPropertyT_congr e

/-! ### Section 2: Permanence Properties -/

/-- Every finite discrete group has Kazhdan's Property `(T)`. -/
theorem hasKazhdanPropertyT_of_finite (G : Type u) [Group G] [Finite G] :
    HasKazhdanPropertyT G :=
  Group.hasPropertyT_of_finite G

/-- For every finite group `G`, `(Finset.univ, 1)` is a Kazhdan pair. -/
theorem isKazhdanPair_univ_one (G : Type u) [Group G] [Fintype G] :
    IsKazhdanPair G Finset.univ 1 :=
  ⟨zero_lt_one, Subgroup.isKazhdanPair_top_univ_one⟩

/-- For every nontrivial finite group `G`, `(Finset.univ, √2)` is a Kazhdan pair. -/
theorem isKazhdanPair_univ_sqrt_two (G : Type u) [Group G] [Fintype G] [Nontrivial G] :
    IsKazhdanPair G Finset.univ (Real.sqrt 2) := by
  refine isKazhdanPair_of_le_kazhdanConstant (Real.sqrt_pos.mpr zero_lt_two) ?_
  simpa [Finset.coe_univ] using Group.sqrt_two_le_kazhdanConstant_univ G

/-- Kazhdan's Property `(T)` passes to surjective homomorphic images. -/
theorem HasKazhdanPropertyT.of_surjective {G : Type u} {G' : Type v} [Group G] [Group G']
    (hG : HasKazhdanPropertyT G) (φ : G →* G') (hφ : Function.Surjective φ) :
    HasKazhdanPropertyT G' :=
  Group.HasPropertyT.of_surjective hG φ hφ

/-- Kazhdan's Property `(T)` passes to quotients by normal subgroups. -/
theorem HasKazhdanPropertyT.quotient {G : Type u} [Group G] (hG : HasKazhdanPropertyT G)
    (N : Subgroup G) [N.Normal] : HasKazhdanPropertyT (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective

private lemma isClosed_invariants_aux {G : Type*} [Group G] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : ContRepresentation ℂ G H) :
    IsClosed (ρ.invariants : Set H) := by
  have heq : (ρ.invariants : Set H) = ⋂ g : G, {v : H | ρ g v = v} := by
    ext v
    simp [Set.mem_iInter, ContRepresentation.mem_invariants]
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_eq (ρ g).continuous continuous_id

/-- **Extension permanence for Kazhdan's Property `(T)`**: if `N` is a normal subgroup of `G`
such that both `N` and `G ⧸ N` have Property `(T)`, then `G` has Property `(T)`. -/
theorem hasKazhdanPropertyT_of_extension {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (hN : HasKazhdanPropertyT N) (hQ : HasKazhdanPropertyT (G ⧸ N)) :
    HasKazhdanPropertyT G := by
  classical
  rw [hasKazhdanPropertyT_iff_almostInvariant]
  intro H _ _ _ ρ hunit halm
  let ρN : ContRepresentation ℂ N H := ρ.restrict N.subtype
  have hunitN : ρN.IsUnitary := hunit.restrict N.subtype
  let W : Submodule ℂ H := ρN.invariants
  have hWclosed : IsClosed (W : Set H) := isClosed_invariants_aux ρN
  have : CompleteSpace W := hWclosed.completeSpace_coe
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  have : Wᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Wᗮ
  have hW_inv : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W := fun g v hv ↦
    ContRepresentation.apply_mem_invariants_restrict ρ N g v hv
  have hW_orth_inv : ∀ g : G, ∀ v ∈ Wᗮ, ρ g v ∈ Wᗮ := fun g _ hv ↦
    hunit.apply_mem_orthogonal hW_inv g hv
  -- Kazhdan pair for `N`
  obtain ⟨QN, εN, hεN, hKP_N⟩ := hasKazhdanPropertyT_iff_exists_isKazhdanPair.mp hN
  -- Orthogonal projection bound on `Wᗮ` using the Kazhdan pair of `N`
  have horth_bound : ∀ (v : H) (δ : ℝ), 0 < δ →
      (∀ n ∈ QN, ‖ρ (n : G) v - v‖ < δ) → ‖Wᗮ.orthogonalProjectionOnto v‖ < δ / εN := by
    intro v δ hδ hv
    set w : Wᗮ := Wᗮ.orthogonalProjectionOnto v
    by_cases hw : w = 0
    · simp only [hw, norm_zero]
      exact div_pos hδ hεN
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let ξ : Wᗮ := (‖w‖⁻¹ : ℂ) • w
      have hξ1 : ‖ξ‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
          inv_mul_cancel₀ hw_pos.ne']
      have hnot_lt : ¬ ∀ n ∈ QN, ‖hunitN.invariantsOrthogonal n ξ - ξ‖ < εN := by
        intro hlt
        obtain ⟨z, hz0, hzinv⟩ :=
          (isKazhdanPair_iff.mp ⟨hεN, hKP_N⟩).2 Wᗮ hunitN.invariantsOrthogonal
            hunitN.isUnitary_invariantsOrthogonal ⟨ξ, hξ1, hlt⟩
        rw [hunitN.invariants_invariantsOrthogonal] at hzinv
        exact hz0 hzinv
      push Not at hnot_lt
      obtain ⟨n, hnQ, hge⟩ := hnot_lt
      have hcomm : Wᗮ.starProjection (ρ (n : G) v - v) =
          ρ (n : G) (w : H) - (w : H) := by
        rw [map_sub, hunit.starProjection_apply_comm hW_orth_inv (n : G) v]
        simp [w, Submodule.coe_orthogonalProjectionOnto_apply]
      have hnorm_eq : ‖hunitN.invariantsOrthogonal n ξ - ξ‖ =
          ‖ρ (n : G) (w : H) - (w : H)‖ / ‖w‖ := by
        have hcoe : ((hunitN.invariantsOrthogonal n ξ - ξ : Wᗮ) : H) =
            (‖w‖⁻¹ : ℂ) • (ρ (n : G) (w : H) - (w : H)) := by
          simp only [Submodule.coe_sub, ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply,
            ξ, Submodule.coe_smul_of_tower, map_smul, smul_sub]
          rfl
        change ‖((hunitN.invariantsOrthogonal n ξ - ξ : Wᗮ) : H)‖ = _
        rw [hcoe, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hw_pos.le, div_eq_inv_mul]
      have hstep : εN * ‖w‖ ≤ ‖ρ (n : G) v - v‖ := by
        have h1 : εN * ‖w‖ ≤ ‖ρ (n : G) (w : H) - (w : H)‖ := by
          rwa [hnorm_eq, le_div_iff₀ hw_pos] at hge
        have h2 : ‖ρ (n : G) (w : H) - (w : H)‖ ≤ ‖ρ (n : G) v - v‖ := by
          rw [← hcomm]
          exact Submodule.norm_starProjection_apply_le Wᗮ (ρ (n : G) v - v)
        exact h1.trans h2
      have hlt_δ : εN * ‖w‖ < δ := hstep.trans_lt (hv n hnQ)
      rwa [lt_div_iff₀ hεN, mul_comm]
  -- Factored unitary representation of `G ⧸ N` on `W`
  let ρQ : ContRepresentation ℂ (G ⧸ N) W := ContRepresentation.quotientToInvariants ρ N
  have hunitQ : ρQ.IsUnitary := by
    rw [ContRepresentation.isUnitary_iff_norm_map]
    intro q w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change ‖((ρQ (g : G ⧸ N) w : W) : H)‖ = ‖(w : H)‖
    rw [ContRepresentation.coe_quotientToInvariants_mk_apply, hunit.norm_map]
  have halmQ : ρQ.HasAlmostInvariantVectors := by
    rw [ContRepresentation.hasAlmostInvariantVectors_def]
    intro F ε hε
    let F' : Finset G := F.image Quotient.out ∪ QN.image Subtype.val
    let δ : ℝ := min (ε / 2) (εN / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hεN)
    obtain ⟨v, hv1, hvF'⟩ := (ContRepresentation.hasAlmostInvariantVectors_def ρ).mp halm F' δ hδ
    have hvQN : ∀ n ∈ QN, ‖ρ (n : G) v - v‖ < δ := fun n hn ↦
      hvF' (n : G) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
    have horth_lt : ‖Wᗮ.orthogonalProjectionOnto v‖ < 1 / 2 := by
      have h1 := horth_bound v δ hδ hvQN
      have h2 : δ / εN ≤ (εN / 2) / εN := div_le_div_of_nonneg_right (min_le_right _ _) hεN.le
      have h3 : (εN / 2) / εN = 1 / 2 := by field_simp [hεN.ne']
      linarith
    have hsum : (W.orthogonalProjectionOnto v : H) + (Wᗮ.orthogonalProjectionOnto v : H) = v := by
      simp only [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_add_starProjection_orthogonal v
    have hW_gt : 1 / 2 < ‖W.orthogonalProjectionOnto v‖ := by
      have htri : ‖v‖ ≤ ‖(W.orthogonalProjectionOnto v : H)‖ +
          ‖(Wᗮ.orthogonalProjectionOnto v : H)‖ := by
        simpa [hsum] using norm_add_le (W.orthogonalProjectionOnto v : H)
          (Wᗮ.orthogonalProjectionOnto v : H)
      have hWnorm : ‖(W.orthogonalProjectionOnto v : H)‖ = ‖W.orthogonalProjectionOnto v‖ := rfl
      have hWOnorm : ‖(Wᗮ.orthogonalProjectionOnto v : H)‖ =
          ‖Wᗮ.orthogonalProjectionOnto v‖ := rfl
      rw [hv1, hWnorm, hWOnorm] at htri
      linarith
    have hW_pos : 0 < ‖W.orthogonalProjectionOnto v‖ := by linarith
    let w : W := (‖W.orthogonalProjectionOnto v‖⁻¹ : ℂ) • W.orthogonalProjectionOnto v
    have hw1 : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hW_pos.le,
        inv_mul_cancel₀ hW_pos.ne']
    refine ⟨w, hw1, fun q hq ↦ ?_⟩
    let g : G := Quotient.out q
    have hqg : (g : G ⧸ N) = q := Quotient.out_eq q
    have hgF' : g ∈ F' := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
    have hcommW : W.starProjection (ρ g v - v) =
        ρ g (W.orthogonalProjectionOnto v : H) - (W.orthogonalProjectionOnto v : H) := by
      rw [map_sub, hunit.starProjection_apply_comm hW_inv g v]
      simp [Submodule.coe_orthogonalProjectionOnto_apply]
    have hcoe_diff : ((ρQ q w - w : W) : H) =
        (‖W.orthogonalProjectionOnto v‖⁻¹ : ℂ) • W.starProjection (ρ g v - v) := by
      rw [← hqg, Submodule.coe_sub, ContRepresentation.coe_quotientToInvariants_mk_apply]
      simp only [w, Submodule.coe_smul_of_tower, map_smul, ← smul_sub, hcommW]
    change ‖((ρQ q w - w : W) : H)‖ < ε
    rw [hcoe_diff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hW_pos.le]
    have hinv_lt : ‖W.orthogonalProjectionOnto v‖⁻¹ < 2 := by
      rw [inv_lt_comm₀ hW_pos zero_lt_two]
      linarith
    have hproj_lt : ‖W.starProjection (ρ g v - v)‖ < ε / 2 :=
      (Submodule.norm_starProjection_apply_le W _).trans_lt
        ((hvF' g hgF').trans_le (min_le_left _ _))
    nlinarith [inv_nonneg.mpr hW_pos.le, norm_nonneg (W.starProjection (ρ g v - v))]
  -- Extract a nonzero `G ⧸ N`-invariant vector in `W`, which is `G`-invariant in `H`
  obtain ⟨w, hw0, hwinv⟩ :=
    (hasKazhdanPropertyT_iff_almostInvariant.mp hQ) W ρQ hunitQ halmQ
  refine ⟨(w : H), Subtype.coe_ne_coe.mpr hw0, ?_⟩
  rw [ContRepresentation.mem_invariants]
  intro g
  have h1 : ρQ (g : G ⧸ N) w = w := (ContRepresentation.mem_invariants w).mp hwinv (g : G ⧸ N)
  have h2 := congrArg Subtype.val h1
  rwa [ContRepresentation.coe_quotientToInvariants_mk_apply] at h2

/-! #### Finite-index subgroups and overgroups -/

/-- **Finite-index subgroup permanence**: if `H` is a finite-index subgroup of a group `G` with
Kazhdan's Property `(T)`, then `H` has Kazhdan's Property `(T)`. -/
theorem HasKazhdanPropertyT.of_finiteIndex_overgroup {G : Type u} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (hG : HasKazhdanPropertyT G) :
    HasKazhdanPropertyT H := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  rw [hasKazhdanPropertyT_iff_almostInvariant]
  intro V _ _ _ π hunit halm
  let e₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  -- Section `s : G ⧸ H → G` with `s e₁ = 1`
  let s : G ⧸ H → G := fun x ↦ if x = e₁ then 1 else Quotient.out x
  have hs_one : s e₁ = 1 := by simp [s]
  have hs_mk : ∀ x : G ⧸ H, (s x : G ⧸ H) = x := by
    intro x
    by_cases hx : x = e₁
    · subst hx; simp [s, e₁]
    · simp [s, hx]
  -- Mackey cocycle `c g x = s (g • x)⁻¹ * g * s x ∈ H`
  have hc_mem : ∀ (g : G) (x : G ⧸ H), (s (g • x))⁻¹ * g * s x ∈ H := by
    intro g x
    rw [mul_assoc, ← QuotientGroup.eq, hs_mk]
    have hsmul : g • (s x : G ⧸ H) = ((g * s x : G) : G ⧸ H) := rfl
    rw [← hsmul, hs_mk]
  let c : G → G ⧸ H → H := fun g x ↦ ⟨(s (g • x))⁻¹ * g * s x, hc_mem g x⟩
  have hc_one : ∀ x : G ⧸ H, c 1 x = 1 := fun x ↦ by
    ext; simp [c]
  have hc_mul : ∀ (g₁ g₂ : G) (x : G ⧸ H), c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x := by
    intro g₁ g₂ x
    ext
    simp [c, mul_smul, mul_assoc]
  have hc_sub : ∀ h : H, c (h : G) e₁ = h := by
    intro h
    ext
    have hsmul : (h : G) • e₁ = e₁ := by
      change (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [mul_one, QuotientGroup.eq]
      simp
    simp [c, hsmul, hs_one]
  -- Induced unitary representation on `PiLp 2 (fun _ : G ⧸ H ↦ V)`
  let IndV := PiLp 2 (fun _ : G ⧸ H ↦ V)
  let indLin : G → (IndV →ₗ[ℂ] IndV) := fun g ↦
    { toFun := fun f ↦ WithLp.toLp 2 (fun x ↦ π (c g (g⁻¹ • x)) (f (g⁻¹ • x)))
      map_add' := fun f₁ f₂ ↦ by
        ext x
        exact map_add (π (c g (g⁻¹ • x))) (f₁ (g⁻¹ • x)) (f₂ (g⁻¹ • x))
      map_smul' := fun a f ↦ by
        ext x
        exact map_smul (π (c g (g⁻¹ • x))) a (f (g⁻¹ • x)) }
  have hind_norm : ∀ (g : G) (f : IndV), ‖indLin g f‖ = ‖f‖ := by
    intro g f
    have hsq : ‖indLin g f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun x ↦ ?_
      change ‖π (c g (g⁻¹ • x)) (f (g⁻¹ • x))‖ ^ 2 = ‖f (g⁻¹ • x)‖ ^ 2
      rw [hunit.norm_map]
    nlinarith [norm_nonneg (indLin g f), norm_nonneg f]
  let indCLM : G → (IndV →L[ℂ] IndV) := fun g ↦
    (indLin g).mkContinuous 1 fun f ↦ by rw [one_mul, hind_norm]
  let indRep : ContRepresentation ℂ G IndV :=
    { toMonoidHom :=
        { toFun := indCLM
          map_one' := by
            ext f x
            simp [indCLM, indLin, hc_one]
          map_mul' := fun g₁ g₂ ↦ by
            ext f x
            simp only [indCLM, indLin, mul_apply_eq_comp, LinearMap.mkContinuous_apply,
              LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, mul_inv_rev, mul_smul]
            rw [hc_mul g₁ g₂ (g₂⁻¹ • g₁⁻¹ • x), smul_inv_smul, map_mul, mul_apply_eq_comp] } }
  have hind_apply : ∀ (g : G) (f : IndV) (x : G ⧸ H),
      (indRep g f) x = π (c g (g⁻¹ • x)) (f (g⁻¹ • x)) := fun _ _ _ ↦ rfl
  have hunitInd : indRep.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦ hind_norm g f
  -- Almost-invariant vectors lift to constant-valued vectors in `IndV`
  have halmInd : indRep.HasAlmostInvariantVectors := by
    rw [ContRepresentation.hasAlmostInvariantVectors_def]
    intro F ε hε
    let K : Finset H := (F ×ˢ Finset.univ).image fun p ↦ c p.1 (p.1⁻¹ • p.2)
    obtain ⟨v, hv1, hvK⟩ := (ContRepresentation.hasAlmostInvariantVectors_def π).mp halm K ε hε
    have hcard_pos : (0 : ℝ) < Fintype.card (G ⧸ H) := Nat.cast_pos.mpr Fintype.card_pos
    let α : ℝ := (Real.sqrt (Fintype.card (G ⧸ H)))⁻¹
    have hα_nonneg : 0 ≤ α := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hα_sq : α ^ 2 = (Fintype.card (G ⧸ H) : ℝ)⁻¹ := by
      simp only [α, inv_pow, Real.sq_sqrt hcard_pos.le]
    let f : IndV := WithLp.toLp 2 (fun _ : G ⧸ H ↦ (α : ℂ) • v)
    have hf1 : ‖f‖ = 1 := by
      have hsq : ‖f‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ x : G ⧸ H, ‖f x‖ ^ 2 = (Fintype.card (G ⧸ H) : ℝ)⁻¹ := fun x ↦ by
          change ‖(α : ℂ) • v‖ ^ 2 = (Fintype.card (G ⧸ H) : ℝ)⁻¹
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_nonneg, hv1, mul_one, hα_sq]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
      nlinarith [norm_nonneg f]
    refine ⟨f, hf1, fun g hg ↦ ?_⟩
    have hsq_lt : ‖indRep g f - f‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ x : G ⧸ H,
          ‖(indRep g f - f) x‖ ^ 2 < (Fintype.card (G ⧸ H) : ℝ)⁻¹ * ε ^ 2 := by
        intro x
        have hmem : c g (g⁻¹ • x) ∈ K :=
          Finset.mem_image.mpr ⟨(g, x), Finset.mem_product.mpr ⟨hg, Finset.mem_univ x⟩, rfl⟩
        have hdiff : (indRep g f - f) x = (α : ℂ) • (π (c g (g⁻¹ • x)) v - v) := by
          change π (c g (g⁻¹ • x)) ((α : ℂ) • v) - (α : ℂ) • v =
            (α : ℂ) • (π (c g (g⁻¹ • x)) v - v)
          rw [map_smul, smul_sub]
        rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_nonneg, mul_pow, hα_sq]
        have hlt := hvK _ hmem
        have hsq' : ‖π (c g (g⁻¹ • x)) v - v‖ ^ 2 < ε ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (π (c g (g⁻¹ • x)) v - v)]) hlt
        exact mul_lt_mul_of_pos_left hsq' (inv_pos.mpr hcard_pos)
      calc ∑ x : G ⧸ H, ‖(indRep g f - f) x‖ ^ 2
          < ∑ _x : G ⧸ H, (Fintype.card (G ⧸ H) : ℝ)⁻¹ * ε ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hterm x
        _ = ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hcard_pos.ne', one_mul]
    nlinarith [norm_nonneg (indRep g f - f)]
  -- Extract nonzero `G`-invariant `f₀` and evaluate at `e₁ = (1 : G) : G ⧸ H`
  obtain ⟨f₀, hf₀0, hf₀inv⟩ :=
    (hasKazhdanPropertyT_iff_almostInvariant.mp hG) IndV indRep hunitInd halmInd
  have hf₀_inv_apply : ∀ (g : G) (x : G ⧸ H),
      π (c g (g⁻¹ • x)) (f₀ (g⁻¹ • x)) = f₀ x := by
    intro g x
    have h1 : indRep g f₀ = f₀ := (ContRepresentation.mem_invariants f₀).mp hf₀inv g
    have h2 := congrArg (fun f : IndV ↦ f x) h1
    rwa [hind_apply] at h2
  have hf₀_one_ne : f₀ e₁ ≠ 0 := by
    intro hzero
    apply hf₀0
    ext x
    have hnorm : ‖f₀ x‖ = ‖f₀ e₁‖ := by
      have h1 := hf₀_inv_apply (s x) x
      have hsmul : (s x)⁻¹ • x = e₁ := by
        calc (s x)⁻¹ • x = (s x)⁻¹ • (s x : G ⧸ H) := by rw [hs_mk x]
          _ = (((s x)⁻¹ * s x : G) : G ⧸ H) := rfl
          _ = e₁ := by rw [inv_mul_cancel]
      rw [hsmul] at h1
      rw [← h1, hunit.norm_map]
    rw [hzero, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm
  refine ⟨f₀ e₁, hf₀_one_ne, ?_⟩
  rw [ContRepresentation.mem_invariants]
  intro h
  have h1 := hf₀_inv_apply (h : G) e₁
  have hsmul : (h : G)⁻¹ • e₁ = e₁ := by
    change (((h : G)⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [mul_one, QuotientGroup.eq]
    simp
  rw [hsmul, hc_sub h] at h1
  exact h1

/-- **Finite-index overgroup permanence**: if `H` is a finite-index subgroup of `G` and `H` has
Kazhdan's Property `(T)`, then `G` has Kazhdan's Property `(T)`. -/
theorem hasKazhdanPropertyT_of_finiteIndex_subgroup {G : Type u} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (hH : HasKazhdanPropertyT H) :
    HasKazhdanPropertyT G := by
  let N : Subgroup G := H.normalCore
  have : N.Normal := Subgroup.normalCore_normal H
  have : N.FiniteIndex := Subgroup.finiteIndex_normalCore H
  let NH : Subgroup H := N.subgroupOf H
  have : NH.FiniteIndex := by
    refine ⟨?_⟩
    have hinj : Function.Injective (fun x : H ⧸ NH ↦
        Quotient.liftOn' x (fun h : H ↦ ((h : G) : G ⧸ N)) fun a b hab ↦ by
          rw [QuotientGroup.eq]
          have hmem : a⁻¹ * b ∈ NH := (QuotientGroup.leftRel_apply (s := NH)).mp hab
          exact hmem) := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      change ((a : G) : G ⧸ N) = ((b : G) : G ⧸ N) at hxy
      rw [QuotientGroup.eq] at hxy ⊢
      exact hxy
    have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    exact Nat.card_ne_zero.mpr ⟨inferInstance, Finite.of_injective _ hinj⟩
  have hNH : HasKazhdanPropertyT NH := hH.of_finiteIndex_overgroup NH
  have hN : HasKazhdanPropertyT N := by
    let e : NH ≃* N :=
      { toFun := fun x ↦ ⟨(x.1 : G), x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, Subgroup.normalCore_le H y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact (hasKazhdanPropertyT_congr e).mp hNH
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hQ : HasKazhdanPropertyT (G ⧸ N) := hasKazhdanPropertyT_of_finite (G ⧸ N)
  exact hasKazhdanPropertyT_of_extension N hN hQ

/-- Kazhdan's Property `(T)` is invariant under passing to finite-index subgroups and
overgroups. -/
theorem hasKazhdanPropertyT_iff_of_finiteIndex {G : Type u} [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    HasKazhdanPropertyT G ↔ HasKazhdanPropertyT H :=
  ⟨fun hG ↦ hG.of_finiteIndex_overgroup H, hasKazhdanPropertyT_of_finiteIndex_subgroup H⟩

/-! ### Section 3: Kazhdan's Finite Generation and Finite Abelianization Theorems -/

private noncomputable def lpComplexPerm {α : Type u} (σ : α ≃ α) :
    lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2 :=
  let L : lp (fun _ : α ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : α ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨(fun x ↦ f (σ x) : PreLp (fun _ : α ↦ ℂ)), by
        change Memℓp (fun x ↦ f (σ x)) 2
        have hf : Memℓp (f : α → ℂ) 2 := f.2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf ⊢
        exact hf.comp_injective σ.injective⟩
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl }
  L.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    have hnorm : ‖L f‖ = ‖f‖ := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      congr 1
      exact σ.tsum_eq fun x ↦ ‖f x‖ ^ (2 : ENNReal).toReal
    exact hnorm.le

/-- **Kazhdan's Finite Generation Theorem**: every discrete group with Kazhdan's Property `(T)`
is finitely generated. -/
theorem kazhdanPropertyT_implies_finitelyGenerated {G : Type u} [Group G]
    (hG : HasKazhdanPropertyT G) : Group.FG G := by
  classical
  obtain ⟨Q, ε, hε, hKP⟩ := hasKazhdanPropertyT_iff_exists_isKazhdanPair.mp hG
  let H : Subgroup G := Subgroup.closure (Q : Set G)
  let V := lp (fun _ : G ⧸ H ↦ ℂ) 2
  let e₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  let π : ContRepresentation ℂ G V :=
    { toMonoidHom :=
        { toFun := fun g ↦ lpComplexPerm (MulAction.toPerm g⁻¹)
          map_one' := by
            ext f x
            simp [lpComplexPerm]
          map_mul' := fun g₁ g₂ ↦ by
            ext f x
            simp [lpComplexPerm, mul_inv_rev, mul_smul] } }
  have hπ_apply : ∀ (g : G) (f : V) (x : G ⧸ H), (π g f) x = f (g⁻¹ • x) :=
    fun _ _ _ ↦ rfl
  have hunit : π.IsUnitary := by
    rw [ContRepresentation.isUnitary_iff_norm_map]
    intro g f
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    simpa only [hπ_apply, MulAction.toPerm_apply] using
      (MulAction.toPerm g⁻¹).tsum_eq fun x ↦ ‖f x‖ ^ (2 : ENNReal).toReal
  -- Unit indicator at the identity coset `e₁ = (1 : G) : G ⧸ H`
  let δ₁ : V := lp.single 2 e₁ (1 : ℂ)
  have hδ₁_norm : ‖δ₁‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  have hδ₁_fixed : ∀ q ∈ Q, ‖π q δ₁ - δ₁‖ < ε := by
    intro q hq
    have hqH : q ∈ H := Subgroup.subset_closure hq
    have hfix : π q δ₁ = δ₁ := by
      ext x
      have hiff : q⁻¹ • x = e₁ ↔ x = e₁ := by
        constructor
        · intro hx
          have h1 := congrArg (q • ·) hx
          rw [smul_inv_smul] at h1
          rw [h1]
          change ((q * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
          rw [mul_one, QuotientGroup.eq]
          simpa using H.inv_mem hqH
        · intro hx
          subst hx
          change ((q⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
          rw [mul_one, QuotientGroup.eq]
          simpa using hqH
      rw [hπ_apply]
      simp only [δ₁, lp.single_apply, Pi.single_apply, hiff]
    rw [hfix, sub_self, norm_zero]
    exact hε
  obtain ⟨v, hv0, hvinv⟩ :=
    (isKazhdanPair_iff.mp ⟨hε, hKP⟩).2 V π hunit ⟨δ₁, hδ₁_norm, hδ₁_fixed⟩
  -- Every `G`-invariant `ℓ²`-function on `G ⧸ H` is constant
  have hv_const : ∀ x : G ⧸ H, v x = v e₁ := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : π g⁻¹ v = v := (ContRepresentation.mem_invariants v).mp hvinv g⁻¹
    have h2 := congrArg (fun f : V ↦ f e₁) h1
    rw [hπ_apply] at h2
    have hg : (g⁻¹)⁻¹ • e₁ = (g : G ⧸ H) := by
      rw [inv_inv]
      change ((g * 1 : G) : G ⧸ H) = (g : G ⧸ H)
      rw [mul_one]
    rwa [hg] at h2
  have hv1_ne : v e₁ ≠ 0 := by
    intro h0
    exact hv0 (lp.ext (funext fun x ↦ (hv_const x).trans h0))
  -- A nonzero constant `ℓ²`-function forces `G ⧸ H` to be finite
  have hfin_quot : Finite (G ⧸ H) := by
    have hsum : Summable (fun x : G ⧸ H ↦ ‖v x‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp v.2
    have hconst_sum : Summable (fun _ : G ⧸ H ↦ ‖v e₁‖ ^ (2 : ENNReal).toReal) := by
      simpa only [hv_const] using hsum
    have hc_pos : 0 < ‖v e₁‖ ^ (2 : ENNReal).toReal :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr hv1_ne) _
    have hfin_set : {_x : G ⧸ H | ‖v e₁‖ ^ (2 : ENNReal).toReal / 2 <
        ‖v e₁‖ ^ (2 : ENNReal).toReal}.Finite := by
      have ht := hconst_sum.tendsto_cofinite_zero
      have hmem := ht.eventually (Iio_mem_nhds (half_pos hc_pos))
      rw [Filter.eventually_cofinite] at hmem
      refine hmem.subset fun x _ ↦ ?_
      change ¬ ‖v e₁‖ ^ (2 : ENNReal).toReal < ‖v e₁‖ ^ (2 : ENNReal).toReal / 2
      linarith
    have huniv : ({_x : G ⧸ H | ‖v e₁‖ ^ (2 : ENNReal).toReal / 2 <
        ‖v e₁‖ ^ (2 : ENNReal).toReal} : Set (G ⧸ H)) = Set.univ :=
      Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ half_lt_self hc_pos⟩
    rw [huniv] at hfin_set
    exact Set.finite_univ_iff.mp hfin_set
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let T : Finset G := (Finset.univ : Finset (G ⧸ H)).image Quotient.out
  refine Group.fg_iff.mpr ⟨((Q ∪ T : Finset G) : Set G), ?_, (Q ∪ T).finite_toSet⟩
  rw [eq_top_iff]
  intro g _
  let t : G := Quotient.out (g : G ⧸ H)
  have htT : t ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ht_eq : (t : G ⧸ H) = (g : G ⧸ H) := Quotient.out_eq (g : G ⧸ H)
  have hmemH : t⁻¹ * g ∈ H := QuotientGroup.eq.mp ht_eq
  have hHle : H ≤ Subgroup.closure ((Q ∪ T : Finset G) : Set G) :=
    Subgroup.closure_mono (by simp [Finset.coe_union])
  have ht_mem : t ∈ Subgroup.closure ((Q ∪ T : Finset G) : Set G) :=
    Subgroup.subset_closure (by simp [htT])
  have hmul := Subgroup.mul_mem _ ht_mem (hHle hmemH)
  simpa using hmul

/-- **Kazhdan's Finite Abelianization Theorem**: every discrete group with Kazhdan's Property
`(T)` has finite abelianization (without assuming finite generation separately). -/
theorem kazhdanPropertyT_implies_finite_abelianization {G : Type u} [Group G]
    (hG : HasKazhdanPropertyT G) : Finite (Group.Abelianization G) := by
  have : Group.FG G := kazhdanPropertyT_implies_finitelyGenerated hG
  exact hG.finite_abelianization

/-! ### Section 4: Amenable Rigidity and Non-Property `(T)` Examples -/

/-- **Amenable rigidity**: a discrete group has Kazhdan's Property `(T)` and is amenable if and
only if it is finite. -/
theorem propertyT_amenable_iff_finite {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] :
    (HasKazhdanPropertyT G ∧ TauCeti.Amenable G) ↔ Finite G := by
  rw [hasKazhdanPropertyT_iff, and_comm]
  exact Group.finite_iff_amenable_and_hasPropertyT.symm

/-- Free abelian groups `ℤ^d` of positive rank `d > 0` do not have Kazhdan's Property `(T)`. -/
theorem not_hasKazhdanPropertyT_int_pow {d : ℕ} (hd : 0 < d) :
    ¬ HasKazhdanPropertyT (Multiplicative (Fin d → ℤ)) := by
  intro hT
  let _ : TopologicalSpace (Multiplicative (Fin d → ℤ)) := ⊥
  have : DiscreteTopology (Multiplicative (Fin d → ℤ)) := ⟨rfl⟩
  have : IsTopologicalGroup (Multiplicative (Fin d → ℤ)) := inferInstance
  have ham : TauCeti.Amenable (Multiplicative (Fin d → ℤ)) := TauCeti.Amenable.of_commGroup
  have hfin : Finite (Multiplicative (Fin d → ℤ)) :=
    propertyT_amenable_iff_finite.mp ⟨hT, ham⟩
  have hinj : Function.Injective (fun n : ℤ ↦
      Multiplicative.ofAdd (fun _ : Fin d ↦ n)) := by
    intro a b hab
    have h1 := Multiplicative.ofAdd.injective hab
    exact congrFun h1 ⟨0, hd⟩
  have : Finite ℤ := Finite.of_injective _ hinj
  exact not_finite ℤ

/-- Nonempty free groups do not have Kazhdan's Property `(T)`. -/
theorem not_hasKazhdanPropertyT_freeGroup {α : Type u} [Nonempty α] :
    ¬ HasKazhdanPropertyT (FreeGroup α) := by
  intro hT
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let φ : FreeGroup α →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hsurj : Function.Surjective φ := by
    intro z
    refine ⟨FreeGroup.of a₀ ^ Multiplicative.toAdd z, ?_⟩
    rw [map_zpow]
    have hof : φ (FreeGroup.of a₀) = Multiplicative.ofAdd (1 : ℤ) := by
      simp [φ, FreeGroup.of, FreeGroup.lift_mk]
    rw [hof]
    change Multiplicative.ofAdd (Multiplicative.toAdd z • (1 : ℤ)) = z
    simp
  have hZ : HasKazhdanPropertyT (Multiplicative ℤ) := hT.of_surjective φ hsurj
  exact Group.not_hasPropertyT_multiplicative_int hZ

/-! ### Section 5: Serre's Property `(FH)` and Delorme–Guichardet Theorem -/

/-- A map `b : G → H` into a real inner product space `H` is a **1-cocycle** for an orthogonal
representation `π : G →* (H ≃ₗᵢ[ℝ] H)` if `b (g * h) = π g (b h) + b g` for all `g, h : G`. -/
def IsOneCocycle {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) : Prop :=
  Group.IsLinearIsometricCocycle π b

/-- Definitional unfolding of `IsOneCocycle`. -/
theorem isOneCocycle_def {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) :
    IsOneCocycle π b = ∀ g h : G, b (g * h) = π g (b h) + b g := by rfl

/-- Characterization of `IsOneCocycle`. -/
@[grind =]
theorem isOneCocycle_iff {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H} :
    IsOneCocycle π b ↔ ∀ g h : G, b (g * h) = π g (b h) + b g := by rfl

/-- A discrete group `G` has **Serre's Property `(FH)`** if every affine isometric action of `G`
on a complete real Hilbert space in universe `u` has a global fixed point. -/
def HasPropertyFH (G : Type u) [Group G] : Prop :=
  Group.HasPropertyFH.{u} G

/-- Definitional unfolding of `HasPropertyFH`. -/
theorem hasPropertyFH_def (G : Type u) [Group G] :
    HasPropertyFH G = Group.HasPropertyFH.{u} G := by rfl

/-- Characterization of `HasPropertyFH`. -/
@[simp, grind =]
theorem hasPropertyFH_iff {G : Type u} [Group G] :
    HasPropertyFH G ↔ Group.HasPropertyFH.{u} G := by rfl

/-- Kazhdan's Property `(T)` implies Serre's Property `(FH)`. -/
theorem HasKazhdanPropertyT.hasPropertyFH {G : Type u} [Group G] (hG : HasKazhdanPropertyT G) :
    HasPropertyFH G :=
  Group.HasPropertyT.hasPropertyFH hG

/-- **Delorme–Guichardet Theorem**: for a discrete group `G` with Kazhdan's Property `(T)`, every
orthogonal `1`-cocycle `b : G → H` into a complete real Hilbert space `H` has a global affine
fixed point `π g v + b g = v` and has metrically bounded image. -/
theorem delormeGuichardet_oneCocycle_fixedPoint {G : Type u} [Group G]
    (hG : HasKazhdanPropertyT G) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) (hb : IsOneCocycle π b) :
    (∃ v : H, ∀ g : G, π g v + b g = v) ∧ Bornology.IsBounded (Set.range b) := by
  have hfp : ∃ v : H, ∀ g : G, π g v + b g = v := hG.hasPropertyFH H π b hb
  exact ⟨hfp, (Group.exists_fixedPoint_iff_isBounded_range hb).mp hfp⟩

/-- Every coboundary `g ↦ v - π g v` is a `1`-cocycle for the orthogonal representation `π`. -/
theorem isOneCocycle_coboundary {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) (v : H) :
    IsOneCocycle π (fun g ↦ v - π g v) := by
  rw [isOneCocycle_iff]
  intro g h
  rw [map_mul]
  change v - π g (π h v) = π g (v - π h v) + (v - π g v)
  rw [map_sub]
  abel

/-- Every finite group has Serre's Property `(FH)`. -/
theorem hasPropertyFH_of_finite (G : Type u) [Group G] [Finite G] : HasPropertyFH G :=
  Group.hasPropertyFH_of_finite

/-- Concrete non-vacuity witness for `IsOneCocycle`, `HasPropertyFH`, and
`delormeGuichardet_oneCocycle_fixedPoint`: the sign representation of `Multiplicative (ZMod 4)` on
`ℝ` admits a nonzero `1`-cocycle `b` whose affine action fixes a point and has bounded range. -/
theorem delormeGuichardet_witness_zmod4 :
    ∃ (π : Multiplicative (ZMod 4) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) (b : Multiplicative (ZMod 4) → ℝ),
      HasKazhdanPropertyT (Multiplicative (ZMod 4)) ∧
      IsOneCocycle π b ∧ b ≠ 0 ∧
      (∃ v : ℝ, ∀ g, π g v + b g = v) ∧ Bornology.IsBounded (Set.range b) := by
  let π : Multiplicative (ZMod 4) →* (ℝ ≃ₗᵢ[ℝ] ℝ) :=
    { toFun := fun g ↦ if Even (Multiplicative.toAdd g).val then LinearIsometryEquiv.refl ℝ ℝ
        else LinearIsometryEquiv.neg ℝ
      map_one' := by simp [LinearIsometryEquiv.one_def]
      map_mul' := fun g h ↦ by
        ext x
        have hpar : Even (Multiplicative.toAdd g + Multiplicative.toAdd h).val ↔
            (Even (Multiplicative.toAdd g).val ↔ Even (Multiplicative.toAdd h).val) := by
          rw [ZMod.val_add, Nat.even_iff, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),
            ← Nat.even_iff, Nat.even_add]
        by_cases hg : Even (Multiplicative.toAdd g).val <;>
          by_cases hh : Even (Multiplicative.toAdd h).val <;>
          simp [hpar, hg, hh] }
  let b : Multiplicative (ZMod 4) → ℝ := fun g ↦ 1 - π g 1
  have hT : HasKazhdanPropertyT (Multiplicative (ZMod 4)) := hasKazhdanPropertyT_of_finite _
  have hb : IsOneCocycle π b := isOneCocycle_coboundary π 1
  have hne : b ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (Multiplicative.ofAdd (1 : ZMod 4))
    have hodd : ¬ Even (1 : ZMod 4).val := by decide
    have hneg : π (Multiplicative.ofAdd (1 : ZMod 4)) 1 = -1 := by
      change (if Even (1 : ZMod 4).val then LinearIsometryEquiv.refl ℝ ℝ
        else LinearIsometryEquiv.neg ℝ) (1 : ℝ) = -1
      simp [hodd]
    simp only [b, hneg, Pi.zero_apply] at h1
    norm_num at h1
  have hdg := delormeGuichardet_oneCocycle_fixedPoint hT π b hb
  exact ⟨π, b, hT, hb, hne, hdg.1, hdg.2⟩

/-! ### Section 6: Garland–Żuk Link Spectral-Gap Criterion -/

/-- The **link graph** of a symmetric subset `S : Finset G` not containing `1`: two elements
`s, t ∈ S` are adjacent if and only if `s⁻¹ * t ∈ S`. -/
def linkGraph {G : Type*} [Group G] (S : Finset G) (h1 : (1 : G) ∉ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph S where
  Adj s t := s.1⁻¹ * t.1 ∈ S
  symm := ⟨fun _ _ h ↦ by
    have := hsym _ h
    rwa [mul_inv_rev, inv_inv] at this⟩
  loopless := ⟨fun s h ↦ h1 (by simpa using h)⟩

/-- Adjacency characterization of `linkGraph`. -/
@[simp, grind =]
theorem linkGraph_adj_iff {G : Type*} [Group G] {S : Finset G} {h1 : (1 : G) ∉ S}
    {hsym : ∀ s ∈ S, s⁻¹ ∈ S} {s t : S} :
    (linkGraph S h1 hsym).Adj s t ↔ s.1⁻¹ * t.1 ∈ S := by rfl

/-- The vertex degree of `s : G` in the link graph of `S`: the number of `t ∈ S` with
`s⁻¹ * t ∈ S`. -/
noncomputable def linkDeg {G : Type*} [Group G] (S : Finset G) (s : G) : ℕ :=
  let _ := Classical.decEq G
  (S.filter fun t ↦ s⁻¹ * t ∈ S).card

/-- Definitional unfolding of `linkDeg` for any `DecidableEq G`. -/
theorem linkDeg_eq_card_filter {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (s : G) :
    linkDeg S s = (S.filter fun t ↦ s⁻¹ * t ∈ S).card := by
  unfold linkDeg
  refine congrArg Finset.card ?_
  ext t
  simp

/-- Inversion invariance of link vertex degrees: `linkDeg S s⁻¹ = linkDeg S s`. -/
theorem linkDeg_inv {G : Type*} [Group G] (S : Finset G) (s : G) :
    linkDeg S s⁻¹ = linkDeg S s := by
  classical
  rw [linkDeg_eq_card_filter, linkDeg_eq_card_filter]
  refine Finset.card_bij (fun t _ ↦ s * t) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨?_, ?_⟩
    · simpa using ht.2
    · simpa using ht.1
  · intro t₁ _ t₂ _ h
    exact mul_left_cancel h
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨s⁻¹ * u, ?_, by simp⟩
    rw [Finset.mem_filter]
    exact ⟨hu.2, by simpa using hu.1⟩

/-- The **normalized link Laplacian spectral gap predicate**: `HasLinkSpectralGap S h1 hsym lam`
asserts that every `linkDeg`-mean-zero real function `φ : S → ℝ` satisfies the Rayleigh quotient
bound `lam * ∑ s, deg(s) φ(s)² ≤ (1/2) ∑_{s ~ t} (φ(s) - φ(t))²`. -/
def HasLinkSpectralGap {G : Type*} [Group G] (S : Finset G) (h1 : (1 : G) ∉ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (lam : ℝ) : Prop :=
  ∀ φ : S → ℝ, (∑ s : S, (linkDeg S s.1 : ℝ) * φ s = 0) →
    lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (φ s) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
        @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _)
          ((φ s - φ t) ^ 2) 0

/-- Definitional unfolding of `HasLinkSpectralGap`. -/
theorem hasLinkSpectralGap_def {G : Type*} [Group G] (S : Finset G) (h1 : (1 : G) ∉ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (lam : ℝ) :
    HasLinkSpectralGap S h1 hsym lam =
      (∀ φ : S → ℝ, (∑ s : S, (linkDeg S s.1 : ℝ) * φ s = 0) →
        lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (φ s) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
            @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _)
              ((φ s - φ t) ^ 2) 0) := by rfl

/-- Characterization of `HasLinkSpectralGap`. -/
@[grind =]
theorem hasLinkSpectralGap_iff {G : Type*} [Group G] {S : Finset G} {h1 : (1 : G) ∉ S}
    {hsym : ∀ s ∈ S, s⁻¹ ∈ S} {lam : ℝ} :
    HasLinkSpectralGap S h1 hsym lam ↔
      ∀ φ : S → ℝ, (∑ s : S, (linkDeg S s.1 : ℝ) * φ s = 0) →
        lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (φ s) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
            @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _)
              ((φ s - φ t) ^ 2) 0 := by rfl

private lemma vector_linkSpectralGap {G : Type*} [Group G] {S : Finset G} {h1 : (1 : G) ∉ S}
    {hsym : ∀ s ∈ S, s⁻¹ ∈ S} {lam : ℝ} (hgap : HasLinkSpectralGap S h1 hsym lam)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : S → H) (hmean : ∑ s : S, (linkDeg S s.1 : ℂ) • f s = 0) :
    lam * ∑ s : S, (linkDeg S s.1 : ℝ) * ‖f s‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
        @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _)
          (‖f s - f t‖ ^ 2) 0 := by
  classical
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range f)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  let b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  let g : S → W := fun s ↦ ⟨f s, Submodule.subset_span ⟨s, rfl⟩⟩
  have hnorm_eq : ∀ v : W, ‖(v : H)‖ ^ 2 =
      ∑ i, ((b.repr v i).re ^ 2 + (b.repr v i).im ^ 2) := by
    intro v
    have h1 : ‖(v : H)‖ ^ 2 = ‖v‖ ^ 2 := rfl
    rw [h1, ← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hg_mean : ∑ s : S, (linkDeg S s.1 : ℂ) • g s = 0 := by
    apply Subtype.ext
    simpa [g] using hmean
  have hcoord_re : ∀ i, ∑ s : S, (linkDeg S s.1 : ℝ) * (b.repr (g s) i).re = 0 := by
    intro i
    have h0 : b.repr (∑ s : S, (linkDeg S s.1 : ℂ) • g s) i = 0 := by rw [hg_mean]; simp
    have h1 := congrArg Complex.re h0
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Complex.re_sum] at h1
    simpa [map_smul, Complex.mul_re] using h1
  have hcoord_im : ∀ i, ∑ s : S, (linkDeg S s.1 : ℝ) * (b.repr (g s) i).im = 0 := by
    intro i
    have h0 : b.repr (∑ s : S, (linkDeg S s.1 : ℂ) • g s) i = 0 := by rw [hg_mean]; simp
    have h1 := congrArg Complex.im h0
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Complex.im_sum] at h1
    simpa [map_smul, Complex.mul_im] using h1
  have hterm_le : ∀ i,
      lam * ∑ s : S, (linkDeg S s.1 : ℝ) *
          ((b.repr (g s) i).re ^ 2 + (b.repr (g s) i).im ^ 2) ≤
        (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
          if (linkGraph S h1 hsym).Adj s t then
            ((b.repr (g s) i).re - (b.repr (g t) i).re) ^ 2 +
            ((b.repr (g s) i).im - (b.repr (g t) i).im) ^ 2
          else 0 := by
    intro i
    have hre := hgap (fun s ↦ (b.repr (g s) i).re) (hcoord_re i)
    have him := hgap (fun s ↦ (b.repr (g s) i).im) (hcoord_im i)
    have hlhs :
        lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (b.repr (g s) i).re ^ 2 +
        lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (b.repr (g s) i).im ^ 2 =
        lam * ∑ s : S, (linkDeg S s.1 : ℝ) *
          ((b.repr (g s) i).re ^ 2 + (b.repr (g s) i).im ^ 2) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hrhs :
        (1 / 2 : ℝ) * (∑ s : S, ∑ t : S,
          if (linkGraph S h1 hsym).Adj s t then
            ((b.repr (g s) i).re - (b.repr (g t) i).re) ^ 2 else 0) +
        (1 / 2 : ℝ) * (∑ s : S, ∑ t : S,
          if (linkGraph S h1 hsym).Adj s t then
            ((b.repr (g s) i).im - (b.repr (g t) i).im) ^ 2 else 0) =
        (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
          if (linkGraph S h1 hsym).Adj s t then
            ((b.repr (g s) i).re - (b.repr (g t) i).re) ^ 2 +
            ((b.repr (g s) i).im - (b.repr (g t) i).im) ^ 2
          else 0 := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    linarith [add_le_add hre him]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
  have hlhs_tot :
      ∑ i, lam * ∑ s : S, (linkDeg S s.1 : ℝ) *
          ((b.repr (g s) i).re ^ 2 + (b.repr (g s) i).im ^ 2) =
      lam * ∑ s : S, (linkDeg S s.1 : ℝ) * ‖f s‖ ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum, ← hnorm_eq (g s)]
  have hrhs_tot :
      ∑ i, (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
          (if (linkGraph S h1 hsym).Adj s t then
            ((b.repr (g s) i).re - (b.repr (g t) i).re) ^ 2 +
            ((b.repr (g s) i).im - (b.repr (g t) i).im) ^ 2
          else 0) =
      (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
        if (linkGraph S h1 hsym).Adj s t then ‖f s - f t‖ ^ 2 else 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with hadj
    · have hsub : ‖f s - f t‖ ^ 2 = ‖((g s - g t : W) : H)‖ ^ 2 := rfl
      rw [hsub, hnorm_eq (g s - g t)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [map_sub]
    · simp
  linarith

private lemma double_sum_link_reindex {G : Type*} [Group G] {S : Finset G} {h1 : (1 : G) ∉ S}
    {hsym : ∀ s ∈ S, s⁻¹ ∈ S} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) (w : H) :
    (∑ s : S, ∑ t : S,
      @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _)
        (‖π s.1 w - π t.1 w‖ ^ 2) 0) =
      ∑ u : S, (linkDeg S u.1 : ℝ) * ‖π u.1 w - w‖ ^ 2 := by
  classical
  let E : Finset (S × S) := Finset.univ.filter fun p ↦ (linkGraph S h1 hsym).Adj p.1 p.2
  have hLHS :
      (∑ s : S, ∑ t : S,
        if (linkGraph S h1 hsym).Adj s t then ‖π s.1 w - π t.1 w‖ ^ 2 else 0) =
      ∑ p ∈ E, ‖π p.1.1 w - π p.2.1 w‖ ^ 2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  have hRHS : (∑ u : S, (linkDeg S u.1 : ℝ) * ‖π u.1 w - w‖ ^ 2) =
      ∑ p ∈ E, ‖π p.1.1 w - w‖ ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]; dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]; congr 1
    rw [linkDeg_eq_card_filter]; congr 1
    refine Finset.card_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).1⟩)
      (fun g hg ↦ by rw [Finset.mem_filter] at hg ⊢; exact ⟨Finset.mem_univ _, hg.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun t ht ↦ by rw [Finset.mem_filter] at ht; exact ⟨t.1, Finset.mem_filter.mpr ⟨t.2, ht.2⟩,
        rfl⟩)
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p hp ↦
    (⟨p.1.1⁻¹ * p.2.1, (Finset.mem_filter.mp hp).2⟩, ⟨p.1.1⁻¹, hsym _ p.1.2⟩)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    change (p.1.1⁻¹ * p.2.1)⁻¹ * p.1.1⁻¹ ∈ S
    have heq : (p.1.1⁻¹ * p.2.1)⁻¹ * p.1.1⁻¹ = p.2.1⁻¹ := by group
    rw [heq]; exact hsym _ p.2.2
  · intro p₁ _ p₂ _ heq
    have h1' : p₁.1.1⁻¹ = p₂.1.1⁻¹ := congrArg (fun q : S × S ↦ q.2.1) heq
    have h2' : p₁.1.1⁻¹ * p₁.2.1 = p₂.1.1⁻¹ * p₂.2.1 := congrArg (fun q : S × S ↦ q.1.1) heq
    exact Prod.ext (Subtype.ext (inv_injective h1'))
      (Subtype.ext (by rw [h1'] at h2'; exact mul_left_cancel h2'))
  · intro q hq
    rw [Finset.mem_filter] at hq
    let s : S := ⟨q.2.1⁻¹, hsym _ q.2.2⟩
    have htmem : q.2.1⁻¹ * q.1.1 ∈ S := by
      have hinv := hsym _ hq.2; rwa [mul_inv_rev, inv_inv] at hinv
    let t : S := ⟨q.2.1⁻¹ * q.1.1, htmem⟩
    refine ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Prod.ext (Subtype.ext (by simp [s, t])) (Subtype.ext (by simp [s]))⟩
    change s.1⁻¹ * t.1 ∈ S
    have heq : s.1⁻¹ * t.1 = q.1.1 := by simp [s, t]
    rw [heq]; exact q.1.2
  · intro p _
    have h1 : π p.1.1 (π (p.1.1⁻¹ * p.2.1) w - w) = π p.2.1 w - π p.1.1 w := by
      rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    have hnorm : ‖π p.1.1 w - π p.2.1 w‖ = ‖π (p.1.1⁻¹ * p.2.1) w - w‖ := by
      calc ‖π p.1.1 w - π p.2.1 w‖ = ‖π p.2.1 w - π p.1.1 w‖ := norm_sub_rev _ _
        _ = ‖π p.1.1 (π (p.1.1⁻¹ * p.2.1) w - w)‖ := by rw [h1]
        _ = ‖π (p.1.1⁻¹ * p.2.1) w - w‖ := hunit.norm_map _ _
    rw [hnorm]

private lemma spectral_gap_amplification {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H)
    (hsa : IsSelfAdjoint A) (hpos : ∀ v : H, 0 ≤ (⟪A v, v⟫_ℂ).re)
    (hker : ∀ v : H, A v = 0 → v = 0) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ w : H, c * (⟪A w, w⟫_ℂ).re ≤ ‖A w‖ ^ 2) :
    ∀ v : H, c * ‖v‖ ^ 2 ≤ (⟪A v, v⟫_ℂ).re := by
  have hadj : ContinuousLinearMap.adjoint A = A := hsa
  have hinner_sa : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  have hrange : ∀ u : H, c * ‖A u‖ ^ 2 ≤ (⟪A (A u), A u⟫_ℂ).re := by
    intro u
    set a₁ : ℝ := (⟪A u, u⟫_ℂ).re
    set a₂ : ℝ := ‖A u‖ ^ 2
    set a₃ : ℝ := (⟪A (A u), A u⟫_ℂ).re
    have ha₁ : 0 ≤ a₁ := hpos u
    have ha₂ : 0 ≤ a₂ := sq_nonneg _
    have ha₃ : 0 ≤ a₃ := hpos (A u)
    have hpoly : ∀ t : ℝ, 0 ≤ a₃ + 2 * t * a₂ + t ^ 2 * a₁ := fun t ↦ by
      have h0 := hpos (A u + (t : ℂ) • u)
      have hexp : (⟪A (A u + (t : ℂ) • u), A u + (t : ℂ) • u⟫_ℂ).re =
          a₃ + 2 * t * a₂ + t ^ 2 * a₁ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, hinner_sa (A u) u]
        have hself : (⟪A u, A u⟫_ℂ).re = a₂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp [a₂, ← Complex.ofReal_pow]
        simp only [Complex.add_re, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hself, a₁, a₃]; ring
      linarith
    have hdisc : a₂ ^ 2 ≤ a₁ * a₃ := by
      by_cases h1 : a₁ = 0
      · have h2 : a₂ = 0 := by
          by_contra hne
          have hpos2 : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm hne)
          have hneg := hpoly (-(a₃ + 1) / (2 * a₂))
          rw [h1, mul_zero, add_zero] at hneg
          have hsimp : 2 * (-(a₃ + 1) / (2 * a₂)) * a₂ = -(a₃ + 1) := by field_simp [hpos2.ne']
          linarith
        simp [h1, h2]
      · have hpos1 : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm h1)
        have hmin := hpoly (-a₂ / a₁)
        have hsimp : a₃ + 2 * (-a₂ / a₁) * a₂ + (-a₂ / a₁) ^ 2 * a₁ =
            a₃ - a₂ ^ 2 / a₁ := by field_simp [hpos1.ne']; ring
        rw [hsimp] at hmin
        have hle : a₂ ^ 2 / a₁ ≤ a₃ := by linarith
        rwa [div_le_iff₀ hpos1, mul_comm] at hle
    have hq : c * a₁ ≤ a₂ := hquad u
    by_cases h2 : a₂ = 0
    · simp [h2, ha₃]
    · have hpos2 : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm h2)
      have hmul : c * a₂ ^ 2 ≤ a₂ * a₃ :=
        (mul_le_mul_of_nonneg_left hdisc hc.le).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hq ha₃)
      nlinarith
  let K : Submodule ℂ H := LinearMap.range A.toLinearMap
  have hKorth : Kᗮ = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
    rw [Submodule.mem_orthogonal] at hz
    have h0 : ⟪A (A z), z⟫_ℂ = 0 := hz (A (A z)) ⟨A z, rfl⟩
    rw [hinner_sa (A z) z, inner_self_eq_zero] at h0
    exact hker z h0
  have hdense : Dense (K : Set H) := fun v ↦ by
    have hcl_orth : K.topologicalClosureᗮ = ⊥ :=
      le_bot_iff.mp ((Submodule.orthogonal_le K.le_topologicalClosure).trans hKorth.le)
    have hcl : K.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal K.topologicalClosure, hcl_orth,
        Submodule.bot_orthogonal_eq_top]
    have hv : v ∈ (K.topologicalClosure : Set H) := by rw [hcl]; trivial
    exact hv
  intro v
  have hclosed : IsClosed {x : H | c * ‖x‖ ^ 2 ≤ (⟪A x, x⟫_ℂ).re} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (Complex.continuous_re.comp (A.continuous.inner continuous_id))
  have hsub : (K : Set H) ⊆ {x : H | c * ‖x‖ ^ 2 ≤ (⟪A x, x⟫_ℂ).re} := by
    rintro _ ⟨u, rfl⟩; exact hrange u
  exact (closure_minimal hsub hclosed) (hdense v)

/-- **Garland–Żuk Sharp Kazhdan Pair Bound**: if a finite symmetric generating set `S` (with
`1 ∉ S` and positive link degrees) satisfies `HasLinkSpectralGap S h1 hsym lam` with `1/2 < lam`,
then `(S, √(2 * (2 - 1 / lam)))` is a Kazhdan pair for `G`. -/
theorem zuk_linkSpectralGap_isKazhdanPair_sharp {G : Type u} [Group G] (S : Finset G)
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hdeg : ∀ s ∈ S, 0 < linkDeg S s) {lam : ℝ} (hgap : HasLinkSpectralGap S h1 hsym lam)
    (hlam : (1 / 2 : ℝ) < lam) :
    IsKazhdanPair G S (Real.sqrt (2 * (2 - 1 / lam))) := by
  classical
  have hlam_pos : 0 < lam := by linarith
  have hc_pos : 0 < 2 - 1 / lam := by
    have hinv : 1 / lam < 2 := by rw [div_lt_iff₀ hlam_pos]; linarith
    linarith
  have hε_pos : 0 < Real.sqrt (2 * (2 - 1 / lam)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [isKazhdanPair_iff]
  refine ⟨hε_pos, fun H _ _ _ π hunit ⟨ξ, hξ1, hξS⟩ ↦ ?_⟩
  by_cases hS : S.Nonempty
  · by_contra hnoinv
    have hinv_bot : π.invariants = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      by_contra hv0
      exact hnoinv ⟨v, hv0, hv⟩
    -- Link degree weights `μ s = deg(s) / M`
    let M : ℝ := ∑ s : S, (linkDeg S s.1 : ℝ)
    have hM_pos : 0 < M := by
      obtain ⟨s₀, hs₀⟩ := hS
      have hterm : 0 < (linkDeg S s₀ : ℝ) := Nat.cast_pos.mpr (hdeg s₀ hs₀)
      exact Finset.sum_pos' (fun s _ ↦ Nat.cast_nonneg _)
        ⟨⟨s₀, hs₀⟩, Finset.mem_univ _, hterm⟩
    let μ : S → ℝ := fun s ↦ (linkDeg S s.1 : ℝ) / M
    have hμ_pos : ∀ s : S, 0 < μ s := fun s ↦
      div_pos (Nat.cast_pos.mpr (hdeg s.1 s.2)) hM_pos
    have hμ_sum : ∑ s : S, μ s = 1 := by
      simp only [μ, ← Finset.sum_div]
      exact div_self hM_pos.ne'
    -- Markov operator `P` and Laplacian `A = 1 - P`
    let P : H →L[ℂ] H := ∑ s : S, (μ s : ℂ) • π s.1
    let A : H →L[ℂ] H := 1 - P
    have hP_apply : ∀ w : H, P w = ∑ s : S, (μ s : ℂ) • π s.1 w := fun w ↦ by
      simp [P, sum_apply]
    have hA_apply : ∀ w : H, A w = w - P w := fun w ↦ by simp [A]
    -- `P` and `A` are self-adjoint
    have hP_sa : IsSelfAdjoint P := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
      simp only [hP_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      refine Finset.sum_bij (fun s _ ↦ ⟨s.1⁻¹, hsym _ s.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun s₁ _ s₂ _ h ↦ Subtype.ext (inv_injective (congrArg Subtype.val h)))
        (fun s _ ↦ ⟨⟨s.1⁻¹, hsym _ s.2⟩, Finset.mem_univ _, Subtype.ext (inv_inv s.1)⟩) ?_
      intro s _
      have hμinv : μ ⟨s.1⁻¹, hsym _ s.2⟩ = μ s := by simp [μ, linkDeg_inv]
      rw [hμinv, hunit.inner_map_left]
    have hA_sa : IsSelfAdjoint A := IsSelfAdjoint.sub (IsSelfAdjoint.one _) hP_sa
    -- Quadratic form identity: `Re ⟪A w, w⟫ = (1/2) ∑ μ(s) ‖π(s) w - w‖²`
    have hquad_id : ∀ w : H, (⟪A w, w⟫_ℂ).re =
        (1 / 2 : ℝ) * ∑ s : S, μ s * ‖π s.1 w - w‖ ^ 2 := by
      intro w
      have hterm : ∀ s : S, μ s * ‖π s.1 w - w‖ ^ 2 =
          2 * μ s * ‖w‖ ^ 2 - 2 * μ s * (⟪π s.1 w, w⟫_ℂ).re := by
        intro s
        rw [norm_sub_sq (𝕜 := ℂ), hunit.norm_map, RCLike.re_to_complex]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hPinner : (⟪P w, w⟫_ℂ).re = ∑ s : S, μ s * (⟪π s.1 w, w⟫_ℂ).re := by
        simp only [hP_apply, sum_inner, inner_smul_left, Complex.conj_ofReal,
          Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hAinner : (⟪A w, w⟫_ℂ).re = ‖w‖ ^ 2 - (⟪P w, w⟫_ℂ).re := by
        rw [hA_apply, inner_sub_left, Complex.sub_re, inner_self_eq_norm_sq_to_K]
        simp [← Complex.ofReal_pow]
      rw [hAinner, hPinner]
      have hfactor : ∑ s : S, 2 * μ s * (⟪π s.1 w, w⟫_ℂ).re =
          2 * ∑ s : S, μ s * (⟪π s.1 w, w⟫_ℂ).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      have hfactor2 : ∑ s : S, 2 * μ s * ‖w‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
        have : ∑ s : S, 2 * μ s * ‖w‖ ^ 2 = (∑ s : S, μ s) * (2 * ‖w‖ ^ 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ by ring
        rw [this, hμ_sum, one_mul]
      linarith
    have hA_nonneg : ∀ w : H, 0 ≤ (⟪A w, w⟫_ℂ).re := fun w ↦ by
      rw [hquad_id]
      exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ_pos s).le (sq_nonneg _))
    -- `ker A = ⊥` since `S` generates `G` and `π.invariants = ⊥`
    have hA_ker : ∀ w : H, A w = 0 → w = 0 := by
      intro w hAw
      have hsum0 : ∑ s : S, μ s * ‖π s.1 w - w‖ ^ 2 = 0 := by
        have h0 := hquad_id w
        rw [hAw, inner_zero_left, Complex.zero_re] at h0
        linarith
      have hfixS : ∀ s ∈ S, π s w = w := by
        intro s hs
        have hterm0 : μ ⟨s, hs⟩ * ‖π s w - w‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
            mul_nonneg (hμ_pos t).le (sq_nonneg _)).mp hsum0 ⟨s, hs⟩ (Finset.mem_univ _)
        rcases mul_eq_zero.mp hterm0 with hμ0 | hnorm0
        · exact absurd hμ0 (hμ_pos ⟨s, hs⟩).ne'
        · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have hwinv : w ∈ π.invariants := by
        rw [ContRepresentation.mem_invariants]
        intro g
        have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; trivial
        refine Subgroup.closure_induction (fun s hs ↦ hfixS s hs) (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_mul, mul_apply_eq_comp, hb, ha])
          (fun a _ ha ↦ by
            have := congrArg (π a⁻¹) ha
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at this
            exact this.symm) hg
      rw [hinv_bot] at hwinv
      exact hwinv
    -- Main Żuk quadratic bound: `(2 - 1 / lam) * Re ⟪A w, w⟫ ≤ ‖A w‖²`
    have hZuk_quad : ∀ w : H, (2 - 1 / lam) * (⟪A w, w⟫_ℂ).re ≤ ‖A w‖ ^ 2 := by
      intro w
      let f : S → H := fun s ↦ π s.1 w - P w
      have hf_mean : ∑ s : S, (linkDeg S s.1 : ℂ) • f s = 0 := by
        have h1 : ∑ s : S, (linkDeg S s.1 : ℂ) • π s.1 w = (M : ℂ) • P w := by
          rw [hP_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_smul]
          congr 1
          simp only [μ, Complex.ofReal_div, Complex.ofReal_natCast]
          have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
          field_simp [hMc]
        have h2 : ∑ s : S, (linkDeg S s.1 : ℂ) • P w = (M : ℂ) • P w := by
          rw [← Finset.sum_smul]
          congr 1
          simp [M]
        simp only [f, smul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
      have hvec := vector_linkSpectralGap hgap f hf_mean
      -- Simplify LHS: `∑ deg(s) ‖π(s) w - P w‖² = M * (‖w‖² - ‖P w‖²)`
      have hLHS_f : ∑ s : S, (linkDeg S s.1 : ℝ) * ‖f s‖ ^ 2 = M * (‖w‖ ^ 2 - ‖P w‖ ^ 2) := by
        have hμ_f : ∑ s : S, μ s * ‖f s‖ ^ 2 = ‖w‖ ^ 2 - ‖P w‖ ^ 2 := by
          have hterm : ∀ s : S, μ s * ‖π s.1 w - P w‖ ^ 2 =
              μ s * ‖w‖ ^ 2 - 2 * μ s * (⟪π s.1 w, P w⟫_ℂ).re + μ s * ‖P w‖ ^ 2 := by
            intro s
            rw [norm_sub_sq (𝕜 := ℂ), hunit.norm_map, RCLike.re_to_complex]
            ring
          simp_rw [f, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hμ_sum, one_mul]
          have hPnorm : ∑ s : S, 2 * μ s * (⟪π s.1 w, P w⟫_ℂ).re = 2 * ‖P w‖ ^ 2 := by
            have h1 : (⟪P w, P w⟫_ℂ).re = ∑ s : S, μ s * (⟪π s.1 w, P w⟫_ℂ).re := by
              simp only [hP_apply, sum_inner, inner_smul_left, Complex.conj_ofReal,
                Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero]
            have h2 : (⟪P w, P w⟫_ℂ).re = ‖P w‖ ^ 2 := by
              rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
            have h3 : ∑ s : S, 2 * μ s * (⟪π s.1 w, P w⟫_ℂ).re =
                2 * ∑ s : S, μ s * (⟪π s.1 w, P w⟫_ℂ).re := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
            linarith
          linarith
        calc ∑ s : S, (linkDeg S s.1 : ℝ) * ‖f s‖ ^ 2
            = M * ∑ s : S, μ s * ‖f s‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp only [μ]; field_simp [hM_pos.ne']
          _ = M * (‖w‖ ^ 2 - ‖P w‖ ^ 2) := by rw [hμ_f]
      -- Simplify RHS: `(1/2) ∑_{s ~ t} ‖π(s) w - π(t) w‖² = M * Re ⟪A w, w⟫`
      have hRHS_f : (1 / 2 : ℝ) * (∑ s : S, ∑ t : S,
            if (linkGraph S h1 hsym).Adj s t then ‖f s - f t‖ ^ 2 else 0) =
          M * (⟪A w, w⟫_ℂ).re := by
        have hsub : ∀ s t : S, f s - f t = π s.1 w - π t.1 w := fun s t ↦ by
          simp [f]
        simp_rw [hsub]
        rw [double_sum_link_reindex π hunit w, hquad_id w]
        have hM_mul : M * ((1 / 2 : ℝ) * ∑ u : S, μ u * ‖π u.1 w - w‖ ^ 2) =
            (1 / 2 : ℝ) * ∑ u : S, (linkDeg S u.1 : ℝ) * ‖π u.1 w - w‖ ^ 2 := by
          rw [← mul_assoc, mul_comm M (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [μ]; field_simp [hM_pos.ne']
        exact hM_mul.symm
      rw [hLHS_f, hRHS_f] at hvec
      have hkey : lam * (‖w‖ ^ 2 - ‖P w‖ ^ 2) ≤ (⟪A w, w⟫_ℂ).re := by
        have h1 : M * (lam * (‖w‖ ^ 2 - ‖P w‖ ^ 2)) ≤ M * (⟪A w, w⟫_ℂ).re := by linarith
        exact le_of_mul_le_mul_left h1 hM_pos
      -- Express `‖w‖² - ‖P w‖² = 2 * Re ⟪A w, w⟫ - ‖A w‖²`
      have hdiff_sq : ‖w‖ ^ 2 - ‖P w‖ ^ 2 = 2 * (⟪A w, w⟫_ℂ).re - ‖A w‖ ^ 2 := by
        have hPw : P w = w - A w := by rw [hA_apply]; abel
        rw [hPw, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
        have hsym_re : (⟪w, A w⟫_ℂ).re = (⟪A w, w⟫_ℂ).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        linarith
      rw [hdiff_sq] at hkey
      have hdiv : 2 * (⟪A w, w⟫_ℂ).re - ‖A w‖ ^ 2 ≤ (1 / lam) * (⟪A w, w⟫_ℂ).re := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam_pos]
        linarith
      linarith
    -- Amplify the quadratic inequality to a uniform spectral gap on all of `H`
    have hgap_all := spectral_gap_amplification A hA_sa hA_nonneg hA_ker hc_pos hZuk_quad
    have hξ_gap := hgap_all ξ
    rw [hξ1, one_pow, mul_one, hquad_id ξ] at hξ_gap
    have hstrict : ∑ s : S, μ s * ‖π s.1 ξ - ξ‖ ^ 2 < 2 * (2 - 1 / lam) := by
      have hterm : ∀ s : S, μ s * ‖π s.1 ξ - ξ‖ ^ 2 < μ s * (2 * (2 - 1 / lam)) := by
        intro s
        have hlt := hξS s.1 s.2
        have hnn_sqrt : 0 ≤ Real.sqrt (2 * (2 - 1 / lam)) := Real.sqrt_nonneg _
        have hsq : ‖π s.1 ξ - ξ‖ ^ 2 < 2 * (2 - 1 / lam) := by
          calc ‖π s.1 ξ - ξ‖ ^ 2
              < (Real.sqrt (2 * (2 - 1 / lam))) ^ 2 :=
                sq_lt_sq' (by linarith [norm_nonneg (π s.1 ξ - ξ), hnn_sqrt]) hlt
            _ = 2 * (2 - 1 / lam) := Real.sq_sqrt (by positivity)
        exact mul_lt_mul_of_pos_left hsq (hμ_pos s)
      have hne : (Finset.univ : Finset S).Nonempty := by
        obtain ⟨s₀, hs₀⟩ := hS
        exact ⟨⟨s₀, hs₀⟩, Finset.mem_univ _⟩
      calc ∑ s : S, μ s * ‖π s.1 ξ - ξ‖ ^ 2
          < ∑ s : S, μ s * (2 * (2 - 1 / lam)) :=
            Finset.sum_lt_sum_of_nonempty hne fun s _ ↦ hterm s
        _ = (∑ s : S, μ s) * (2 * (2 - 1 / lam)) := (Finset.sum_mul _ _ _).symm
        _ = 2 * (2 - 1 / lam) := by rw [hμ_sum, one_mul]
    linarith
  · -- Degenerate case `S = ∅`: since `closure S = ⊤`, `G` is trivial so `ξ` is `G`-invariant
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hGtriv : ∀ g : G, g = 1 := fun g ↦ by
      have hg : g ∈ Subgroup.closure (∅ : Set G) := by
        rw [Finset.coe_empty] at hgen
        rw [hgen]
        trivial
      simpa using hg
    refine ⟨ξ, fun h0 ↦ by simp [h0] at hξ1, ?_⟩
    rw [ContRepresentation.mem_invariants]
    intro g
    rw [hGtriv g, map_one, one_apply_eq_self]

/-- **Garland–Żuk Spectral Criterion**: if a finite symmetric generating set `S` (with `1 ∉ S`
and positive link degrees) has link spectral gap `lam > 1/2`, then `(S, √(2 - 1 / lam))` is a
Kazhdan pair and `G` has Kazhdan's Property `(T)`. -/
theorem zuk_linkSpectralGap_implies_propertyT {G : Type u} [Group G] (S : Finset G)
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hdeg : ∀ s ∈ S, 0 < linkDeg S s) {lam : ℝ} (hgap : HasLinkSpectralGap S h1 hsym lam)
    (hlam : (1 / 2 : ℝ) < lam) :
    IsKazhdanPair G S (Real.sqrt (2 - 1 / lam)) ∧ HasKazhdanPropertyT G := by
  have hsharp := zuk_linkSpectralGap_isKazhdanPair_sharp S h1 hsym hgen hdeg hgap hlam
  have hc_pos : 0 < 2 - 1 / lam := by
    have hlam_pos : 0 < lam := by linarith
    have hinv : 1 / lam < 2 := by rw [div_lt_iff₀ hlam_pos]; linarith
    linarith
  have hkp : IsKazhdanPair G S (Real.sqrt (2 - 1 / lam)) :=
    hsharp.mono_eps (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_le_sqrt (by linarith))
  exact ⟨hkp, hkp.hasKazhdanPropertyT⟩

/-! ### Section 7: Concrete Non-Vacuity Witness for Żuk's Criterion -/

/-- The generating set `S = {1, 2, 3}` of `Multiplicative (ZMod 4)` whose link graph is `K₃`. -/
def zmod4GenSet : Finset (Multiplicative (ZMod 4)) :=
  Finset.univ.erase 1

/-- Definitional unfolding of `zmod4GenSet`. -/
theorem zmod4GenSet_def : zmod4GenSet = Finset.univ.erase (1 : Multiplicative (ZMod 4)) := by rfl

/-- Membership characterization of `zmod4GenSet`. -/
@[simp, grind =]
theorem mem_zmod4GenSet_iff {g : Multiplicative (ZMod 4)} :
    g ∈ zmod4GenSet ↔ g ≠ 1 := by
  simp [zmod4GenSet]

/-- `1` does not belong to `zmod4GenSet`. -/
theorem one_notMem_zmod4GenSet : (1 : Multiplicative (ZMod 4)) ∉ zmod4GenSet := by simp

/-- `zmod4GenSet` is closed under inversion. -/
theorem inv_mem_zmod4GenSet {s : Multiplicative (ZMod 4)} (hs : s ∈ zmod4GenSet) :
    s⁻¹ ∈ zmod4GenSet := by
  simp only [mem_zmod4GenSet_iff] at hs ⊢; exact inv_ne_one.mpr hs

private lemma zmod4GenSet_card : zmod4GenSet.card = 3 := by
  rw [zmod4GenSet_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; decide

private lemma linkDeg_zmod4GenSet {s : Multiplicative (ZMod 4)} (hs : s ∈ zmod4GenSet) :
    linkDeg zmod4GenSet s = 2 := by
  rw [linkDeg_eq_card_filter]
  have hfilt : (zmod4GenSet.filter fun t ↦ s⁻¹ * t ∈ zmod4GenSet) = zmod4GenSet.erase s := by
    ext t; simp only [Finset.mem_filter, Finset.mem_erase, mem_zmod4GenSet_iff]
    exact ⟨fun ⟨ht1, hst⟩ ↦ ⟨fun hts ↦ hst (by simp [hts]), ht1⟩,
      fun ⟨hts, ht1⟩ ↦ ⟨ht1, fun h ↦ hts (inv_mul_eq_one.mp h).symm⟩⟩
  rw [hfilt, Finset.card_erase_of_mem hs, zmod4GenSet_card]

/-- Concrete non-vacuity witness for `HasLinkSpectralGap`: on `Multiplicative (ZMod 4)` with
`S = {1, 2, 3}`, the link graph is `K₃` with uniform degree `2` and normalized spectral gap
`λ = 3 / 2`. -/
theorem hasLinkSpectralGap_zmod4GenSet :
    HasLinkSpectralGap zmod4GenSet one_notMem_zmod4GenSet (fun _ h ↦ inv_mem_zmod4GenSet h)
      (3 / 2 : ℝ) := by
  classical
  rw [hasLinkSpectralGap_iff]
  intro φ hmean
  have hdeg_s : ∀ s : zmod4GenSet, (linkDeg zmod4GenSet s.1 : ℝ) = 2 := fun s ↦ by
    rw [linkDeg_zmod4GenSet s.2]; norm_num
  simp_rw [hdeg_s] at hmean ⊢
  have hsum0 : ∑ s : zmod4GenSet, φ s = 0 := by rw [← Finset.mul_sum] at hmean; linarith
  have hadj : ∀ s t : zmod4GenSet,
      (linkGraph zmod4GenSet one_notMem_zmod4GenSet
        (fun _ h ↦ inv_mem_zmod4GenSet h)).Adj s t ↔ s ≠ t :=
    fun s t ↦ by
      simp only [linkGraph_adj_iff, mem_zmod4GenSet_iff, ne_eq, Subtype.ext_iff]
      exact ⟨fun h hst ↦ h (by simp [hst]), fun hst h ↦ hst (inv_mul_eq_one.mp h)⟩
  have hrhs_eq : (∑ s : zmod4GenSet, ∑ t : zmod4GenSet,
        if (linkGraph zmod4GenSet one_notMem_zmod4GenSet
          (fun _ h ↦ inv_mem_zmod4GenSet h)).Adj s t then (φ s - φ t) ^ 2 else 0) =
      ∑ s : zmod4GenSet, ∑ t : zmod4GenSet, (φ s - φ t) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hadj]; split_ifs with h
    · rfl
    · push Not at h; rw [h, sub_self, zero_pow two_ne_zero]
  rw [hrhs_eq]
  have hcard : (Fintype.card zmod4GenSet : ℝ) = 3 := by
    have hc : Fintype.card zmod4GenSet = 3 := by rw [Fintype.card_coe, zmod4GenSet_card]
    exact_mod_cast hc
  have hexpand : (∑ s : zmod4GenSet, ∑ t : zmod4GenSet, (φ s - φ t) ^ 2) =
      2 * (Fintype.card zmod4GenSet : ℝ) * (∑ s : zmod4GenSet, (φ s) ^ 2) -
        2 * (∑ s : zmod4GenSet, φ s) ^ 2 := by
    have hterm : ∀ s t : zmod4GenSet,
        (φ s - φ t) ^ 2 = (φ s) ^ 2 - 2 * (φ s * φ t) + (φ t) ^ 2 := fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  rw [hexpand, hcard, hsum0, ← Finset.mul_sum]; linarith

/-- Concrete non-vacuity witness for `zuk_linkSpectralGap_implies_propertyT`: on
`Multiplicative (ZMod 4)` with `S = {1, 2, 3}`, every link vertex has degree `2`, the link graph
is `K₃` with spectral gap `λ = 3/2 > 1/2`, and Żuk's criterion yields a Kazhdan pair and
Property `(T)`. -/
theorem zuk_witness_zmod4 :
    IsKazhdanPair (Multiplicative (ZMod 4)) zmod4GenSet (Real.sqrt (2 - 1 / (3 / 2 : ℝ))) ∧
      HasKazhdanPropertyT (Multiplicative (ZMod 4)) := by
  have hgen : Subgroup.closure (zmod4GenSet : Set (Multiplicative (ZMod 4))) = ⊤ := by
    refine eq_top_iff.mpr fun g _ ↦ ?_
    by_cases hg : g = 1
    · subst hg; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp [hg])
  have hdeg : ∀ s ∈ zmod4GenSet, 0 < linkDeg zmod4GenSet s := fun s hs ↦ by
    rw [linkDeg_zmod4GenSet hs]; decide
  exact zuk_linkSpectralGap_implies_propertyT zmod4GenSet one_notMem_zmod4GenSet
    (fun _ h ↦ inv_mem_zmod4GenSet h) hgen hdeg hasLinkSpectralGap_zmod4GenSet (by norm_num)

end PaperLib.GroupTheory.KazhdanPropertyT
