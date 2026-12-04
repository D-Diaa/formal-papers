module

public import PaperLib.GroupTheory.KazhdanConstant.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

/-!
# Exact Finite-Group Kazhdan Constants, First Cohomology, and Affine Rigidity

Develops quantitative and cohomological Kazhdan Property `(T)` theory on canonical
`PaperLib.GroupTheory.KazhdanConstant.Basic`,
`PaperLib.Analysis.CompletelyMonotone.Schoenberg`, and `TauCeti` unitary representation and GNS
carriers:

1. **Exact Finite-Group Kazhdan Constants** (`kazhdanConstant_univ_finite_exact`,
   `sqrt_two_lt_kazhdanConstant_univ_finite`, `isKazhdanPair_finite_univ_sharp`,
   `hasKazhdanPropertyT_finite`, `kazhdanConstant_zmod_two_univ`,
   `kazhdanConstant_zmod_three_univ`):
   exact formula `κ(G, G) = √(2 |G| / (|G| - 1))` for every nontrivial finite group `G`.
2. **Cross-Universe Surjective Monotonicity & Permanence** (`isKazhdanPair_of_univ`,
   `kazhdanConstant_le_of_surjective`, `hasKazhdanPropertyT_quotient_and_finiteIndex`,
   `kazhdanPropertyT_implies_finitelyGenerated`):
   GNS universe transfer, surjective monotonicity `κ(G, S) ≤ κ(Q, φ '' S)` across independent
   universes `u, v`, quotient and finite-index permanence, and Kazhdan finite generation.
3. **First Cohomology `H¹(G, π)`, Circumcenter, & Rigidity** (`OneCocycles`, `OneCoboundaries`,
   `FirstCohomology`, `subsingleton_firstCohomology_iff`,
   `unique_circumcenter_of_nonempty_isBounded`, `kazhdanT_implies_affineFixedPoint`,
   `kazhdanT_implies_zeroFirstCohomology_boundedOrbit`, `no_nontrivial_hom_to_int_of_kazhdanT`,
   `no_nontrivial_addHom_to_int_of_kazhdanT`, `kazhdanPropertyT_implies_finite_abelianization`):
   Bruhat–Tits circumcenter uniqueness, cross-universe Delorme–Guichardet affine fixed-point and
   `H¹(G, π) = 0` theorems via Schoenberg's kernel and TauCeti GNS, `ℤ`-homomorphism obstructions,
   and finiteness of `Abelianization G`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.GroupTheory.WagnerKazhdanWreath

open ContRepresentation Filter Topology
open scoped InnerProductSpace NNReal ENNReal ComplexOrder

universe u v

/-! ### Section 0: Canonical Property `(T)` Aliases -/

/-- Quantitative Kazhdan constant `κ(G, S)` of a discrete group `G` relative to `S ⊆ G`. -/
noncomputable abbrev kazhdanConstant (G : Type u) [Group G] (S : Set G) : ℝ :=
  Group.kazhdanConstant G S

/-- Canonical Kazhdan pair predicate `(Q, ε)` with `0 < ε` on `⊤ ≤ G`. -/
abbrev IsKazhdanPair (G : Type u) [Group G] (Q : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧ (⊤ : Subgroup G).IsKazhdanPair.{u} Q ε

/-- Canonical Kazhdan Property `(T)` predicate `(⊤ : Subgroup G).RelativePropertyT.{u}`. -/
abbrev HasKazhdanPropertyT (G : Type u) [Group G] : Prop := (⊤ : Subgroup G).RelativePropertyT.{u}

/-- Unitary-representation characterization of `IsKazhdanPair`. -/
theorem isKazhdanPair_iff {G : Type u} [Group G] {Q : Finset G} {ε : ℝ} :
    IsKazhdanPair G Q ε ↔ 0 < ε ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : ContRepresentation ℂ G H), ρ.IsUnitary →
        (∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ q ∈ Q, ‖ρ q ξ - ξ‖ < ε) → ∃ v : H, v ≠ 0 ∧ v ∈ ρ.invariants := by
  have htop : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (ρ : ContRepresentation ℂ G H) (v : H),
      v ∈ (ρ.restrict (⊤ : Subgroup G).subtype).invariants ↔ v ∈ ρ.invariants := fun ρ v ↦
    ⟨fun hv g ↦ hv ⟨g, Subgroup.mem_top g⟩, fun hv ⟨g, _⟩ ↦ hv g⟩
  simp only [IsKazhdanPair, Subgroup.isKazhdanPair_def, htop]

/-- Kazhdan-pair characterization of `HasKazhdanPropertyT`. -/
theorem hasKazhdanPropertyT_iff_exists_isKazhdanPair {G : Type u} [Group G] :
    HasKazhdanPropertyT G ↔ ∃ (Q : Finset G) (ε : ℝ), IsKazhdanPair G Q ε := by
  simpa [HasKazhdanPropertyT, IsKazhdanPair] using
    (Subgroup.relativePropertyT_iff_exists_isKazhdanPair.{u, u} (⊤ : Subgroup G))

/-- Equivalence of `kazhdanConstant G S` with `Group.kazhdanConstant G S`. -/
theorem kazhdanConstant_eq (G : Type u) [Group G] (S : Set G) :
    kazhdanConstant G S = Group.kazhdanConstant G S := rfl

private lemma re_inner_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x : V) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

/-! ### Section 1: Exact Finite-Group Kazhdan Constant Formula -/

private def kazhdanSet (G : Type u) [Group G] (S : Set G) : Set ℝ :=
  {r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (π : ContRepresentation ℂ G H), π.IsUnitary ∧ π.invariants = ⊥ ∧
    ∃ ξ : H, ‖ξ‖ = 1 ∧ r = sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S))}

private lemma dispSup_bddAbove {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) (S : Set G)
    (ξ : V) : BddAbove (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S)) :=
  ⟨2 * ‖ξ‖, by
    rintro x (rfl | ⟨s, _, rfl⟩)
    exacts [by positivity, (norm_sub_le _ _).trans_eq (by rw [hπ.norm_map, two_mul])]⟩

private lemma kazhdanSet_bddBelow (G : Type u) [Group G] (S : Set G) :
    BddBelow (kazhdanSet G S) :=
  ⟨0, fun _ ⟨_, _, _, _, _, hπ, _, ξ, _, hr⟩ ↦
    hr ▸ le_csSup (dispSup_bddAbove hπ S ξ) (Set.mem_insert 0 _)⟩

private noncomputable def permRepLI {G α : Type u} [Group G] [MulAction G α] (g : G) :
    lp (fun _ : α ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : α ↦ ℂ) 2 where
  toFun f := ⟨fun x ↦ f (g⁻¹ • x), memℓp_gen
    (((MulAction.toPerm g⁻¹).hasSum_iff.mpr (lp.hasSum_norm (by norm_num) f)).summable)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f :=
    Real.rpow_left_injOn (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal).ne' (norm_nonneg _)
      (norm_nonneg _) ((lp.hasSum_norm (by norm_num) _).unique
        ((MulAction.toPerm g⁻¹).hasSum_iff.mpr (lp.hasSum_norm (by norm_num) f)))

private noncomputable def permRepLp (G α : Type u) [Group G] [MulAction G α] :
    ContRepresentation ℂ G (lp (fun _ : α ↦ ℂ) 2) := ContRepresentation.ofMonoidHom
  { toFun := fun g ↦ (permRepLI g).toContinuousLinearMap
    map_one' := by ext f x; change f ((1 : G)⁻¹ • x) = f x; simp
    map_mul' := fun g₁ g₂ ↦ by
      ext f x; change f ((g₁ * g₂)⁻¹ • x) = f (g₂⁻¹ • (g₁⁻¹ • x)); simp [mul_smul] }

private lemma isUnitary_permRepLp (G α : Type u) [Group G] [MulAction G α] :
    (permRepLp G α).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦ (permRepLI g).norm_map f

private lemma kazhdanSet_nonempty (G : Type u) [Group G] [Nontrivial G] (S : Set G) :
    (kazhdanSet G S).Nonempty := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G); let ρ := permRepLp G G; have hρ := isUnitary_permRepLp G G
  let v : lp (fun _ : G ↦ ℂ) 2 := lp.single 2 1 1 - lp.single 2 g₀ 1
  have hv_orth : v ∈ ρ.invariantsᗮ := (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
    have hwg := congrArg (fun u : lp (fun _ : G ↦ ℂ) 2 ↦ u g₀) (hw g₀)
    change w (g₀⁻¹ * g₀) = w g₀ at hwg; rw [inv_mul_cancel] at hwg
    rw [inner_sub_right, lp.inner_single_right, lp.inner_single_right, hwg, sub_self]
  have : CompleteSpace (ρ.invariantsᗮ : Type u) :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  let v' : ρ.invariantsᗮ := ⟨v, hv_orth⟩
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, hρ.invariantsOrthogonal,
    hρ.isUnitary_invariantsOrthogonal, hρ.invariants_invariantsOrthogonal, (‖v'‖ : ℂ)⁻¹ • v',
    norm_smul_inv_norm fun h ↦ by
      have h1 := congrArg (fun u : lp (fun _ : G ↦ ℂ) 2 ↦ u 1) (congrArg Subtype.val h)
      simp [v, v', lp.single_apply, Ne.symm hg₀] at h1, rfl⟩

/-- **Exact Finite-Group Kazhdan Constant Formula**: `κ(G, G) = √(2 |G| / (|G| - 1))`. -/
theorem kazhdanConstant_univ_finite_exact (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    kazhdanConstant G Set.univ = Real.sqrt (2 * (Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [kazhdanConstant_eq, Group.kazhdanConstant_def, Nat.card_eq_fintype_card]
  let n : ℝ := (Fintype.card G : ℝ)
  have hn_gt : (1 : ℝ) < n := by dsimp only [n]; exact_mod_cast Fintype.one_lt_card (α := G)
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  refine le_antisymm ?_ (le_csInf (kazhdanSet_nonempty G Set.univ) ?_)
  · let ρ := permRepLp G G; have hρ : ρ.IsUnitary := isUnitary_permRepLp G G
    let δ : G → lp (fun _ : G ↦ ℂ) 2 := fun g ↦ lp.single 2 g (1 : ℂ)
    let u : lp (fun _ : G ↦ ℂ) 2 := ∑ g : G, δ g
    let v : lp (fun _ : G ↦ ℂ) 2 := δ 1 - ((n⁻¹ : ℝ) : ℂ) • u
    have hv_orth : v ∈ ρ.invariantsᗮ := (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
      have hconst (g : G) : w g = w 1 := by
        have h := congrArg (fun f : lp (fun _ : G ↦ ℂ) 2 ↦ f g) (hw g)
        change w (g⁻¹ * g) = w g at h; rwa [inv_mul_cancel, eq_comm] at h
      have hwu : ⟪w, u⟫_ℂ = (n : ℂ) * ⟪w, δ 1⟫_ℂ := by
        simp only [u, inner_sum]
        simp_rw [show ∀ g : G, ⟪w, δ g⟫_ℂ = ⟪w, δ 1⟫_ℂ from fun g ↦ by
          rw [lp.inner_single_right, lp.inner_single_right, hconst g]]
        simp [Finset.sum_const, n]
      rw [inner_sub_right, inner_smul_right, hwu, Complex.ofReal_inv, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn_pos.ne'), one_mul, sub_self]
    have hδ (x y : G) : ⟪δ x, δ y⟫_ℂ = if x = y then 1 else 0 := by
      rw [lp.inner_single_left]; simp [δ, lp.single_apply, Pi.single_apply]
    have hδu (x : G) : ⟪δ x, u⟫_ℂ = 1 := by simp [u, inner_sum, hδ]
    have hv_sq : ‖v‖ ^ 2 = (n - 1) / n := by
      have huu : ⟪u, u⟫_ℂ = (n : ℂ) := by
        rw [show ⟪u, u⟫_ℂ = ∑ g : G, ⟪δ g, u⟫_ℂ by simp only [u, sum_inner]]; simp [hδu, n]
      rw [← re_inner_self, show ⟪v, v⟫_ℂ = 1 - ((n⁻¹ : ℝ) : ℂ) by
        simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hδ, hδu,
          show ∀ x, ⟪u, δ x⟫_ℂ = 1 from fun x ↦ by rw [← inner_conj_symm, hδu x, map_one],
          huu, ↓reduceIte, mul_one, Complex.ofReal_inv]
        field_simp [Complex.ofReal_ne_zero.mpr hn_pos.ne']; ring]
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; field_simp [hn_pos.ne']
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have : 0 < (n - 1) / n := div_pos hn1_pos hn_pos; linarith [show ‖v‖ ^ 2 = 0 by simp [h0]]
    have hρδ (g x : G) : ρ g (δ x) = δ (g * x) := by
      ext y; change (lp.single (E := fun _ : G ↦ ℂ) 2 x (1 : ℂ)) (g⁻¹ * y) =
        (lp.single (E := fun _ : G ↦ ℂ) 2 (g * x) (1 : ℂ)) y
      simp only [lp.single_apply, Pi.single_apply,
        show (g⁻¹ * y = x) ↔ (y = g * x) from inv_mul_eq_iff_eq_mul]
    have hdiff_sq (g : G) (hg : g ≠ 1) : ‖ρ g v - v‖ ^ 2 = 2 := by
      have hρu : ρ g u = u := by
        simp only [u, map_sum]; exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ hρδ g x
      have hsub : ρ g v - v = δ g - δ 1 := by
        simp only [v, map_sub, map_smul, hρu, hρδ g 1, mul_one]; abel
      rw [hsub, ← re_inner_self, inner_sub_left, inner_sub_right, inner_sub_right, hδ, hδ, hδ, hδ]
      simp [hg, Ne.symm hg]; norm_num
    let H : Type u := ρ.invariantsᗮ
    have : CompleteSpace H := (Submodule.isClosed_orthogonal _).completeSpace_coe
    let v' : H := ⟨v, hv_orth⟩; let ξ : H := (‖v'‖ : ℂ)⁻¹ • v'
    let π := hρ.invariantsOrthogonal; have hπ : π.IsUnitary := hρ.isUnitary_invariantsOrthogonal
    refine (csInf_le (kazhdanSet_bddBelow G Set.univ) ⟨H, inferInstance, inferInstance,
      inferInstance, π, hπ, hρ.invariants_invariantsOrthogonal, ξ,
      norm_smul_inv_norm (fun h ↦ hv_ne (congrArg Subtype.val h)), rfl⟩).trans ?_
    rw [csSup_le_iff (dispSup_bddAbove hπ Set.univ ξ)
      (Set.insert_nonempty _ _), Set.forall_mem_insert, Set.forall_mem_image]
    refine ⟨Real.sqrt_nonneg _, fun g _ ↦ ?_⟩
    by_cases hg : g = 1
    · subst hg; rw [map_one, one_apply_eq_self, sub_self, norm_zero]; exact Real.sqrt_nonneg _
    · have hnorm_eq : ‖π g ξ - ξ‖ = ‖v‖⁻¹ * ‖ρ g v - v‖ := by
        change ‖((π g ξ - ξ : H) : lp (fun _ : G ↦ ℂ) 2)‖ = _
        rw [show ((π g ξ - ξ : H) : lp (fun _ : G ↦ ℂ) 2) = (‖v‖ : ℂ)⁻¹ • (ρ g v - v) by
          simp only [Submodule.coe_sub, π,
            ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply, ξ, Submodule.coe_smul,
            map_smul, ← smul_sub]; rfl,
          norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      rw [← Real.sqrt_sq (norm_nonneg _), show ‖π g ξ - ξ‖ ^ 2 = 2 * n / (n - 1) by
        rw [hnorm_eq, mul_pow, inv_pow, hv_sq, hdiff_sq g hg]; field_simp [hn_pos.ne', hn1_pos.ne']]
  · rintro r ⟨H, _, _, _, π, hπ, hinv, ξ, hξ1, rfl⟩
    have hw_inv : ∑ g : G, π g ξ = 0 := by
      have hmem : ∑ g : G, π g ξ ∈ π.invariants := fun h ↦ by
        rw [map_sum]; exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ by
          rw [← mul_apply_eq_comp, ← map_mul]; rfl
      rwa [hinv, Submodule.mem_bot] at hmem
    have hsum_erase : ∑ g ∈ (Finset.univ : Finset G).erase 1, ‖π g ξ - ξ‖ ^ 2 = 2 * n := by
      have hre : ∑ g : G, RCLike.re ⟪π g ξ, ξ⟫_ℂ = 0 := by
        rw [← map_sum, ← sum_inner, hw_inv, inner_zero_left, map_zero]
      have hsum_sq : ∑ g : G, ‖π g ξ - ξ‖ ^ 2 = 2 * n := by
        simp_rw [show ∀ g : G, ‖π g ξ - ξ‖ ^ 2 = 2 - 2 * RCLike.re ⟪π g ξ, ξ⟫_ℂ from fun g ↦ by
          have hsq := norm_sub_sq (𝕜 := ℂ) (π g ξ) ξ; rw [hπ.norm_map, hξ1] at hsq; linarith,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hre, mul_zero, sub_zero, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]; ring
      have hone : ‖π 1 ξ - ξ‖ ^ 2 = 0 := by simp
      linarith [Finset.add_sum_erase (Finset.univ : Finset G) (fun g ↦ ‖π g ξ - ξ‖ ^ 2)
        (Finset.mem_univ 1)]
    let M : ℝ := sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' Set.univ))
    have hM_nn : 0 ≤ M := le_csSup (dispSup_bddAbove hπ Set.univ ξ) (Set.mem_insert 0 _)
    have hsum_le : ∑ g ∈ (Finset.univ : Finset G).erase 1, ‖π g ξ - ξ‖ ^ 2 ≤ (n - 1) * M ^ 2 :=
      (Finset.sum_le_sum fun g _ ↦ pow_le_pow_left₀ (norm_nonneg _) (le_csSup
        (dispSup_bddAbove hπ Set.univ ξ) (Set.mem_insert_of_mem 0 ⟨g, Set.mem_univ g, rfl⟩))
        2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
          Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one])
    change Real.sqrt (2 * n / (n - 1)) ≤ M
    rw [← Real.sqrt_sq hM_nn]; exact Real.sqrt_le_sqrt ((div_le_iff₀ hn1_pos).mpr (by linarith))

/-- For every nontrivial finite group `G`, `√2 < κ(G, G)` strictly. -/
theorem sqrt_two_lt_kazhdanConstant_univ_finite (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    Real.sqrt 2 < kazhdanConstant G Set.univ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [kazhdanConstant_univ_finite_exact, Nat.card_eq_fintype_card]
  have : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := G)
  exact Real.sqrt_lt_sqrt (by norm_num) ((lt_div_iff₀ (by linarith)).mpr (by linarith))

/-- Sharp finite-group Kazhdan pair `(G, √(2 |G| / (|G| - 1)))`. -/
theorem isKazhdanPair_finite_univ_sharp (G : Type u) [Group G] [Fintype G] [Nontrivial G] :
    IsKazhdanPair G Finset.univ (Real.sqrt (2 * (Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1))) := by
  have : (1 : ℝ) < (Nat.card G : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card (α := G)
  have hpos : 0 < Real.sqrt (2 * (Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  exact ⟨hpos, Group.isKazhdanPair_of_le_kazhdanConstant hpos
    (by rw [Finset.coe_univ]; exact (kazhdanConstant_univ_finite_exact G).ge)⟩

/-- Every finite discrete group has Kazhdan's Property `(T)`. -/
theorem hasKazhdanPropertyT_finite (G : Type u) [Group G] [Finite G] : HasKazhdanPropertyT G :=
  Subgroup.relativePropertyT_top_of_finite

/-- Exact Kazhdan constant `κ(ℤ/2ℤ, ℤ/2ℤ) = 2`. -/
theorem kazhdanConstant_zmod_two_univ :
    kazhdanConstant (Multiplicative (ZMod 2)) Set.univ = 2 := by
  rw [kazhdanConstant_univ_finite_exact, show Nat.card (Multiplicative (ZMod 2)) = 2 by
    rw [Nat.card_eq_fintype_card]; decide]
  norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact Kazhdan constant `κ(ℤ/3ℤ, ℤ/3ℤ) = √3`. -/
theorem kazhdanConstant_zmod_three_univ :
    kazhdanConstant (Multiplicative (ZMod 3)) Set.univ = Real.sqrt 3 := by
  rw [kazhdanConstant_univ_finite_exact, show Nat.card (Multiplicative (ZMod 3)) = 3 by
    rw [Nat.card_eq_fintype_card]; decide]; norm_num

/-! ### Section 2: Cross-Universe Surjective Monotonicity and Permanence Bridges -/

/-- GNS universe transfer for Kazhdan pairs across Hilbert-space universes. -/
theorem isKazhdanPair_of_univ {G : Type u} [Group G] {F : Finset G} {δ : ℝ}
    (hK : (⊤ : Subgroup G).IsKazhdanPair.{u} F δ) : (⊤ : Subgroup G).IsKazhdanPair.{v} F δ := by
  rw [Subgroup.isKazhdanPair_def]; rintro V _ _ _ π hπ ⟨ξ, hξ_norm, hξF⟩
  let φ : G → ℂ := fun g ↦ ⟪ξ, π g ξ⟫_ℂ
  have hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef := hπ.posSemidef_inner_map_inv_mul ξ
  let T : hφ.gnsSpace →ₗᵢ[ℂ] V := hφ.gnsIsometry hπ (fun _ ↦ rfl)
  have hT_one : T (hφ.gnsVector 1) = ξ := by
    change hφ.gnsIsometry hπ (fun _ ↦ rfl) (hφ.gnsVector 1) = ξ
    rw [hφ.gnsIsometry_gnsVector, map_one, one_apply_eq_self]
  obtain ⟨v₀, hv₀_ne, hv₀_inv⟩ := (Subgroup.isKazhdanPair_def (⊤ : Subgroup G) F δ).mp hK
    hφ.gnsSpace hφ.gnsRepresentation hφ.isUnitary_gnsRepresentation
    ⟨hφ.gnsVector 1, by rw [← T.norm_map, hT_one, hξ_norm], fun g hg ↦ by
      rw [← T.norm_map, map_sub, hφ.gnsIsometry_gnsRepresentation, hT_one]; exact hξF g hg⟩
  refine ⟨T v₀, fun h0 ↦ hv₀_ne (T.injective (h0.trans T.map_zero.symm)), fun g ↦ ?_⟩
  change π g.1 (T v₀) = T v₀
  rw [← hφ.gnsIsometry_gnsRepresentation hπ (fun _ ↦ rfl) g.1 v₀]; exact congrArg T (hv₀_inv g)

private lemma hasKazhdanPropertyT_of_surjective {G : Type u} {G' : Type v} [Group G] [Group G']
    (hG : HasKazhdanPropertyT G) (φ : G →* G') (hφ : Function.Surjective φ) :
    HasKazhdanPropertyT G' := by
  obtain ⟨F, δ, hδ, hK⟩ := (Subgroup.relativePropertyT_iff_exists_isKazhdanPair
    (⊤ : Subgroup G)).mp (hG : (⊤ : Subgroup G).RelativePropertyT.{max u u})
  have hmap := ((isKazhdanPair_of_univ.{u, v} hK).relativePropertyT hδ).map φ
  rwa [Subgroup.map_top_of_surjective φ hφ] at hmap

private lemma hasKazhdanPropertyT_congr {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') : HasKazhdanPropertyT G ↔ HasKazhdanPropertyT G' :=
  ⟨fun h ↦ hasKazhdanPropertyT_of_surjective h e.toMonoidHom e.surjective,
    fun h ↦ hasKazhdanPropertyT_of_surjective h e.symm.toMonoidHom e.symm.surjective⟩

/-- **Surjective monotonicity of Kazhdan constants** across independent universes `u, v`:
`κ(G, S) ≤ κ(Q, φ '' S)`. -/
theorem kazhdanConstant_le_of_surjective {G : Type u} {Q : Type v} [Group G] [Group Q]
    [Nontrivial Q] (φ : G →* Q) (hφ : Function.Surjective φ) (S : Set G) :
    kazhdanConstant G S ≤ kazhdanConstant Q (φ '' S) := by
  rw [kazhdanConstant_eq, kazhdanConstant_eq, Group.kazhdanConstant_def, Group.kazhdanConstant_def]
  refine le_csInf (kazhdanSet_nonempty Q (φ '' S)) ?_
  rintro r ⟨H₀, _, _, _, π, hπ, hinv, ξ, hξ1, rfl⟩
  let π' : ContRepresentation ℂ G H₀ := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ π (φ g), map_one' := by simp, map_mul' := fun _ _ ↦ by simp [map_mul] }
  have hπ' : π'.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g w ↦ hπ.norm_map (φ g) w
  have hinv' : π'.invariants = ⊥ := eq_bot_iff.mpr fun w hw ↦ by
    have hwQ : w ∈ π.invariants := fun q ↦ by obtain ⟨g, rfl⟩ := hφ q; exact hw g
    rwa [hinv] at hwQ
  let ψ : G → ℂ := fun g ↦ ⟪ξ, π' g ξ⟫_ℂ
  have hψ : (Matrix.of fun g h : G ↦ ψ (g⁻¹ * h)).PosSemidef := hπ'.posSemidef_inner_map_inv_mul ξ
  let T : hψ.gnsSpace →ₗᵢ[ℂ] H₀ := hψ.gnsIsometry hπ' (fun _ ↦ rfl)
  have hT_one : T (hψ.gnsVector 1) = ξ := by
    change hψ.gnsIsometry hπ' (fun _ ↦ rfl) (hψ.gnsVector 1) = ξ
    rw [hψ.gnsIsometry_gnsVector, map_one, one_apply_eq_self]
  have hgns_inv : hψ.gnsRepresentation.invariants = ⊥ := eq_bot_iff.mpr fun w hw ↦ by
    have hTw : T w ∈ π'.invariants := fun g ↦ by
      rw [← hψ.gnsIsometry_gnsRepresentation hπ' (fun _ ↦ rfl) g w]; exact congrArg T (hw g)
    rw [hinv', Submodule.mem_bot] at hTw; exact T.injective (hTw.trans T.map_zero.symm)
  refine csInf_le (kazhdanSet_bddBelow G S) ⟨hψ.gnsSpace, inferInstance, inferInstance,
    inferInstance, hψ.gnsRepresentation, hψ.isUnitary_gnsRepresentation, hgns_inv, hψ.gnsVector 1,
    by rw [← T.norm_map, hT_one, hξ1], ?_⟩
  congr 2; ext x; simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [← T.norm_map, map_sub, hψ.gnsIsometry_gnsRepresentation, hT_one]; rfl

private lemma hasKazhdanPropertyT_of_extension {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (hN : HasKazhdanPropertyT N) (hQ : HasKazhdanPropertyT (G ⧸ N)) : HasKazhdanPropertyT G := by
  classical
  obtain ⟨QN, εN, hεN, hKP_N⟩ := hasKazhdanPropertyT_iff_exists_isKazhdanPair.mp hN
  obtain ⟨QQ, εQ, hεQ, hKP_Q⟩ := hasKazhdanPropertyT_iff_exists_isKazhdanPair.mp hQ
  let Q : Finset G := QQ.image Quotient.out ∪ QN.image Subtype.val
  let δ : ℝ := min (εQ / 2) (εN / 2); have hδ : 0 < δ := lt_min (half_pos hεQ) (half_pos hεN)
  suffices hKP : IsKazhdanPair G Q δ from hKP.2.relativePropertyT hδ
  refine isKazhdanPair_iff.mpr ⟨hδ, fun H _ _ _ ρ hunit ⟨v, hv1, hvQ⟩ ↦ ?_⟩
  let ρN := ρ.restrict N.subtype; have hunitN := hunit.restrict N.subtype; let W := ρN.invariants
  have hW_closed : IsClosed (W : Set H) := by
    have hset : (W : Set H) = ⋂ n : N, {x : H | ρ (n : G) x = x} := by
      ext x; simp [W, ContRepresentation.mem_invariants]; rfl
    rw [hset]; exact isClosed_iInter fun n ↦ isClosed_eq (ρ (n : G)).continuous continuous_id
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  have : Wᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Wᗮ
  have hW_inv : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W := fun g x hx ↦
    ContRepresentation.apply_mem_invariants_restrict ρ N g x hx
  have hW_orth_inv : ∀ g : G, ∀ x ∈ Wᗮ, ρ g x ∈ Wᗮ := fun g _ hx ↦
    hunit.apply_mem_orthogonal hW_inv g hx
  set w : Wᗮ := Wᗮ.orthogonalProjectionOnto v
  have horth_lt : ‖w‖ < 1 / 2 := by
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw; let ξ : Wᗮ := (‖w‖ : ℂ)⁻¹ • w
      have hnot_lt : ¬ ∀ n ∈ QN, ‖hunitN.invariantsOrthogonal n ξ - ξ‖ < εN := fun hlt ↦ by
        obtain ⟨z, hz0, hzinv⟩ := (isKazhdanPair_iff.mp ⟨hεN, hKP_N⟩).2 Wᗮ
          hunitN.invariantsOrthogonal hunitN.isUnitary_invariantsOrthogonal
          ⟨ξ, norm_smul_inv_norm hw, hlt⟩
        rw [hunitN.invariants_invariantsOrthogonal] at hzinv; exact hz0 hzinv
      push Not at hnot_lt; obtain ⟨n, hnQ, hge⟩ := hnot_lt
      have hcomm : Wᗮ.starProjection (ρ (n : G) v - v) = ρ (n : G) (w : H) - (w : H) := by
        rw [map_sub, hunit.starProjection_apply_comm hW_orth_inv (n : G) v]
        simp [w, Submodule.coe_orthogonalProjectionOnto_apply]
      have hnorm_eq : ‖hunitN.invariantsOrthogonal n ξ - ξ‖ =
          ‖ρ (n : G) (w : H) - (w : H)‖ / ‖w‖ := by
        have hcoe : ((hunitN.invariantsOrthogonal n ξ - ξ : Wᗮ) : H) =
            (‖w‖ : ℂ)⁻¹ • (ρ (n : G) (w : H) - (w : H)) := by
          simp only [Submodule.coe_sub, ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply,
            ξ, Submodule.coe_smul_of_tower, map_smul, smul_sub]; rfl
        change ‖((hunitN.invariantsOrthogonal n ξ - ξ : Wᗮ) : H)‖ = _
        rw [hcoe, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
          div_eq_inv_mul]
      have hstep : εN * ‖w‖ ≤ ‖ρ (n : G) v - v‖ := (le_div_iff₀ hw_pos).mp ((hnorm_eq ▸ hge).trans
        (div_le_div_of_nonneg_right (hcomm ▸ Submodule.norm_starProjection_apply_le Wᗮ _)
          hw_pos.le))
      have hlt_d : ‖w‖ < δ / εN := (lt_div_iff₀ hεN).mpr (by
        linarith [hstep, hvQ (n : G) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hnQ))])
      have hd_le : δ / εN ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right (min_le_right _ _) hεN.le).trans_eq (by field_simp [hεN.ne'])
      linarith
  have hsum : (W.orthogonalProjectionOnto v : H) + (w : H) = v := by
    simp only [w, Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_add_starProjection_orthogonal v
  have hW_gt : 1 / 2 < ‖W.orthogonalProjectionOnto v‖ := by
    have htri := norm_add_le (W.orthogonalProjectionOnto v : H) (w : H)
    rw [hsum, hv1] at htri; change 1 ≤ ‖W.orthogonalProjectionOnto v‖ + ‖w‖ at htri; linarith
  have hW_pos : 0 < ‖W.orthogonalProjectionOnto v‖ := by linarith
  let ρQ : ContRepresentation ℂ (G ⧸ N) W := ContRepresentation.quotientToInvariants ρ N
  have hunitQ : ρQ.IsUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun q x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change ‖((ρQ (g : G ⧸ N) x : W) : H)‖ = ‖(x : H)‖
    rw [ContRepresentation.coe_quotientToInvariants_mk_apply, hunit.norm_map]
  let w₀ : W := (‖W.orthogonalProjectionOnto v‖ : ℂ)⁻¹ • W.orthogonalProjectionOnto v
  obtain ⟨z, hz0, hzinv⟩ := (isKazhdanPair_iff.mp ⟨hεQ, hKP_Q⟩).2 W ρQ hunitQ
    ⟨w₀, norm_smul_inv_norm fun h ↦ by simp [h] at hW_pos, fun q hq ↦ by
      let g : G := Quotient.out q; have hqg : (g : G ⧸ N) = q := Quotient.out_eq q
      have hcommW : W.starProjection (ρ g v - v) =
          ρ g (W.orthogonalProjectionOnto v : H) - (W.orthogonalProjectionOnto v : H) := by
        rw [map_sub, hunit.starProjection_apply_comm hW_inv g v]
        simp [Submodule.coe_orthogonalProjectionOnto_apply]
      have hcoe : ((ρQ q w₀ - w₀ : W) : H) =
          (‖W.orthogonalProjectionOnto v‖ : ℂ)⁻¹ • W.starProjection (ρ g v - v) := by
        rw [← hqg, Submodule.coe_sub, ContRepresentation.coe_quotientToInvariants_mk_apply]
        simp only [w₀, Submodule.coe_smul_of_tower, map_smul, ← smul_sub, hcommW]
      change ‖((ρQ q w₀ - w₀ : W) : H)‖ < εQ
      rw [hcoe, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hW_pos.le]
      have hinv_lt : ‖W.orthogonalProjectionOnto v‖⁻¹ < 2 :=
        (inv_lt_comm₀ hW_pos zero_lt_two).mpr (by linarith)
      have hproj_lt : ‖W.starProjection (ρ g v - v)‖ < εQ / 2 :=
        (Submodule.norm_starProjection_apply_le W _).trans_lt
          ((hvQ g (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))).trans_le
            (min_le_left _ _))
      nlinarith [inv_nonneg.mpr hW_pos.le, norm_nonneg (W.starProjection (ρ g v - v))]⟩
  refine ⟨(z : H), Subtype.coe_ne_coe.mpr hz0, fun g ↦ ?_⟩
  have h1 := congrArg Subtype.val ((ContRepresentation.mem_invariants z).mp hzinv (g : G ⧸ N))
  rwa [ContRepresentation.coe_quotientToInvariants_mk_apply] at h1

private lemma hasKazhdanPropertyT_of_finiteIndex_overgroup {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (hG : HasKazhdanPropertyT G) : HasKazhdanPropertyT H := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨Q, ε, hε, hKP⟩ := hasKazhdanPropertyT_iff_exists_isKazhdanPair.mp hG
  let e₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  let s : G ⧸ H → G := fun x ↦ if x = e₁ then 1 else Quotient.out x
  have hs_mk (x : G ⧸ H) : (s x : G ⧸ H) = x := by by_cases hx : x = e₁ <;> simp [s, e₁, hx]
  have hc_mem (g : G) (x : G ⧸ H) : (s (g • x))⁻¹ * g * s x ∈ H := by
    have hsmul : g • (s x : G ⧸ H) = ((g * s x : G) : G ⧸ H) := rfl
    rw [mul_assoc, ← QuotientGroup.eq, hs_mk (g • x), ← hsmul, hs_mk]
  let c : G → G ⧸ H → H := fun g x ↦ ⟨(s (g • x))⁻¹ * g * s x, hc_mem g x⟩
  have hc_one (x : G ⧸ H) : c 1 x = 1 := by ext; simp [c]
  have hc_mul (g₁ g₂ : G) (x : G ⧸ H) : c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x := by
    ext; simp [c, mul_smul, mul_assoc]
  have hc_sub (h : H) : c (h : G) e₁ = h := by
    ext; have hsmul : (h : G) • e₁ = e₁ := QuotientGroup.eq.mpr (by simp)
    simp [c, hsmul, show s e₁ = 1 from by simp [s]]
  let K : Finset H := (Q ×ˢ Finset.univ).image fun p ↦ c p.1 (p.1⁻¹ • p.2)
  refine ((isKazhdanPair_iff (G := H) (Q := K) (ε := ε)).mpr
    ⟨hε, fun V _ _ _ π hunit ⟨v, hv1, hvK⟩ ↦ ?_⟩).2.relativePropertyT hε
  let IndV := PiLp 2 (fun _ : G ⧸ H ↦ V)
  let indLin (g : G) : IndV →ₗ[ℂ] IndV :=
    { toFun := fun f ↦ WithLp.toLp 2 (fun x ↦ π (c g (g⁻¹ • x)) (f (g⁻¹ • x)))
      map_add' := fun _ _ ↦ by ext x; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by ext x; exact map_smul _ _ _ }
  have hind_norm (g : G) (f : IndV) : ‖indLin g f‖ = ‖f‖ := by
    have hsq : ‖indLin g f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun x ↦ by
        change ‖π (c g (g⁻¹ • x)) (f (g⁻¹ • x))‖ ^ 2 = ‖f (g⁻¹ • x)‖ ^ 2; rw [hunit.norm_map]
    nlinarith [norm_nonneg (indLin g f), norm_nonneg f]
  let indRep : ContRepresentation ℂ G IndV := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (indLin g).mkContinuous 1 fun f ↦ by rw [one_mul, hind_norm]
      map_one' := by ext f x; simp [indLin, hc_one]
      map_mul' := fun g₁ g₂ ↦ by
        ext f x; simp only [indLin, mul_apply_eq_comp, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, mul_inv_rev, mul_smul]
        rw [hc_mul g₁ g₂ (g₂⁻¹ • g₁⁻¹ • x), smul_inv_smul, map_mul, mul_apply_eq_comp] }
  have hunitInd : indRep.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦ hind_norm g f
  have hcard_pos : (0 : ℝ) < Fintype.card (G ⧸ H) := Nat.cast_pos.mpr Fintype.card_pos
  let α : ℝ := (Real.sqrt (Fintype.card (G ⧸ H)))⁻¹
  have hα_nn : 0 ≤ α := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hα_sq : α ^ 2 = (Fintype.card (G ⧸ H) : ℝ)⁻¹ := by
    simp only [α, inv_pow, Real.sq_sqrt hcard_pos.le]
  let f : IndV := WithLp.toLp 2 (fun _ : G ⧸ H ↦ (α : ℂ) • v)
  have hf1 : ‖f‖ = 1 := by
    have hsq : ‖f‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [f, norm_smul, Real.norm_of_nonneg hα_nn, hv1, hα_sq, hcard_pos.ne']
    nlinarith [norm_nonneg f]
  have hfQ : ∀ q ∈ Q, ‖indRep q f - f‖ < ε := fun q hq ↦ by
    have hsq_lt : ‖indRep q f - f‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ x : G ⧸ H, ‖(indRep q f - f) x‖ ^ 2
          < ∑ _x : G ⧸ H, (Fintype.card (G ⧸ H) : ℝ)⁻¹ * ε ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ by
              have hdiff : (indRep q f - f) x = (α : ℂ) • (π (c q (q⁻¹ • x)) v - v) := by
                change π (c q (q⁻¹ • x)) ((α : ℂ) • v) - (α : ℂ) • v = _; rw [map_smul, smul_sub]
              rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_nn, mul_pow, hα_sq]
              exact mul_lt_mul_of_pos_left (sq_lt_sq'
                (by linarith [norm_nonneg (π (c q (q⁻¹ • x)) v - v)]) (hvK _ (Finset.mem_image.mpr
                  ⟨(q, x), Finset.mem_product.mpr ⟨hq, Finset.mem_univ x⟩, rfl⟩)))
                (inv_pos.mpr hcard_pos)
        _ = ε ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hcard_pos.ne', one_mul]
    nlinarith [norm_nonneg (indRep q f - f)]
  obtain ⟨f₀, hf₀0, hf₀inv⟩ := (isKazhdanPair_iff.mp ⟨hε, hKP⟩).2 IndV indRep hunitInd ⟨f, hf1, hfQ⟩
  have hf₀_inv (g : G) (x : G ⧸ H) : π (c g (g⁻¹ • x)) (f₀ (g⁻¹ • x)) = f₀ x :=
    congrArg (fun u : IndV ↦ u x) ((ContRepresentation.mem_invariants f₀).mp hf₀inv g)
  have hf₀_one_ne : f₀ e₁ ≠ 0 := fun h0 ↦ hf₀0 <| by
    ext x; have hnorm : ‖f₀ x‖ = ‖f₀ e₁‖ := by
      have h1 := hf₀_inv (s x) x
      have hsmul : (s x)⁻¹ • x = e₁ := by
        rw [inv_smul_eq_iff]; change x = ((s x * 1 : G) : G ⧸ H); rw [mul_one]; exact (hs_mk x).symm
      rw [hsmul] at h1; rw [← h1, hunit.norm_map]
    rw [h0, norm_zero] at hnorm; exact norm_eq_zero.mp hnorm
  refine ⟨f₀ e₁, hf₀_one_ne, fun h ↦ ?_⟩
  have h1 := hf₀_inv (h : G) e₁
  have hsmul : (h : G)⁻¹ • e₁ = e₁ := QuotientGroup.eq.mpr (by simp)
  rwa [hsmul, hc_sub h] at h1

private lemma hasKazhdanPropertyT_of_finiteIndex_subgroup {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (hH : HasKazhdanPropertyT H) : HasKazhdanPropertyT G := by
  let N : Subgroup G := H.normalCore; have : N.Normal := Subgroup.normalCore_normal H
  have : N.FiniteIndex := Subgroup.finiteIndex_normalCore H; let NH : Subgroup H := N.subgroupOf H
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have : NH.FiniteIndex := ⟨Nat.card_ne_zero.mpr ⟨inferInstance, Finite.of_injective
    (fun x : H ⧸ NH ↦ Quotient.liftOn' x (fun h : H ↦ ((h : G) : G ⧸ N)) fun _ _ hab ↦
      QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := NH)).mp hab))
    fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      change ((a : G) : G ⧸ N) = ((b : G) : G ⧸ N) at hxy
      rw [QuotientGroup.eq] at hxy ⊢; exact hxy⟩⟩
  have hN : HasKazhdanPropertyT N := (hasKazhdanPropertyT_congr
    ({ toFun := fun x ↦ ⟨(x.1 : G), x.2⟩, invFun := fun y ↦ ⟨⟨y.1, Subgroup.normalCore_le H y.2⟩,
       y.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl } :
      NH ≃* N)).mp (hasKazhdanPropertyT_of_finiteIndex_overgroup NH hH)
  exact hasKazhdanPropertyT_of_extension N hN (hasKazhdanPropertyT_finite (G ⧸ N))

/-- Quotient and finite-index permanence for Kazhdan's Property `(T)`. -/
theorem hasKazhdanPropertyT_quotient_and_finiteIndex {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (H : Subgroup G) [H.FiniteIndex] :
    (HasKazhdanPropertyT G → HasKazhdanPropertyT (G ⧸ N)) ∧
      (HasKazhdanPropertyT G ↔ HasKazhdanPropertyT H) :=
  ⟨fun hG ↦ hasKazhdanPropertyT_of_surjective hG (QuotientGroup.mk' N) QuotientGroup.mk_surjective,
    ⟨fun hG ↦ hasKazhdanPropertyT_of_finiteIndex_overgroup H hG,
      hasKazhdanPropertyT_of_finiteIndex_subgroup H⟩⟩

/-- **Kazhdan's Finite Generation Theorem**: every Property `(T)` group is finitely generated. -/
theorem kazhdanPropertyT_implies_finitelyGenerated {G : Type u} [Group G]
    (hG : HasKazhdanPropertyT G) : Group.FG G := by
  classical
  obtain ⟨Q, ε, hε, hKP⟩ := hasKazhdanPropertyT_iff_exists_isKazhdanPair.mp hG
  let H : Subgroup G := Subgroup.closure (Q : Set G)
  let V := lp (fun _ : G ⧸ H ↦ ℂ) 2; let e₁ : G ⧸ H := ((1 : G) : G ⧸ H)
  let π := permRepLp G (G ⧸ H); let δ₁ : V := lp.single 2 e₁ (1 : ℂ)
  have hδ₁_fixed (q : G) (hq : q ∈ Q) : ‖π q δ₁ - δ₁‖ < ε := by
    have hq_act : q • e₁ = e₁ := by
      change ((q * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [mul_one, QuotientGroup.eq, mul_one]; exact H.inv_mem (Subgroup.subset_closure hq)
    have hfix : π q δ₁ = δ₁ := by
      ext x; change δ₁ (q⁻¹ • x) = δ₁ x
      simp only [δ₁, lp.single_apply, Pi.single_apply, inv_smul_eq_iff, hq_act]
    rw [hfix, sub_self, norm_zero]; exact hε
  obtain ⟨v, hv0, hvinv⟩ := (isKazhdanPair_iff.mp ⟨hε, hKP⟩).2 V π (isUnitary_permRepLp G _)
    ⟨δ₁, by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one], hδ₁_fixed⟩
  have hv_const (x : G ⧸ H) : v x = v e₁ := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h2 := congrArg (fun f : V ↦ f e₁) ((ContRepresentation.mem_invariants v).mp hvinv g⁻¹)
    change v ((g⁻¹)⁻¹ • e₁) = v e₁ at h2
    rw [inv_inv] at h2; change v ((g * 1 : G) : G ⧸ H) = v e₁ at h2; rwa [mul_one] at h2
  have hv1_ne : v e₁ ≠ 0 := fun h0 ↦ hv0 (lp.ext (funext fun x ↦ (hv_const x).trans h0))
  have hfin_quot : Finite (G ⧸ H) := by
    by_contra hinf; have : Infinite (G ⧸ H) := not_finite_iff_infinite.mp hinf
    have hsum : Summable (fun _ : G ⧸ H ↦ ‖v e₁‖ ^ (2 : ENNReal).toReal) := by
      simpa only [hv_const] using
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp v.2
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv1_ne) _).ne' ((summable_const_iff _).mp hsum)
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let T : Finset G := (Finset.univ : Finset (G ⧸ H)).image Quotient.out
  refine Group.fg_iff.mpr ⟨((Q ∪ T : Finset G) : Set G), eq_top_iff.mpr fun g _ ↦ ?_,
    (Q ∪ T).finite_toSet⟩
  let t : G := Quotient.out (g : G ⧸ H)
  have hmemH : t⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq (g : G ⧸ H))
  have ht_mem : t ∈ Subgroup.closure ((Q ∪ T : Finset G) : Set G) := Subgroup.subset_closure
    (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  simpa using Subgroup.mul_mem _ ht_mem (Subgroup.closure_mono (by simp [Finset.coe_union]) hmemH)

/-! ### Section 3: First Cohomology, Circumcenter, Delorme–Guichardet, and Obstructions -/

/-- The real vector space `Z¹(G, π)` of orthogonal `1`-cocycles for `π : G →* (H ≃ₗᵢ[ℝ] H)`. -/
def OneCocycles {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) : Submodule ℝ (G → H) where
  carrier := {b : G → H | ∀ g h : G, b (g * h) = π g (b h) + b g}
  add_mem' hb₁ hb₂ g h := by simp only [Pi.add_apply, hb₁ g h, hb₂ g h, map_add]; abel
  zero_mem' _ _ := by simp
  smul_mem' _ _ hb g h := by simp only [Pi.smul_apply, hb g h, map_smul, smul_add]

/-- Definitional unfolding of `OneCocycles`. -/
theorem oneCocycles_def {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) :
    (OneCocycles π : Set (G → H)) = {b : G → H | ∀ g h : G, b (g * h) = π g (b h) + b g} := by rfl

/-- Membership characterization of `OneCocycles`. -/
@[grind =] theorem mem_oneCocycles_iff {G : Type*} [Group G] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H} :
    b ∈ OneCocycles π ↔ ∀ g h : G, b (g * h) = π g (b h) + b g := Iff.rfl

/-- The real vector space `B¹(G, π)` of orthogonal `1`-coboundaries `g ↦ v - π g v`. -/
def OneCoboundaries {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) : Submodule ℝ (G → H) where
  carrier := {b : G → H | ∃ v : H, ∀ g : G, b g = v - π g v}
  add_mem' := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦
    ⟨v₁ + v₂, fun g ↦ by simp only [Pi.add_apply, hv₁ g, hv₂ g, map_add]; abel⟩
  zero_mem' := ⟨0, fun g ↦ by simp⟩
  smul_mem' c {_} := fun ⟨v, hv⟩ ↦
    ⟨c • v, fun g ↦ by simp only [Pi.smul_apply, hv g, map_smul, smul_sub]⟩

/-- Definitional unfolding of `OneCoboundaries`. -/
theorem oneCoboundaries_def {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) :
    (OneCoboundaries π : Set (G → H)) = {b : G → H | ∃ v : H, ∀ g : G, b g = v - π g v} := by rfl

/-- Membership characterization of `OneCoboundaries`. -/
@[grind =] theorem mem_oneCoboundaries_iff {G : Type*} [Group G] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H} :
    b ∈ OneCoboundaries π ↔ ∃ v : H, ∀ g : G, b g = v - π g v := Iff.rfl

/-- Every `1`-coboundary is a `1`-cocycle: `B¹(G, π) ≤ Z¹(G, π)`. -/
theorem oneCoboundaries_le_oneCocycles {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) : OneCoboundaries π ≤ OneCocycles π := by
  rintro b ⟨v, hv⟩ g h; rw [hv (g * h), hv h, hv g, map_mul]
  change v - π g (π h v) = π g (v - π h v) + (v - π g v); rw [map_sub]; abel

/-- The first cohomology space `H¹(G, π) = Z¹(G, π) / B¹(G, π)`. -/
abbrev FirstCohomology {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) : Type _ :=
  OneCocycles π ⧸ (OneCoboundaries π).comap (OneCocycles π).subtype

/-- Vanishing characterization of `FirstCohomology`. -/
theorem subsingleton_firstCohomology_iff {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)) :
    Subsingleton (FirstCohomology π) ↔
      ∀ b : G → H, b ∈ OneCocycles π → ∃ v : H, ∀ g : G, b g = v - π g v := by
  rw [FirstCohomology, Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h b hb ↦ h (x := ⟨b, hb⟩) trivial, fun h b _ ↦ h b.1 b.2⟩

private lemma circumradius_bddAbove {H : Type*} [NormedAddCommGroup H] {S : Set H}
    (hbdd : Bornology.IsBounded S) (x : H) : BddAbove (dist x '' S) :=
  let ⟨C, hC⟩ := hbdd.subset_closedBall x
  ⟨C, by rintro _ ⟨y, hy, rfl⟩; simpa [dist_comm] using Metric.mem_closedBall.mp (hC hy)⟩

private lemma circumradius_midpoint_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} (hS : S.Nonempty) (hbdd : Bornology.IsBounded S) (x₁ x₂ : H) :
    sSup (dist ((1 / 2 : ℝ) • (x₁ + x₂)) '' S) ^ 2 + (1 / 4 : ℝ) * dist x₁ x₂ ^ 2 ≤
      (1 / 2 : ℝ) * sSup (dist x₁ '' S) ^ 2 + (1 / 2 : ℝ) * sSup (dist x₂ '' S) ^ 2 := by
  let m : H := (1 / 2 : ℝ) • (x₁ + x₂)
  have hpoint (y : H) (hy : y ∈ S) : dist m y ^ 2 + (1 / 4 : ℝ) * dist x₁ x₂ ^ 2 ≤
      (1 / 2 : ℝ) * sSup (dist x₁ '' S) ^ 2 + (1 / 2 : ℝ) * sSup (dist x₂ '' S) ^ 2 := by
    have hpar := parallelogram_law_with_norm ℝ (x₁ - y) (x₂ - y)
    rw [show (x₁ - y) + (x₂ - y) = (2 : ℝ) • (m - y) by
        rw [smul_sub]; dsimp only [m]; rw [smul_smul]; norm_num; rw [two_smul]; abel,
      show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpar
    have h1 : ‖x₁ - y‖ ≤ sSup (dist x₁ '' S) :=
      (dist_eq_norm x₁ y) ▸ le_csSup (circumradius_bddAbove hbdd x₁) ⟨y, hy, rfl⟩
    have h2 : ‖x₂ - y‖ ≤ sSup (dist x₂ '' S) :=
      (dist_eq_norm x₂ y) ▸ le_csSup (circumradius_bddAbove hbdd x₂) ⟨y, hy, rfl⟩
    rw [dist_eq_norm m y, dist_eq_norm x₁ x₂]
    nlinarith [hpar, pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
  have ⟨y₀, hy₀⟩ := hS
  have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * sSup (dist x₁ '' S) ^ 2 +
      (1 / 2 : ℝ) * sSup (dist x₂ '' S) ^ 2 - (1 / 4 : ℝ) * dist x₁ x₂ ^ 2 := by
    linarith [hpoint y₀ hy₀, sq_nonneg (dist m y₀)]
  have hsup : sSup (dist m '' S) ≤ Real.sqrt ((1 / 2 : ℝ) * sSup (dist x₁ '' S) ^ 2 +
      (1 / 2 : ℝ) * sSup (dist x₂ '' S) ^ 2 - (1 / 4 : ℝ) * dist x₁ x₂ ^ 2) :=
    csSup_le (hS.image _) fun _ ⟨y, hy, hyEq⟩ ↦
      hyEq ▸ Real.le_sqrt_of_sq_le (by linarith [hpoint y hy])
  have hsq := pow_le_pow_left₀
    (dist_nonneg.trans (le_csSup (circumradius_bddAbove hbdd m) ⟨y₀, hy₀, rfl⟩)) hsup 2
  rw [Real.sq_sqrt hdiff_nn] at hsq; linarith

/-- **Bruhat–Tits Unique Circumcenter Theorem**: every nonempty bounded subset `S` of a complete
real Hilbert space `H` admits a unique point `z ∈ H` minimizing `x ↦ sSup (dist x '' S)`. -/
theorem unique_circumcenter_of_nonempty_isBounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS : S.Nonempty)
    (hbdd : Bornology.IsBounded S) :
    ∃! z : H, ∀ x : H, sSup (dist z '' S) ≤ sSup (dist x '' S) := by
  let r : H → ℝ := fun x ↦ sSup (dist x '' S); have ⟨y₀, hy₀⟩ := hS
  have hr_nn (x : H) : 0 ≤ r x :=
    dist_nonneg.trans (le_csSup (circumradius_bddAbove hbdd x) ⟨y₀, hy₀, rfl⟩)
  let R : ℝ := sInf (Set.range r)
  have hR_le (x : H) : R ≤ r x := csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact hr_nn y⟩ ⟨x, rfl⟩
  have hR_nn : 0 ≤ R := Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact hr_nn x)
  have hchoose : ∀ n : ℕ, ∃ x : H, r x ^ 2 < R ^ 2 + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : R < Real.sqrt (R ^ 2 + 1 / ((n : ℝ) + 1)) :=
      (Real.sqrt_sq hR_nn).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg R)
        (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty r) hlt
    exact ⟨x, (sq_lt_sq' (by linarith [hr_nn x, Real.sqrt_nonneg (R ^ 2 + 1 / ((n : ℝ) + 1))])
      hx).trans_eq (Real.sq_sqrt (by positivity))⟩
  choose seq hseq using hchoose
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2); refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hle (k : ℕ) (hk : N ≤ k) : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN1 (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hlt_eps : 1 / ((N : ℝ) + 1) < ε ^ 2 / 4 := by
      rw [div_lt_div_iff₀ hN1 (by norm_num : (0 : ℝ) < 4)]
      nlinarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hN, sq_pos_of_pos hε]
    have hsq_lt : dist (seq m) (seq n) ^ 2 < ε ^ 2 := by
      linarith [circumradius_midpoint_sq hS hbdd (seq m) (seq n),
        pow_le_pow_left₀ hR_nn (hR_le ((1 / 2 : ℝ) • (seq m + seq n))) 2,
        hseq m, hseq n, hle m hm, hle n hn]
    nlinarith [dist_nonneg (x := seq m) (y := seq n)])
  have hrz_le : r z ≤ R := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hz) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ε ^ 2); let k := max N₁ N₂
    have hk1 : dist z (seq k) < ε / 2 := (dist_comm _ _).trans_lt (hN₁ k (le_max_left _ _))
    have hk2 : r (seq k) < R + ε / 2 := by
      have hN2k : (N₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N₁ N₂
      have hinv : 1 / ((k : ℝ) + 1) < (ε / 2) ^ 2 := by
        rw [div_pow, div_lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
          (sq_pos_of_pos (by norm_num : (0 : ℝ) < 2))]
        nlinarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hN₂, hN2k, sq_pos_of_pos hε]
      nlinarith [hseq k, hr_nn (seq k)]
    have hlip : r z ≤ r (seq k) + dist z (seq k) := csSup_le (hS.image _) <| by
      rintro _ ⟨s, hs, rfl⟩
      linarith [dist_triangle z (seq k) s,
        le_csSup (circumradius_bddAbove hbdd (seq k)) ⟨s, hs, rfl⟩]
    linarith
  refine ⟨z, fun x ↦ hrz_le.trans (hR_le x), fun z' hz' ↦ ?_⟩
  have hmid := circumradius_midpoint_sq hS hbdd z' z
  rw [show sSup (dist z' '' S) = R from le_antisymm ((hz' z).trans hrz_le) (hR_le z'),
    show sSup (dist z '' S) = R from le_antisymm hrz_le (hR_le z)] at hmid
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith [pow_le_pow_left₀ hR_nn (hR_le ((1 / 2 : ℝ) • (z' + z))) 2]) (sq_nonneg _)))

/-- **Delorme–Guichardet Affine Fixed-Point Theorem**: across independent universes `u, v`, if
`G : Type u` has Property `(T)` and `b ∈ Z¹(G, π)` is an orthogonal `1`-cocycle for
`π : G →* (H ≃ₗᵢ[ℝ] H)` on a complete real Hilbert space `H : Type v`, then `b` fixes a point
`v ∈ H` under the affine isometric action `v ↦ π g v + b g`. -/
theorem kazhdanT_implies_affineFixedPoint {G : Type u} [Group G] (hG : HasKazhdanPropertyT G)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (π : G →* (H ≃ₗᵢ[ℝ] H)) {b : G → H} (hb : b ∈ OneCocycles π) :
    ∃ v : H, ∀ g : G, π g v + b g = v := by
  classical
  have hb1 : b 1 = 0 := by
    have h := hb 1 1; rw [mul_one, map_one, LinearIsometryEquiv.coe_one, id_eq] at h
    exact left_eq_add.mp h
  have hnorm_inv_mul (g h : G) : ‖b (g⁻¹ * h)‖ = ‖b g - b h‖ := by
    have h1 : b h = π g (b (g⁻¹ * h)) + b g := by simpa using hb g (g⁻¹ * h)
    have h2 : b g - b h = -π g (b (g⁻¹ * h)) := by rw [h1]; abel
    rw [h2, norm_neg, (π g).norm_map]
  have hbdd : Bornology.IsBounded (Set.range b) := by
    obtain ⟨Q, δ, hδ, hKP⟩ := hasKazhdanPropertyT_iff_exists_isKazhdanPair.mp hG
    let M : ℝ := 1 + ∑ q ∈ Q, ‖b q‖ ^ 2
    have hM_pos : 0 < M := by
      linarith [Finset.sum_nonneg (fun (q : G) (_ : q ∈ Q) ↦ sq_nonneg ‖b q‖)]
    let t : ℝ := (δ ^ 2 / 4) / M; have ht_pos : 0 < t := div_pos (by positivity) hM_pos
    let φ : G → ℂ := fun g ↦ (Real.exp (-(t * ‖b g‖ ^ 2)) : ℂ)
    have hK_cnd : TauCeti.IsConditionallyNegDef (fun g h : G ↦ ‖b g - b h‖ ^ 2) :=
      TauCeti.isConditionallyNegDef_norm_sub_sq.comp b
    have hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef := by
      have heq_mat : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)) =
          (fun g h : G ↦ (Real.exp (-(t * ‖b g - b h‖ ^ 2)) : ℂ)) := by
        ext g h; simp [φ, hnorm_inv_mul]
      rw [heq_mat]; exact hK_cnd.posSemidef_exp_of_pos ht_pos
    have hφ1 : φ 1 = 1 := by simp [φ, hb1]
    have hξ_norm : ‖hφ.gnsVector (1 : G)‖ = 1 := by
      nlinarith [norm_nonneg (hφ.gnsVector (1 : G)), show ‖hφ.gnsVector (1 : G)‖ ^ 2 = 1 by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hφ.inner_gnsVector, inv_one, one_mul, hφ1]; simp]
    have hξ_move (q : G) (hq : q ∈ Q) :
        ‖hφ.gnsRepresentation q (hφ.gnsVector 1) - hφ.gnsVector 1‖ < δ := by
      rw [hφ.gnsRepresentation_gnsVector_one, norm_sub_rev]
      refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
      rw [hφ.norm_gnsVector_sub_sq, hφ1, inv_one, one_mul, RCLike.one_re,
        show RCLike.re (φ q) = Real.exp (-(t * ‖b q‖ ^ 2)) from Complex.ofReal_re _]
      have htq : t * ‖b q‖ ^ 2 ≤ δ ^ 2 / 4 := (mul_le_mul_of_nonneg_left (by
        linarith [Finset.single_le_sum (f := fun r ↦ ‖b r‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hq])
        ht_pos.le).trans_eq (div_mul_cancel₀ _ hM_pos.ne')
      nlinarith [htq, Real.add_one_le_exp (-(t * ‖b q‖ ^ 2)), sq_pos_of_pos hδ]
    obtain ⟨v₀, hv₀_ne, hv₀_inv⟩ := (Subgroup.isKazhdanPair_def (⊤ : Subgroup G) Q δ).mp hKP
      hφ.gnsSpace hφ.gnsRepresentation hφ.isUnitary_gnsRepresentation
      ⟨hφ.gnsVector 1, hξ_norm, hξ_move⟩
    let v : hφ.gnsSpace := ‖v₀‖⁻¹ • v₀; have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀_ne
    have hv_fixed (g : G) : hφ.gnsRepresentation g v = v := by
      dsimp only [v]; rw [ContinuousLinearMap.map_smul_of_tower,
        show hφ.gnsRepresentation g v₀ = v₀ from hv₀_inv ⟨g, Subgroup.mem_top g⟩]
    obtain ⟨w, hw_mem, hvw⟩ := Metric.mem_closure_iff.mp
      ((Submodule.dense_iff_topologicalClosure_eq_top.mpr hφ.gnsVector_dense) v)
      (1 / 3) (by norm_num)
    rw [dist_eq_norm] at hvw
    have hw_norm : ‖w‖ ≤ 4 / 3 := by
      linarith [hv_norm, hvw.le, show ‖w‖ ≤ ‖v‖ + ‖v - w‖ by simpa using norm_sub_le v (v - w)]
    have hcoeff_lb (g : G) : 2 / 9 ≤ ‖⟪w, hφ.gnsRepresentation g w⟫_ℂ‖ := by
      have hvv : ⟪v, hφ.gnsRepresentation g v⟫_ℂ = 1 := by
        rw [hv_fixed g, inner_self_eq_norm_sq_to_K, hv_norm]; simp
      have hdiff : ‖⟪v, hφ.gnsRepresentation g v⟫_ℂ - ⟪w, hφ.gnsRepresentation g w⟫_ℂ‖ ≤ 7 / 9 := by
        rw [show ⟪v, hφ.gnsRepresentation g v⟫_ℂ - ⟪w, hφ.gnsRepresentation g w⟫_ℂ =
          ⟪v - w, hφ.gnsRepresentation g v⟫_ℂ + ⟪w, hφ.gnsRepresentation g (v - w)⟫_ℂ by
          rw [inner_sub_left, map_sub, inner_sub_right]; ring]
        exact (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
          (norm_inner_le_norm _ _)).trans_eq (by
            rw [hφ.isUnitary_gnsRepresentation.norm_map,
              hφ.isUnitary_gnsRepresentation.norm_map]) |>.trans
          (by nlinarith [hvw.le, hv_norm, hw_norm, norm_nonneg w, norm_nonneg (v - w)]))
      have htri := norm_sub_norm_le (1 : ℂ) ⟪w, hφ.gnsRepresentation g w⟫_ℂ
      rw [norm_one] at htri; rw [hvv] at hdiff; linarith
    by_contra hnot_bdd; rw [isBounded_iff_forall_norm_le] at hnot_bdd; push Not at hnot_bdd
    let l : Filter G := Filter.comap (fun g : G ↦ ‖b g‖) atTop
    have : l.NeBot := Filter.comap_neBot fun S hS ↦ by
      obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hS
      obtain ⟨_, ⟨g, rfl⟩, hgR⟩ := hnot_bdd R; exact ⟨g, hR ‖b g‖ hgR.le⟩
    have hφ_lim (x y : G) : Tendsto (fun g : G ↦ φ (x⁻¹ * (g * y))) l (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
        Filter.tendsto_neg_atTop_atBot.comp <| Filter.Tendsto.const_mul_atTop ht_pos <|
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp <| Filter.tendsto_atTop.mpr fun B ↦
            Filter.mem_of_superset (Filter.preimage_mem_comap (Filter.mem_atTop
              (B + ‖b x‖ + ‖b y‖))) fun g hg ↦ by
              have hg_le : B + ‖b x‖ + ‖b y‖ ≤ ‖b g‖ := Set.mem_ofPred.mp hg
              have htri1 : ‖b g‖ ≤ ‖b (g * y)‖ + ‖π g (b y)‖ := by
                simpa [hb g y] using norm_sub_le (π g (b y) + b g) (π g (b y))
              have htri2 : ‖b (g * y)‖ ≤ ‖b x‖ + ‖b x - b (g * y)‖ := by
                simpa [norm_sub_rev] using norm_le_insert' (b (g * y)) (b x)
              change B ≤ ‖b (x⁻¹ * (g * y))‖
              rw [hnorm_inv_mul]; linarith [(π g).norm_map (b y)]
    have hw_lim : ∀ u ∈ Submodule.span ℂ (Set.range hφ.gnsVector),
        ∀ z ∈ Submodule.span ℂ (Set.range hφ.gnsVector),
        Tendsto (fun g : G ↦ ⟪u, hφ.gnsRepresentation g z⟫_ℂ) l (𝓝 0) := fun u hu ↦ by
      refine Submodule.span_induction ?_ (fun _ _ ↦ by simp)
        (fun _ _ _ _ ih₁ ih₂ z hz ↦ by
          simpa only [inner_add_left, add_zero] using (ih₁ z hz).add (ih₂ z hz))
        (fun a _ _ ih z hz ↦ by
          simpa only [inner_smul_left, mul_zero] using (ih z hz).const_mul (starRingEnd ℂ a)) hu
      rintro _ ⟨x, rfl⟩ z hz; refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ih₁ ih₂ ↦ by simpa only [map_add, inner_add_right, add_zero] using ih₁.add ih₂)
        (fun a _ _ ih ↦ by
          simpa only [map_smul, inner_smul_right, mul_zero] using ih.const_mul a) hz
      rintro _ ⟨y, rfl⟩
      rw [show (fun g : G ↦ ⟪hφ.gnsVector x, hφ.gnsRepresentation g (hφ.gnsVector y)⟫_ℂ) =
          fun g : G ↦ φ (x⁻¹ * (g * y)) from
        funext fun g ↦ by rw [hφ.gnsRepresentation_gnsVector, hφ.inner_gnsVector]]
      exact hφ_lim x y
    have hzero := (hw_lim w hw_mem w hw_mem).norm; rw [norm_zero] at hzero
    obtain ⟨g, hg⟩ := (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))).exists
    linarith [hcoeff_lb g, Set.mem_ofPred.mp hg]
  obtain ⟨z, hz_min, hz_uniq⟩ :=
    unique_circumcenter_of_nonempty_isBounded (Set.range_nonempty b) hbdd
  refine ⟨z, fun g ↦ ?_⟩
  let α : G → H → H := fun h x ↦ π h x + b h
  have hα_mul (g₁ g₂ : G) (x : H) : α (g₁ * g₂) x = α g₁ (α g₂ x) := by
    dsimp only [α]; rw [map_mul, map_add, hb g₁ g₂]
    change π g₁ (π g₂ x) + (π g₁ (b g₂) + b g₁) = π g₁ (π g₂ x) + π g₁ (b g₂) + b g₁; abel
  have hα_img : α g '' Set.range b = Set.range b := Set.ext fun _ ↦
    ⟨by rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨g * h, by simpa [α] using hα_mul g h 0⟩,
      by rintro ⟨h, rfl⟩; exact ⟨b (g⁻¹ * h), ⟨g⁻¹ * h, rfl⟩, by
        have h1 := hα_mul g (g⁻¹ * h) 0
        simp only [α, map_zero, zero_add, mul_inv_cancel_left] at h1
        exact h1.symm⟩⟩
  refine hz_uniq (α g z) fun x ↦ ?_
  rw [show dist (α g z) '' Set.range b = dist z '' Set.range b by
    conv_lhs => rw [← hα_img]; rw [Set.image_image]
    congr 1; ext y; simp only [α, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub,
      (π g).norm_map]]
  exact hz_min x

/-- **First-cohomology vanishing and circumcenter fixed-point theorem** across independent
universes `u, v`: Property `(T)` implies `H¹(G, π) = 0`, boundedness of every affine orbit, and
global invariance of its unique circumcenter. -/
theorem kazhdanT_implies_zeroFirstCohomology_boundedOrbit {G : Type u} [Group G]
    (hG : HasKazhdanPropertyT G) {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (π : G →* (H ≃ₗᵢ[ℝ] H)) :
    Subsingleton (FirstCohomology π) ∧ ∀ (b : G → H), b ∈ OneCocycles π → ∀ x₀ : H,
        let O : Set H := Set.range (fun g : G ↦ π g x₀ + b g)
        Bornology.IsBounded O ∧ ∃! z : H, (∀ x : H, sSup (dist z '' O) ≤ sSup (dist x '' O)) ∧
            ∀ g : G, π g z + b g = z := by
  refine ⟨(subsingleton_firstCohomology_iff π).mpr fun b hb ↦ by
      obtain ⟨v, hv⟩ := kazhdanT_implies_affineFixedPoint hG π hb
      exact ⟨v, fun g ↦ eq_sub_of_add_eq' (hv g)⟩,
    fun b hb x₀ ↦ ?_⟩
  dsimp only; let α : G → H → H := fun g x ↦ π g x + b g
  let O : Set H := Set.range (fun g : G ↦ α g x₀)
  obtain ⟨v, hv⟩ := kazhdanT_implies_affineFixedPoint hG π hb
  have hbdd : Bornology.IsBounded O := (Metric.isBounded_closedBall (x := v) (r := ‖x₀ - v‖)).subset
    fun _ ⟨g, hEq⟩ ↦ hEq ▸ by rw [Metric.mem_closedBall, dist_eq_norm, show α g x₀ - v =
      π g (x₀ - v) by calc π g x₀ + b g - v = (π g x₀ + b g) - (π g v + b g) := by rw [hv g]
        _ = π g (x₀ - v) := by rw [map_sub]; abel, (π g).norm_map]
  obtain ⟨z, hz_min, hz_uniq⟩ :=
    unique_circumcenter_of_nonempty_isBounded (Set.range_nonempty _) hbdd
  have hα_mul (g h : G) (x : H) : α (g * h) x = α g (α h x) := by
    dsimp only [α]; rw [map_mul, map_add, hb g h]
    change π g (π h x) + (π g (b h) + b g) = π g (π h x) + π g (b h) + b g; abel
  have hα_img (g : G) : α g '' O = O := Set.ext fun _ ↦
    ⟨by rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨g * h, hα_mul g h x₀⟩,
      by rintro ⟨h, rfl⟩; exact ⟨α (g⁻¹ * h) x₀, ⟨g⁻¹ * h, rfl⟩, by
        rw [← hα_mul g (g⁻¹ * h) x₀, mul_inv_cancel_left]⟩⟩
  refine ⟨hbdd, z, ⟨hz_min, fun g ↦ hz_uniq (α g z) fun x ↦ ?_⟩, fun z' hz' ↦ hz_uniq z' hz'.1⟩
  rw [show dist (α g z) '' O = dist z '' O by
    conv_lhs => rw [← hα_img g]; rw [Set.image_image]
    congr 1; ext y; simp only [α, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub,
      (π g).norm_map]]
  exact hz_min x

/-- **Homomorphism obstruction to `ℤ`**: every homomorphism `G →* Multiplicative ℤ` from a
Property `(T)` group is trivial. -/
theorem no_nontrivial_hom_to_int_of_kazhdanT {G : Type u} [Group G]
    (hG : HasKazhdanPropertyT G) (φ : G →* Multiplicative ℤ) : φ = 1 := by
  let b : G → ℝ := fun g ↦ ((Multiplicative.toAdd (φ g) : ℤ) : ℝ)
  have hb : b ∈ OneCocycles (1 : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)) := mem_oneCocycles_iff.mpr fun g h ↦ by
    change ((Multiplicative.toAdd (φ (g * h)) : ℤ) : ℝ) =
      ((1 : ℝ ≃ₗᵢ[ℝ] ℝ) ((Multiplicative.toAdd (φ h) : ℤ) : ℝ)) +
        ((Multiplicative.toAdd (φ g) : ℤ) : ℝ)
    simp [map_mul, add_comm]
  obtain ⟨v, hv⟩ := kazhdanT_implies_affineFixedPoint hG (1 : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)) hb
  ext g
  have h0 : b g = 0 := by
    have hg := hv g; simp only [MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq] at hg
    linarith
  exact Multiplicative.toAdd.injective (Int.cast_eq_zero.mp h0)

/-- Additive form of the `ℤ`-homomorphism obstruction. -/
theorem no_nontrivial_addHom_to_int_of_kazhdanT {G : Type u} [Group G]
    (hG : HasKazhdanPropertyT G) (φ : Additive G →+ ℤ) : φ = 0 := by
  let ψ : G →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (φ (Additive.ofMul g))
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [map_add] }
  have hψ : ψ = 1 := no_nontrivial_hom_to_int_of_kazhdanT hG ψ
  ext g; simpa [ψ] using congrArg (fun f : G →* Multiplicative ℤ ↦ Multiplicative.toAdd (f g)) hψ

/-- **Kazhdan's Finite Abelianization Theorem**: every Property `(T)` group has finite
abelianization. -/
theorem kazhdanPropertyT_implies_finite_abelianization {G : Type u} [Group G]
    (hG : HasKazhdanPropertyT G) : Finite (Group.Abelianization G) := by
  have : Group.FG G := kazhdanPropertyT_implies_finitelyGenerated hG
  have : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (f := Group.Abelianization.of) QuotientGroup.mk_surjective
  obtain ⟨ι, J, _, _, p, hp, e, ⟨equiv⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (Group.Abelianization G)
  have hJ : IsEmpty J := ⟨fun j₀ ↦ by
    classical
    let projJ : ((J → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) →*
        Multiplicative ℤ :=
      (Pi.evalMonoidHom (fun _ : J ↦ Multiplicative ℤ) j₀).comp (MonoidHom.fst _ _)
    let φ : G →* Multiplicative ℤ :=
      projJ.comp (equiv.toMonoidHom.comp Group.Abelianization.of)
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective
      (equiv.symm (Pi.mulSingle j₀ (Multiplicative.ofAdd 1), 1))
    have hφ1 : φ g₀ = Multiplicative.ofAdd 1 := by
      change projJ (equiv (QuotientGroup.mk g₀)) = Multiplicative.ofAdd 1
      rw [hg₀, equiv.apply_symm_apply]; simp [projJ]
    rw [no_nontrivial_hom_to_int_of_kazhdanT hG φ, MonoidHom.one_apply] at hφ1
    exact one_ne_zero (Multiplicative.ofAdd.injective hφ1.symm)⟩
  have : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  exact Finite.of_equiv _ equiv.symm.toEquiv

end PaperLib.GroupTheory.WagnerKazhdanWreath
