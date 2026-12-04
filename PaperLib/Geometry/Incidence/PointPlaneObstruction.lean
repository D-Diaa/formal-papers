/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Finite-Field Obstructions, Sharpness Counterexamples, and Rudnev Extremal Corollaries

Exact projective incidence counts in `ℙ³(𝔽_p)` refuting unrestricted positive-characteristic
point–plane bounds, collinear and coplanar sharpness counterexamples together with a 3D base-case
witness, and unconditional prime-field and non-degenerate Rudnev point–plane incidence bounds.

## Main definitions

- `PaperLib.Projectivization.conicPlaneEmbedding`: injective embedding `F ↪ ℙ F (Fin 4 → F)`
  sending `t` to `[(1, t, t ^ 2, 0)]` in the coordinate plane `x₃ = 0`.

## Main results

- **Exact `ℙ³(𝔽_p)` counts & cutoff obstruction**:
  `PaperLib.Projectivization.natCard_proj_fin_four_zmod`,
  `PaperLib.Projectivization.card_univ_proj_fin_four_zmod`,
  `PaperLib.Projectivization.incidentDegree_univ_proj_fin_four_zmod`,
  `PaperLib.Projectivization.hyperplaneIncidences_univ_proj_fin_four_zmod`,
  `PaperLib.Projectivization.maxCollinear_univ_proj_fin_four_zmod`,
  `PaperLib.Projectivization.exists_prime_finset_counterexample_pointPlaneBound`,
  `PaperLib.Projectivization.exists_prime_not_pointPlaneBound_zmod`.
- **3D witness & collinear/coplanar sharpness**:
  `PaperLib.Projectivization.exists_fin_four_hyperplaneIncidences_pos_rat`,
  `PaperLib.Projectivization.exists_collinear_pencil_counterexample_without_maxCollinear_rat`,
  `PaperLib.Projectivization.conicPlaneEmbedding_def`,
  `PaperLib.Projectivization.conicPlaneEmbedding_apply`,
  `PaperLib.Projectivization.maxCollinear_map_conicPlaneEmbedding_le_two`,
  `PaperLib.Projectivization.exists_coplanar_counterexample_without_card_le_rat`,
  `PaperLib.Projectivization.exists_prime_coplanar_counterexample_without_card_le_zmod`,
  `PaperLib.Projectivization.exists_prime_collinear_pencil_counterexample_without_maxCollinear_zmod`
  and `PaperLib.Projectivization.not_exists_uniform_pointPlaneBound_zmod`.
- **Rudnev extremal corollaries**:
  `PaperLib.Projectivization.exists_const_one_half_le_rudnevPointPlaneBound_zmod`,
  `PaperLib.Projectivization.exists_const_hyperplaneIncidences_le_zmod`,
  `PaperLib.Projectivization.exists_const_hyperplaneIncidences_le_of_maxCollinear_le_sqrt_charZero`,
  `PaperLib.Projectivization.exists_const_hyperplaneIncidences_le_of_maxCollinear_le_sqrt_charP`,
  `PaperLib.Projectivization.exists_const_hyperplaneIncidences_le_of_maxCollinear_le_sqrt_zmod`.

## References

* M. Rudnev, *On the number of incidences between points and planes in three dimensions*,
  Combinatorica **38** (2018), no. 1, 241–280, doi:10.1007/s00493-016-3329-6.
* L. A. Vinh, *The Szemerédi–Trotter type theorem and the sum-product estimate in finite fields*,
  European J. Combin. **32** (2011), no. 8, 1177–1181, doi:10.1016/j.ejc.2011.06.008.
* L. Guth, *Polynomial Methods in Combinatorics*, University Lecture Series **64**, Amer. Math.
  Soc., Providence, RI, 2016, doi:10.1090/ulect/064.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics
  **105**, Cambridge Univ. Press, 2006, doi:10.1017/cbo9780511755149.

## Tags

projective geometry, point-plane incidence, finite fields, sharpness, Rudnev theorem
-/

public section

open Finset

namespace PaperLib.Projectivization

open _root_.Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### Exact incidence counts in `ℙ³(𝔽_p)` and necessity of the characteristic cutoff -/

section FiniteFieldObstruction

private lemma ncard_projectivization_submodule {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (M : Submodule K V) :
    (M.projectivization : Set (ℙ K V)).ncard = Nat.card (ℙ K M) := by
  have hrange : Set.range (Projectivization.map M.subtype M.injective_subtype) =
      (M.projectivization : Set (ℙ K V)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Projectivization.ind with | h u hu =>
      rw [Projectivization.map_mk, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
      exact u.2
    · intro hx
      induction x using Projectivization.ind with | h v hv =>
      have hvM : v ∈ M := (Submodule.mk_mem_projectivization_iff M hv).mp hx
      have hv0 : (⟨v, hvM⟩ : M) ≠ 0 := fun h ↦ hv (congr_arg Subtype.val h)
      exact ⟨mk K ⟨v, hvM⟩ hv0, rfl⟩
  rw [← hrange,
    Set.ncard_range_of_injective (Projectivization.map_injective M.subtype M.injective_subtype)]

private def singleDotLinearMap {F : Type*} [Field F] {d : ℕ} (w : Fin d → F) :
    (Fin d → F) →ₗ[F] F where
  toFun x := x ⬝ᵥ w
  map_add' x y := add_dotProduct x y w
  map_smul' c x := smul_dotProduct c x w

private lemma surjective_singleDotLinearMap {F : Type*} [Field F] {d : ℕ}
    {w : Fin d → F} (hw : w ≠ 0) : Function.Surjective (singleDotLinearMap w) := by
  classical
  obtain ⟨i, hwi⟩ : ∃ i : Fin d, w i ≠ 0 := by by_contra! h; exact hw (funext h)
  intro c
  refine ⟨(c * (w i)⁻¹) • Pi.single i 1, ?_⟩
  simp [singleDotLinearMap, mul_assoc, inv_mul_cancel₀ hwi]

/-- The projective three-space `ℙ (ZMod p) (Fin 4 → ZMod p)` over a prime field `ZMod p` has exact
cardinality `p ^ 3 + p ^ 2 + p + 1`. -/
theorem natCard_proj_fin_four_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 4 → ZMod p)) = p ^ 3 + p ^ 2 + p + 1 := by
  have hfinrank : Module.finrank (ZMod p) (Fin 4 → ZMod p) = 4 := by
    simp
  rw [Projectivization.card_of_finrank (ZMod p) (Fin 4 → ZMod p) hfinrank, Nat.card_zmod]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

section UnivCounts

variable (p : ℕ) [Fact p.Prime] [Fintype (ℙ (ZMod p) (Fin 4 → ZMod p))]

/-- Exact cardinality of `Finset.univ` in `ℙ (ZMod p) (Fin 4 → ZMod p)`:
`#(Finset.univ) = p ^ 3 + p ^ 2 + p + 1`. -/
theorem card_univ_proj_fin_four_zmod :
    #(Finset.univ : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))) = p ^ 3 + p ^ 2 + p + 1 := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_proj_fin_four_zmod]

/-- Every projective plane `q` in `U = Finset.univ : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))` is
incident to exactly `p ^ 2 + p + 1` points of `U`. -/
theorem incidentDegree_univ_proj_fin_four_zmod (q : ℙ (ZMod p) (Fin 4 → ZMod p)) :
    incidentDegree (Finset.univ : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))) q = p ^ 2 + p + 1 := by
  classical
  induction q using Projectivization.ind with | h w hw =>
  let φ := singleDotLinearMap w
  have hrange : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_singleDotLinearMap hw)
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hdim
  have hker_rank : Module.finrank (ZMod p) (LinearMap.ker φ) = 3 := by omega
  have hset : (↑({x ∈ (Finset.univ : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))) |
        (mk (ZMod p) w hw).orthogonal x} : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))) :
      Set (ℙ (ZMod p) (Fin 4 → ZMod p))) = (LinearMap.ker φ).projectivization := by
    ext x
    induction x using Projectivization.ind with | h v hv =>
    simp [φ, singleDotLinearMap, orthogonal_mk, dotProduct_comm]
  rw [incidentDegree_eq_card_filter, ← Set.ncard_coe_finset, hset,
    ncard_projectivization_submodule,
    Projectivization.card_of_finrank (ZMod p) (LinearMap.ker φ) hker_rank, Nat.card_zmod]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

/-- Total point–plane incidences on the full projective space
`U = Finset.univ : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))`:
`I(U, U) = (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1)`. -/
theorem hyperplaneIncidences_univ_proj_fin_four_zmod :
    hyperplaneIncidences (Finset.univ : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))) Finset.univ =
      (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1) := by
  rw [← sum_incidentDegree_right]
  simp only [incidentDegree_univ_proj_fin_four_zmod, Finset.sum_const,
    card_univ_proj_fin_four_zmod, smul_eq_mul]
  ring

/-- Exact collinearity multiplicity of `U = Finset.univ : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))`:
every projective line in `ℙ³(𝔽_p)` has `p + 1` points, so `maxCollinear U = p + 1`. -/
theorem maxCollinear_univ_proj_fin_four_zmod :
    maxCollinear (Finset.univ : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))) = p + 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine maxCollinear_le_iff.mpr fun L _ hL ↦ ?_
    obtain ⟨M, _, hMrank, hLM⟩ := hL
    have hMcoe : (M : Set (ℙ (ZMod p) (Fin 4 → ZMod p))) = M.submodule.projectivization := by
      rw [Subspace.submodule.symm_apply_apply]
    have hle : #L ≤ Nat.card (ℙ (ZMod p) M.submodule) := by
      rw [← Set.ncard_coe_finset, ← ncard_projectivization_submodule, ← hMcoe]
      exact Set.ncard_le_ncard hLM
    set n := Module.finrank (ZMod p) M.submodule
    have hn_le : n ≤ 2 := hMrank
    have hMcard : Nat.card (ℙ (ZMod p) M.submodule) = ∑ i ∈ Finset.range n, p ^ i := by
      rw [Projectivization.card_of_finrank (ZMod p) M.submodule rfl, Nat.card_zmod]
    rw [hMcard] at hle
    have hsum_le : ∑ i ∈ Finset.range n, p ^ i ≤ ∑ i ∈ Finset.range 2, p ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hn_le)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add] at hsum_le
    omega
  · let ι : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 4 → ZMod p) :=
      { toFun u := u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1
        map_add' u v := by simp [add_smul]; abel
        map_smul' c u := by simp [smul_add, mul_smul] }
    have hι_inj : Function.Injective ι := fun u v huv ↦ by
      have h0 : u 0 = v 0 := by simpa [ι] using congr_fun huv 0
      have h1 : u 1 = v 1 := by simpa [ι] using congr_fun huv 1
      ext j
      fin_cases j
      · exact h0
      · exact h1
    let e := LinearEquiv.ofInjective ι hι_inj
    have hrank : Module.finrank (ZMod p) (LinearMap.range ι) = 2 := by
      rw [← e.finrank_eq, Module.finrank_fin_fun]
    let S : Set (ℙ (ZMod p) (Fin 4 → ZMod p)) := (LinearMap.range ι).projectivization
    let L : Finset (ℙ (ZMod p) (Fin 4 → ZMod p)) := S.toFinset
    have hLcol : IsCollinear (L : Set (ℙ (ZMod p) (Fin 4 → ZMod p))) := by
      rw [Set.coe_toFinset]
      refine ⟨(LinearMap.range ι).projectivization, ?_, ?_, Set.Subset.rfl⟩
      · rw [Subspace.submodule.apply_symm_apply]
        infer_instance
      · rw [Subspace.submodule.apply_symm_apply, hrank]
    have hLcard : #L = p + 1 := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, ncard_projectivization_submodule,
        Projectivization.card_of_finrank_two (ZMod p) (LinearMap.range ι) hrank, Nat.card_zmod]
    rw [← hLcard]
    exact card_le_maxCollinear (Finset.subset_univ L) hLcol

end UnivCounts

/-- Explicit prime-field obstruction to unrestricted Rudnev point–plane bounds: for every real
constant `C`, there exist a prime `p` and a finite subset `P ⊆ ℙ (ZMod p) (Fin 4 → ZMod p)` of
cardinality `p ^ 3 + p ^ 2 + p + 1` (`P = ℙ³(𝔽_p)`) with `maxCollinear P = p + 1` and
`I(P, P) = (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1)` strictly exceeding
`C * (#P * √(#P) + maxCollinear P * #P)`. -/
theorem exists_prime_finset_counterexample_pointPlaneBound (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (P : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))),
      #P = p ^ 3 + p ^ 2 + p + 1 ∧
      maxCollinear P = p + 1 ∧
      hyperplaneIncidences P P = (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1) ∧
      C * ((#P : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#P : ℝ)) <
        (hyperplaneIncidences P P : ℝ) := by
  classical
  let M : ℝ := max C 1
  have hM_ge : 1 ≤ M := le_max_right C 1
  have hCM : C ≤ M := le_max_left C 1
  let K : ℕ := ⌊4 * M⌋₊ + 1
  have h4M_lt_K : 4 * M < (K : ℝ) := by
    simpa [K] using Nat.lt_floor_add_one (4 * M)
  obtain ⟨p, hpK, hp_prime⟩ := Nat.exists_infinite_primes (K ^ 2)
  let hp : Fact p.Prime := ⟨hp_prime⟩
  let _ : Fintype (ℙ (ZMod p) (Fin 4 → ZMod p)) := Fintype.ofFinite _
  let P : Finset (ℙ (ZMod p) (Fin 4 → ZMod p)) := Finset.univ
  have hcard : #P = p ^ 3 + p ^ 2 + p + 1 := card_univ_proj_fin_four_zmod p
  have hcoll : maxCollinear P = p + 1 := maxCollinear_univ_proj_fin_four_zmod p
  have hinc : hyperplaneIncidences P P = (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1) :=
    hyperplaneIncidences_univ_proj_fin_four_zmod p
  refine ⟨p, hp, P, hcard, hcoll, hinc, ?_⟩
  let pr : ℝ := (p : ℝ)
  let u : ℝ := (#P : ℝ)
  have hpr_ge_two : 2 ≤ pr := by dsimp [pr]; exact_mod_cast hp_prime.two_le
  have hpr_pos : 0 < pr := by linarith
  have hu_eq : u = pr ^ 3 + pr ^ 2 + pr + 1 := by
    dsimp [u, pr]
    exact_mod_cast hcard
  have hu_pos : 0 < u := by nlinarith
  have hu_le : u ≤ (2 * pr * Real.sqrt pr) ^ 2 := by
    have hsq_sqrt : Real.sqrt pr ^ 2 = pr := Real.sq_sqrt hpr_pos.le
    have hrhs : (2 * pr * Real.sqrt pr) ^ 2 = 4 * pr ^ 3 := by
      calc
        (2 * pr * Real.sqrt pr) ^ 2 = 4 * pr ^ 2 * Real.sqrt pr ^ 2 := by ring
        _ = 4 * pr ^ 3 := by rw [hsq_sqrt]; ring
    rw [hrhs, hu_eq]
    have hpr2 : pr ^ 2 ≤ pr ^ 3 := by nlinarith
    nlinarith
  have hsqrt_u : Real.sqrt u ≤ 2 * pr * Real.sqrt pr :=
    (Real.sqrt_le_sqrt hu_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt_pr_ge_one : 1 ≤ Real.sqrt pr := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcoll_le : (maxCollinear P : ℝ) ≤ 2 * pr * Real.sqrt pr := by
    have hcoll_eq : (maxCollinear P : ℝ) = pr + 1 := by
      dsimp [pr]; exact_mod_cast hcoll
    rw [hcoll_eq]
    nlinarith
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt pr := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg K)]
    exact Real.sqrt_le_sqrt (by dsimp [pr]; exact_mod_cast hpK)
  have h4M_lt_sqrt : 4 * M < Real.sqrt pr := h4M_lt_K.trans_le hK_le_sqrt
  have hsqrt_pr_pos : 0 < Real.sqrt pr := lt_of_lt_of_le one_pos hsqrt_pr_ge_one
  have hprod_lt : 4 * M * (pr * Real.sqrt pr) < pr ^ 2 := by
    calc
      4 * M * (pr * Real.sqrt pr) < Real.sqrt pr * (pr * Real.sqrt pr) :=
        mul_lt_mul_of_pos_right h4M_lt_sqrt (mul_pos hpr_pos hsqrt_pr_pos)
      _ = pr * (Real.sqrt pr ^ 2) := by ring
      _ = pr ^ 2 := by rw [Real.sq_sqrt hpr_pos.le, sq]
  have hinc_real : (hyperplaneIncidences P P : ℝ) = (pr ^ 2 + pr + 1) * u := by
    have h1 : (hyperplaneIncidences P P : ℝ) = ((p ^ 2 + p + 1 : ℕ) : ℝ) * u := by
      dsimp [u]
      rw [hinc, ← hcard]
      push_cast
      rfl
    rw [h1]
    dsimp [pr]
    push_cast
    ring
  calc
    C * (u * Real.sqrt u + (maxCollinear P : ℝ) * u)
        ≤ M * (u * Real.sqrt u + (maxCollinear P : ℝ) * u) :=
      mul_le_mul_of_nonneg_right hCM (by positivity)
    _ ≤ M * (u * (2 * pr * Real.sqrt pr) + (2 * pr * Real.sqrt pr) * u) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith)
      · exact mul_le_mul_of_nonneg_left hsqrt_u hu_pos.le
      · exact mul_le_mul_of_nonneg_right hcoll_le hu_pos.le
    _ = 4 * M * (pr * Real.sqrt pr) * u := by ring
    _ < pr ^ 2 * u := mul_lt_mul_of_pos_right hprod_lt hu_pos
    _ < (pr ^ 2 + pr + 1) * u := mul_lt_mul_of_pos_right (by linarith) hu_pos
    _ = (hyperplaneIncidences P P : ℝ) := hinc_real.symm

/-- Necessity of Rudnev's characteristic cutoff `#P ≤ p ^ 2`: for every real constant `C`, there
exists a prime `p` such that the unrestricted `PointPlaneBound (ZMod p) C` fails. -/
theorem exists_prime_not_pointPlaneBound_zmod (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ PointPlaneBound (ZMod p) C := by
  obtain ⟨p, hp, P, -, -, -, hlt⟩ := exists_prime_finset_counterexample_pointPlaneBound C
  exact ⟨p, hp, fun hB ↦ not_le_of_gt hlt (hB.apply le_rfl)⟩

end FiniteFieldObstruction

/-! ### 3D base-case witness and collinear/coplanar sharpness obstructions -/

section CollinearCoplanarSharpness

private lemma maxCollinear_le_two_of_fin_three_indep {F V α : Type*} [Field F]
    [AddCommGroup V] [Module F V] (S : Finset α)
    (f : α → V) (hf : ∀ a, f a ≠ 0)
    (hinj : Function.Injective (fun a ↦ mk F (f a) (hf a)))
    (hindep : ∀ a₀ a₁ a₂ : α, a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ →
      ∀ c : Fin 3 → F, c 0 • f a₀ + c 1 • f a₁ + c 2 • f a₂ = 0 → c = 0) :
    maxCollinear (S.map ⟨fun a ↦ mk F (f a) (hf a), hinj⟩) ≤ 2 := by
  classical
  let emb : α ↪ ℙ F V := ⟨fun a ↦ mk F (f a) (hf a), hinj⟩
  refine maxCollinear_le_iff.mpr fun L hLP hL ↦ ?_
  by_contra hgt
  obtain ⟨x₀, hx₀, x₁, hx₁, x₂, hx₂, h01, h02, h12⟩ := Finset.two_lt_card.mp (not_le.mp hgt)
  obtain ⟨a₀, _, rfl⟩ := Finset.mem_map.mp (hLP hx₀)
  obtain ⟨a₁, _, rfl⟩ := Finset.mem_map.mp (hLP hx₁)
  obtain ⟨a₂, _, rfl⟩ := Finset.mem_map.mp (hLP hx₂)
  have ha01 : a₀ ≠ a₁ := fun h ↦ h01 (congr_arg emb h)
  have ha02 : a₀ ≠ a₂ := fun h ↦ h02 (congr_arg emb h)
  have ha12 : a₁ ≠ a₂ := fun h ↦ h12 (congr_arg emb h)
  obtain ⟨M, hMfin, hMrank, hLM⟩ := hL
  have hm₀ : f a₀ ∈ M.submodule := (Subspace.mem_submodule_iff M (hf a₀)).mpr (hLM hx₀)
  have hm₁ : f a₁ ∈ M.submodule := (Subspace.mem_submodule_iff M (hf a₁)).mpr (hLM hx₁)
  have hm₂ : f a₂ ∈ M.submodule := (Subspace.mem_submodule_iff M (hf a₂)).mpr (hLM hx₂)
  let φ : (Fin 3 → F) →ₗ[F] M.submodule :=
    { toFun c := ⟨c 0 • f a₀ + c 1 • f a₁ + c 2 • f a₂,
        add_mem (add_mem (M.submodule.smul_mem _ hm₀) (M.submodule.smul_mem _ hm₁))
          (M.submodule.smul_mem _ hm₂)⟩
      map_add' c d := by ext; simp [add_smul]; abel
      map_smul' r c := by ext; simp [smul_add, mul_smul] }
  have hφ_inj : Function.Injective φ := fun c d hcd ↦ by
    have hdiff : φ (c - d) = 0 := by rw [map_sub, hcd, sub_self]
    exact sub_eq_zero.mp (hindep a₀ a₁ a₂ ha01 ha02 ha12 (c - d) (congr_arg Subtype.val hdiff))
  have : Module.Finite F M.submodule := hMfin
  have h3 : 3 ≤ Module.finrank F M.submodule := by
    have hrange := (LinearEquiv.ofInjective φ hφ_inj).finrank_eq
    rw [Module.finrank_fin_fun] at hrange
    exact hrange.le.trans (Submodule.finrank_le (LinearMap.range φ))
  omega

private lemma exists_prime_finset_card_eq_zmod (m : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (S : Finset (ZMod p)), #S = m ∧ m < p ^ 2 := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (m + 1)
  have hmp : m < p := by omega
  let hp : Fact p.Prime := ⟨hp_prime⟩
  let emb : Fin m ↪ ZMod p :=
    ⟨fun i ↦ (i.1 : ZMod p), fun i j hij ↦ Fin.ext <| by
      have hval := congr_arg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt (i.2.trans hmp),
        ZMod.val_natCast_of_lt (j.2.trans hmp)] at hval⟩
  have hmp2 : m < p ^ 2 := lt_of_lt_of_le hmp (Nat.le_self_pow two_ne_zero p)
  exact ⟨p, hp, Finset.univ.map emb, by simp, hmp2⟩

private lemma line01Vec_ne_zero {F : Type*} [Field F] (t : F) :
    (![1, t, 0, 0] : Fin 4 → F) ≠ 0 := fun h ↦
  (one_ne_zero (α := F)) (by simpa using congr_fun h 0)

private lemma line23Vec_ne_zero {F : Type*} [Field F] (s : F) :
    (![0, 0, 1, s] : Fin 4 → F) ≠ 0 := fun h ↦
  (one_ne_zero (α := F)) (by simpa using congr_fun h 2)

private lemma collinear_pencil_of_finset {F : Type*} [Field F] (C : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hCk : C < (k : ℝ)) {S : Finset F} (hS : #S = k ^ 2) :
    ∃ P Q : Finset (ℙ F (Fin 4 → F)),
      #P = k ^ 2 ∧ #P = #Q ∧ IsCollinear (P : Set (ℙ F (Fin 4 → F))) ∧
        maxCollinear P = #P ∧ hyperplaneIncidences P Q = #P * #Q ∧
        C * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) < (hyperplaneIncidences P Q : ℝ) := by
  let embP : F ↪ ℙ F (Fin 4 → F) :=
    ⟨fun t ↦ mk F ![1, t, 0, 0] (line01Vec_ne_zero t), fun t₁ t₂ h ↦ by
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
      have ha0 : (a : F) = 1 := by simpa using congr_fun ha 0
      simpa [ha0] using (congr_fun ha 1).symm⟩
  let embQ : F ↪ ℙ F (Fin 4 → F) :=
    ⟨fun s ↦ mk F ![0, 0, 1, s] (line23Vec_ne_zero s), fun s₁ s₂ h ↦ by
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
      have ha2 : (a : F) = 1 := by simpa using congr_fun ha 2
      simpa [ha2] using (congr_fun ha 3).symm⟩
  let P : Finset (ℙ F (Fin 4 → F)) := S.map embP
  let Q : Finset (ℙ F (Fin 4 → F)) := S.map embQ
  have hPcard : #P = k ^ 2 := by simp [P, hS]
  have hQcard : #Q = k ^ 2 := by simp [Q, hS]
  have hPsub : (P : Set (ℙ F (Fin 4 → F))) ⊆
      (Submodule.span F ({Pi.single (0 : Fin 4) 1, Pi.single 1 1} :
        Set (Fin 4 → F))).projectivization := by
    rintro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    change mk F ![1, t, 0, 0] (line01Vec_ne_zero t) ∈ _
    rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, Submodule.mem_span_pair]
    refine ⟨1, t, ?_⟩
    ext i; fin_cases i <;> simp
  have hQsub : (Q : Set (ℙ F (Fin 4 → F))) ⊆
      (Submodule.span F ({Pi.single (2 : Fin 4) 1, Pi.single 3 1} :
        Set (Fin 4 → F))).projectivization := by
    rintro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    change mk F ![0, 0, 1, s] (line23Vec_ne_zero s) ∈ _
    rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, Submodule.mem_span_pair]
    refine ⟨1, s, ?_⟩
    ext i; fin_cases i <;> simp
  obtain ⟨hPcol, hM, hI⟩ := hyperplaneIncidences_dual_lines_eq_maxCollinear_mul_card hPsub hQsub
  rw [hM] at hI
  refine ⟨P, Q, hPcard, hPcard.trans hQcard.symm, hPcol, hM, hI, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hPr : (#P : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hPcard
  have hQr : (#Q : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hQcard
  have hsqrtP : Real.sqrt (#P : ℝ) = (k : ℝ) := by rw [hPr, Real.sqrt_sq hk_pos.le]
  have hIr : (hyperplaneIncidences P Q : ℝ) = (k : ℝ) ^ 4 := by
    rw [hI]; push_cast; rw [hPr, hQr]; ring
  rw [hIr, hQr, hsqrtP]
  have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 2 * (k : ℝ) := by positivity
  calc
    C * ((k : ℝ) ^ 2 * (k : ℝ)) < (k : ℝ) * ((k : ℝ) ^ 2 * (k : ℝ)) :=
      mul_lt_mul_of_pos_right hCk hk3_pos
    _ = (k : ℝ) ^ 4 := by ring

/-- Nontrivial 3D base-case witness in `ℙ ℚ (Fin 4 → ℚ)`: the four standard coordinate points and
planes form 4-element families `P = Q` with `maxCollinear P = 2` and `12` incidences. -/
theorem exists_fin_four_hyperplaneIncidences_pos_rat :
    ∃ P Q : Finset (ℙ ℚ (Fin 4 → ℚ)),
      #P = 4 ∧ #Q = 4 ∧ maxCollinear P = 2 ∧ hyperplaneIncidences P Q = 12 := by
  classical
  have he : ∀ i : Fin 4, (Pi.single i 1 : Fin 4 → ℚ) ≠ 0 := fun i h ↦
    (one_ne_zero (α := ℚ)) (by simpa using congr_fun h i)
  have hinj : Function.Injective (fun i : Fin 4 ↦ mk ℚ (Pi.single i 1 : Fin 4 → ℚ) (he i)) :=
    fun i j hij ↦ by
      by_contra hne
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℚ _ _ (he i) (he j)).mp hij
      exact (one_ne_zero (α := ℚ)) (by simpa [hne] using (congr_fun ha i).symm)
  let emb : Fin 4 ↪ ℙ ℚ (Fin 4 → ℚ) := ⟨fun i ↦ mk ℚ _ (he i), hinj⟩
  let P : Finset (ℙ ℚ (Fin 4 → ℚ)) := Finset.univ.map emb
  have hcard : #P = 4 := by simp [P]
  have hmax_le : maxCollinear P ≤ 2 :=
    maxCollinear_le_two_of_fin_three_indep Finset.univ (fun i : Fin 4 ↦ (Pi.single i 1 : Fin 4 → ℚ))
      he hinj fun a₀ a₁ a₂ h01 h02 h12 c hc ↦ by
        have h0 : c 0 = 0 := by simpa [h01.symm, h02.symm] using congr_fun hc a₀
        have h1 : c 1 = 0 := by simpa [h01, h12.symm] using congr_fun hc a₁
        have h2 : c 2 = 0 := by simpa [h02, h12] using congr_fun hc a₂
        ext j; fin_cases j <;> assumption
  have hmax : maxCollinear P = 2 := le_antisymm hmax_le (two_le_maxCollinear (by omega))
  have horth_iff : ∀ i j : Fin 4, (emb i).orthogonal (emb j) ↔ i ≠ j := fun i j ↦ by
    change (mk ℚ _ (he i)).orthogonal (mk ℚ _ (he j)) ↔ i ≠ j
    rw [orthogonal_mk]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdeg : ∀ i : Fin 4, incidentDegree P (emb i) = 3 := fun i ↦ by
    rw [incidentDegree_eq_card_filter]
    have hmap : {q ∈ P | (emb i).orthogonal q} =
        ({j ∈ (Finset.univ : Finset (Fin 4)) | i ≠ j}).map emb := by
      ext q
      simp only [P, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, horth⟩; exact ⟨j, (horth_iff i j).mp horth, rfl⟩
      · rintro ⟨j, hij, rfl⟩; exact ⟨⟨j, rfl⟩, (horth_iff i j).mpr hij⟩
    rw [hmap, Finset.card_map]
    fin_cases i <;> decide
  refine ⟨P, P, hcard, hcard, hmax, ?_⟩
  rw [← sum_incidentDegree_left, Finset.sum_map]
  simp [hdeg]

/-- Necessity of the `maxCollinear P * #Q` term over `ℚ`: for every real constant `C`, there exist
equal-sized collinear point and plane-pencil families `P, Q ⊆ ℙ ℚ (Fin 4 → ℚ)` with
`I(P, Q) = #P * #Q > C * (#Q * √(#P))`. -/
theorem exists_collinear_pencil_counterexample_without_maxCollinear_rat (C : ℝ) :
    ∃ P Q : Finset (ℙ ℚ (Fin 4 → ℚ)),
      #P = #Q ∧ IsCollinear (P : Set (ℙ ℚ (Fin 4 → ℚ))) ∧ maxCollinear P = #P ∧
        hyperplaneIncidences P Q = #P * #Q ∧
        C * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) < (hyperplaneIncidences P Q : ℝ) := by
  let k : ℕ := ⌊max C 1⌋₊ + 1
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hCk : C < (k : ℝ) :=
    (le_max_left C 1).trans_lt (by simpa [k] using Nat.lt_floor_add_one (max C 1))
  let S : Finset ℚ := (Finset.range (k ^ 2)).map ⟨Nat.cast, Nat.cast_injective⟩
  obtain ⟨P, Q, -, hPQ, hPcol, hM, hI, hlt⟩ :=
    collinear_pencil_of_finset (F := ℚ) C hk_ge hCk (S := S) (by simp [S])
  exact ⟨P, Q, hPQ, hPcol, hM, hI, hlt⟩

/-- Necessity of the `maxCollinear P * #Q` term over prime fields `ZMod p` below the `#P < p ^ 2`
cutoff: for every real constant `C`, there exist a prime `p` and equal-sized collinear point and
plane-pencil families `P, Q ⊆ ℙ (ZMod p) (Fin 4 → ZMod p)` with `#P < p ^ 2` and
`I(P, Q) = #P * #Q > C * (#Q * √(#P))`. -/
theorem exists_prime_collinear_pencil_counterexample_without_maxCollinear_zmod (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (P Q : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))),
      #P = #Q ∧ #P < p ^ 2 ∧ IsCollinear (P : Set (ℙ (ZMod p) (Fin 4 → ZMod p))) ∧
        maxCollinear P = #P ∧ hyperplaneIncidences P Q = #P * #Q ∧
        C * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) < (hyperplaneIncidences P Q : ℝ) := by
  let k : ℕ := ⌊max C 1⌋₊ + 1
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hCk : C < (k : ℝ) :=
    (le_max_left C 1).trans_lt (by simpa [k] using Nat.lt_floor_add_one (max C 1))
  obtain ⟨p, hp, S, hS, hlt_p2⟩ := exists_prime_finset_card_eq_zmod (k ^ 2)
  obtain ⟨P, Q, hPcard, hPQ, hPcol, hM, hI, hlt⟩ :=
    collinear_pencil_of_finset (F := ZMod p) C hk_ge hCk hS
  exact ⟨p, hp, P, Q, hPQ, hPcard ▸ hlt_p2, hPcol, hM, hI, hlt⟩

/-- Coplanar conic embedding `F ↪ ℙ F (Fin 4 → F)` over a field `F`, sending `t` to the projective
point `[(1, t, t ^ 2, 0)]` in the coordinate plane `x₃ = 0`. -/
@[expose]
def conicPlaneEmbedding (F : Type*) [Field F] : F ↪ ℙ F (Fin 4 → F) where
  toFun t := mk F ![1, t, t ^ 2, 0] (fun h ↦ (one_ne_zero (α := F)) (by simpa using congr_fun h 0))
  inj' t₁ t₂ h := by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
    have ha0 : (a : F) = 1 := by simpa using congr_fun ha 0
    simpa [ha0] using (congr_fun ha 1).symm

/-- Definitional unfolding of `PaperLib.Projectivization.conicPlaneEmbedding`. -/
theorem conicPlaneEmbedding_def (F : Type*) [Field F] :
    conicPlaneEmbedding F =
      { toFun := fun t ↦
          mk F ![1, t, t ^ 2, 0] (fun h ↦ (one_ne_zero (α := F)) (by simpa using congr_fun h 0))
        inj' := (conicPlaneEmbedding F).inj' } := rfl

/-- Evaluation of `PaperLib.Projectivization.conicPlaneEmbedding` in homogeneous coordinates. -/
@[simp, grind =]
theorem conicPlaneEmbedding_apply (F : Type*) [Field F] (t : F) :
    conicPlaneEmbedding F t =
      mk F ![1, t, t ^ 2, 0] (fun h ↦ (one_ne_zero (α := F)) (by simpa using congr_fun h 0)) := rfl

/-- Over any field `F` (including characteristic `2`), no three distinct points on the coplanar
conic `t ↦ [(1, t, t ^ 2, 0)]` are collinear, so `maxCollinear (S.map (conicPlaneEmbedding F)) ≤ 2`
for every finite subset `S : Finset F`. -/
theorem maxCollinear_map_conicPlaneEmbedding_le_two {F : Type*} [Field F] (S : Finset F) :
    maxCollinear (S.map (conicPlaneEmbedding F)) ≤ 2 := by
  have hne : ∀ t : F, (![1, t, t ^ 2, 0] : Fin 4 → F) ≠ 0 := fun t h ↦
    (one_ne_zero (α := F)) (by simpa using congr_fun h 0)
  have hmap : S.map (conicPlaneEmbedding F) =
      S.map ⟨fun t ↦ mk F ![1, t, t ^ 2, 0] (hne t), (conicPlaneEmbedding F).inj'⟩ := rfl
  rw [hmap]
  refine maxCollinear_le_two_of_fin_three_indep S (fun t : F ↦ (![1, t, t ^ 2, 0] : Fin 4 → F))
    hne (conicPlaneEmbedding F).inj' fun t₀ t₁ t₂ h01 h02 h12 c hc ↦ ?_
  have h0 : c 0 + c 1 + c 2 = 0 := by simpa using congr_fun hc 0
  have h1 : c 0 * t₀ + c 1 * t₁ + c 2 * t₂ = 0 := by simpa using congr_fun hc 1
  have h2 : c 0 * t₀ ^ 2 + c 1 * t₁ ^ 2 + c 2 * t₂ ^ 2 = 0 := by simpa using congr_fun hc 2
  have hc2_prod : c 2 * (t₂ - t₀) * (t₂ - t₁) = 0 := by
    calc
      c 2 * (t₂ - t₀) * (t₂ - t₁)
          = (c 0 * t₀ ^ 2 + c 1 * t₁ ^ 2 + c 2 * t₂ ^ 2) -
              (t₀ + t₁) * (c 0 * t₀ + c 1 * t₁ + c 2 * t₂) +
              t₀ * t₁ * (c 0 + c 1 + c 2) := by ring
      _ = 0 := by rw [h0, h1, h2]; ring
  have hc2 : c 2 = 0 := by
    simpa [sub_ne_zero.mpr h02.symm, sub_ne_zero.mpr h12.symm] using hc2_prod
  have hc1_prod : c 1 * (t₁ - t₀) = 0 := by
    calc
      c 1 * (t₁ - t₀)
          = (c 0 * t₀ + c 1 * t₁ + c 2 * t₂) - t₀ * (c 0 + c 1 + c 2) - c 2 * (t₂ - t₀) := by ring
      _ = 0 := by rw [h0, h1, hc2]; ring
  have hc1 : c 1 = 0 := by simpa [sub_ne_zero.mpr h01.symm] using hc1_prod
  have hc0 : c 0 = 0 := by rw [hc1, hc2, add_zero, add_zero] at h0; exact h0
  ext i; fin_cases i <;> assumption

private lemma coplanar_counterexample_of_finset {F : Type*} [Field F] (C : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hCk : 3 * max C 1 < (k : ℝ)) {S : Finset F} (hS : #S = k ^ 2) :
    ∃ P Q : Finset (ℙ F (Fin 4 → F)),
      #P = k ^ 2 ∧ #Q = 1 ∧ maxCollinear P ≤ 2 ∧ hyperplaneIncidences P Q = #P ∧
        C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) <
          (hyperplaneIncidences P Q : ℝ) := by
  have he3 : (Pi.single (3 : Fin 4) 1 : Fin 4 → F) ≠ 0 := fun h ↦
    (one_ne_zero (α := F)) (by simpa using congr_fun h 3)
  let P : Finset (ℙ F (Fin 4 → F)) := S.map (conicPlaneEmbedding F)
  let q₀ : ℙ F (Fin 4 → F) := mk F (Pi.single 3 1) he3
  let Q : Finset (ℙ F (Fin 4 → F)) := {q₀}
  have hPcard : #P = k ^ 2 := by simp [P, hS]
  have hQcard : #Q = 1 := Finset.card_singleton q₀
  have hmax : maxCollinear P ≤ 2 := maxCollinear_map_conicPlaneEmbedding_le_two S
  have hinc : hyperplaneIncidences P Q = #P := by
    have hall : ∀ p ∈ P, ∀ q ∈ Q, p.orthogonal q := by
      intro p hp q hq
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hp
      obtain rfl : q = q₀ := Finset.mem_singleton.mp hq
      rw [conicPlaneEmbedding_apply, orthogonal_mk]
      simp [Fin.sum_univ_four, dotProduct]
    simpa [hQcard] using hyperplaneIncidences_eq_card_mul_card_of_forall_orthogonal hall
  refine ⟨P, Q, hPcard, hQcard, hmax, hinc, ?_⟩
  let M : ℝ := max C 1
  have hM_ge : 1 ≤ M := le_max_right C 1
  have hCM : C ≤ M := le_max_left C 1
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le one_pos hk_ge
  have hPr : (#P : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hPcard
  have hQr : (#Q : ℝ) = 1 := by exact_mod_cast hQcard
  have hsqrtP : Real.sqrt (#P : ℝ) = (k : ℝ) := by rw [hPr, Real.sqrt_sq hk_pos.le]
  have hmaxr : (maxCollinear P : ℝ) ≤ 2 := by exact_mod_cast hmax
  have hIr : (hyperplaneIncidences P Q : ℝ) = (k : ℝ) ^ 2 := by
    rw [hinc]; exact hPr
  rw [hIr, hQr, hsqrtP, one_mul, mul_one]
  calc
    C * ((k : ℝ) + (maxCollinear P : ℝ))
        ≤ M * ((k : ℝ) + (maxCollinear P : ℝ)) :=
      mul_le_mul_of_nonneg_right hCM (by positivity)
    _ ≤ M * (3 * (k : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = (3 * M) * (k : ℝ) := by ring
    _ < (k : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_right hCk hk_pos
    _ = (k : ℝ) ^ 2 := by ring

/-- Necessity of the `#P ≤ #Q` hypothesis over `ℚ`: for every real constant `C`, there exist a
coplanar conic point set `P` (`maxCollinear P ≤ 2`) and a singleton plane `Q` (`#Q = 1`) in
`ℙ ℚ (Fin 4 → ℚ)` with `I(P, Q) = #P > C * (#Q * √(#P) + maxCollinear P * #Q)`. -/
theorem exists_coplanar_counterexample_without_card_le_rat (C : ℝ) :
    ∃ P Q : Finset (ℙ ℚ (Fin 4 → ℚ)),
      #Q = 1 ∧ maxCollinear P ≤ 2 ∧ hyperplaneIncidences P Q = #P ∧
        C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) <
          (hyperplaneIncidences P Q : ℝ) := by
  let k : ℕ := ⌊3 * max C 1⌋₊ + 1
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hCk : 3 * max C 1 < (k : ℝ) := by simpa [k] using Nat.lt_floor_add_one (3 * max C 1)
  let S : Finset ℚ := (Finset.range (k ^ 2)).map ⟨Nat.cast, Nat.cast_injective⟩
  obtain ⟨P, Q, -, hQ, hmax, hinc, hlt⟩ :=
    coplanar_counterexample_of_finset (F := ℚ) C hk_ge hCk (S := S) (by simp [S])
  exact ⟨P, Q, hQ, hmax, hinc, hlt⟩

/-- Necessity of the `#P ≤ #Q` hypothesis over prime fields `ZMod p` below the `#P < p ^ 2`
cutoff: for every real constant `C`, there exist a prime `p`, a coplanar conic point set `P`
(`#P < p ^ 2`, `maxCollinear P ≤ 2`), and a singleton plane `Q` (`#Q = 1`) in
`ℙ (ZMod p) (Fin 4 → ZMod p)` with `I(P, Q) = #P > C * (#Q * √(#P) + maxCollinear P * #Q)`. -/
theorem exists_prime_coplanar_counterexample_without_card_le_zmod (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (P Q : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))),
      #P < p ^ 2 ∧ #Q = 1 ∧ maxCollinear P ≤ 2 ∧ hyperplaneIncidences P Q = #P ∧
        C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) <
          (hyperplaneIncidences P Q : ℝ) := by
  let k : ℕ := ⌊3 * max C 1⌋₊ + 1
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hCk : 3 * max C 1 < (k : ℝ) := by simpa [k] using Nat.lt_floor_add_one (3 * max C 1)
  obtain ⟨p, hp, S, hS, hlt_p2⟩ := exists_prime_finset_card_eq_zmod (k ^ 2)
  obtain ⟨P, Q, hPcard, hQ, hmax, hinc, hlt⟩ :=
    coplanar_counterexample_of_finset (F := ZMod p) C hk_ge hCk hS
  exact ⟨p, hp, P, Q, hPcard ▸ hlt_p2, hQ, hmax, hinc, hlt⟩

/-- Failure of any uniform unrestricted `PointPlaneBound (ZMod p) C` across all primes `p`. -/
theorem not_exists_uniform_pointPlaneBound_zmod :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], PointPlaneBound (ZMod p) C := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp, hnot⟩ := exists_prime_not_pointPlaneBound_zmod C
  exact hnot (@hC p hp)

end CollinearCoplanarSharpness

/-! ### Rudnev extremal corollaries over prime fields and in the non-degenerate regime -/

section RudnevExtremalCorollaries

universe u

private lemma hyperplaneIncidences_le_two_mul_of_maxCollinear_le_sqrt {F : Type*} [Field F]
    {P Q : Finset (ℙ F (Fin 4 → F))} {C : ℝ} (hC : 0 < C)
    (hinc : (hyperplaneIncidences P Q : ℝ) ≤
      C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)))
    (hcoll : (maxCollinear P : ℝ) ≤ Real.sqrt (#P : ℝ)) :
    (hyperplaneIncidences P Q : ℝ) ≤ 2 * C * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) := by
  have hq : 0 ≤ (#Q : ℝ) := Nat.cast_nonneg #Q
  have hle : (maxCollinear P : ℝ) * (#Q : ℝ) ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) := by
    rw [mul_comm (#Q : ℝ)]
    exact mul_le_mul_of_nonneg_right hcoll hq
  calc
    (hyperplaneIncidences P Q : ℝ)
        ≤ C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) := hinc
    _ ≤ C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#Q : ℝ) * Real.sqrt (#P : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hle _) hC.le
    _ = 2 * C * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) := by ring

/-- Uniform prime-field Rudnev point–plane incidence bound with explicit lower bound `1 / 2 ≤ C`
on the absolute constant. -/
theorem exists_const_one_half_le_rudnevPointPlaneBound_zmod :
    ∃ C : ℝ, (1 : ℝ) / 2 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime], RudnevPointPlaneBound (ZMod p) p C := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{0}
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨C, (hU.rudnevPointPlaneBound_zmod 2).one_half_le (by decide),
    fun p _ ↦ hU.rudnevPointPlaneBound_zmod p⟩

/-- Uniform prime-field point–plane incidence bound for all primes `p` and all finite point and
plane families `P, Q ⊆ ℙ (ZMod p) (Fin 4 → ZMod p)` with `#P ≤ #Q` and `#P ≤ p ^ 2`. -/
theorem exists_const_hyperplaneIncidences_le_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P Q : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))),
        #P ≤ #Q → #P ≤ p ^ 2 →
          (hyperplaneIncidences P Q : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{0}
  exact ⟨C, hU.pos, fun p _ P Q hPQ hP ↦ (hU.rudnevPointPlaneBound_zmod p).apply hPQ hP⟩

/-- Non-degenerate characteristic-zero Rudnev bound: under `#P ≤ #Q` and
`maxCollinear P ≤ √(#P)`, point–plane incidences satisfy `I(P, Q) ≤ C * (#Q * √(#P))` uniformly
over all characteristic-zero fields in `Type u`. -/
theorem exists_const_hyperplaneIncidences_le_of_maxCollinear_le_sqrt_charZero :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [CharZero F] (P Q : Finset (ℙ F (Fin 4 → F))),
        #P ≤ #Q → (maxCollinear P : ℝ) ≤ Real.sqrt (#P : ℝ) →
          (hyperplaneIncidences P Q : ℝ) ≤ C * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := rudnev_point_plane_incidence.{u}
  refine ⟨2 * C, by positivity, fun F _ _ P Q hPQ hcoll ↦ ?_⟩
  have : CharP F 0 := CharP.ofCharZero F
  exact hyperplaneIncidences_le_two_mul_of_maxCollinear_le_sqrt hCpos
    (hC F 0 P Q hPQ fun h ↦ (h rfl).elim) hcoll

/-- Non-degenerate positive-characteristic Rudnev bound: under `#P ≤ #Q`, `#P ≤ p ^ 2`, and
`maxCollinear P ≤ √(#P)`, point–plane incidences satisfy `I(P, Q) ≤ C * (#Q * √(#P))` uniformly
over all fields of positive characteristic `p ≠ 0` in `Type u`. -/
theorem exists_const_hyperplaneIncidences_le_of_maxCollinear_le_sqrt_charP :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (P Q : Finset (ℙ F (Fin 4 → F))),
          #P ≤ #Q → #P ≤ p ^ 2 → (maxCollinear P : ℝ) ≤ Real.sqrt (#P : ℝ) →
            (hyperplaneIncidences P Q : ℝ) ≤ C * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{u}
  exact ⟨2 * C, mul_pos two_pos hU.pos, fun F _ p _ hp P Q hPQ hP hcoll ↦
    hyperplaneIncidences_le_two_mul_of_maxCollinear_le_sqrt hU.pos
      ((hU.rudnevPointPlaneBound F p hp).apply hPQ hP) hcoll⟩

/-- Non-degenerate prime-field Rudnev bound: under `#P ≤ #Q`, `#P ≤ p ^ 2`, and
`maxCollinear P ≤ √(#P)`, point–plane incidences in `ℙ (ZMod p) (Fin 4 → ZMod p)` satisfy
`I(P, Q) ≤ C * (#Q * √(#P))` uniformly over all primes `p`. -/
theorem exists_const_hyperplaneIncidences_le_of_maxCollinear_le_sqrt_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P Q : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))),
        #P ≤ #Q → #P ≤ p ^ 2 → (maxCollinear P : ℝ) ≤ Real.sqrt (#P : ℝ) →
          (hyperplaneIncidences P Q : ℝ) ≤ C * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_hyperplaneIncidences_le_of_maxCollinear_le_sqrt_charP.{0}
  exact ⟨C, hCpos, fun p _ P Q hPQ hP hcoll ↦
    hC (ZMod p) p (Fact.out : p.Prime).ne_zero P Q hPQ hP hcoll⟩

end RudnevExtremalCorollaries

end PaperLib.Projectivization
