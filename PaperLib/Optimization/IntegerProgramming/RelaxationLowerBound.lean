module

public import PaperLib.Optimization.IntegerProgramming.RelaxationComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Averkov–Schymura Lower Bound on Polyhedral Relaxation Complexity

This module establishes the general affine-dimension lower bound on the polyhedral relaxation
complexity of finite integer point sets (Averkov and Schymura, 2022), together with logarithmic
corollaries, specialization to the discrete standard simplex, and sharpness witnesses:

- **Facet-fiber dimension bound and exponential lower bound**: for any finite index type `ι`, any
  finite set `X ⊆ (ι → ℤ)`, and any polyhedral relaxation `P ⊆ (ι → ℝ)` of `X` with
  `m = polyhedronFacetCount P` facets, partitioning `X` by active facet subsets and applying
  Dirichlet's simultaneous Diophantine approximation on each positive-dimensional fiber yields
  `2 * Convex.affineDim (Pi.intCastAddMonoidHom ι '' X) ≤ m * 2 ^ m`
  (`averkov_schymura_two_mul_affineDim_le`, `averkov_schymura_two_mul_affineDim_le_of_le_natCast`).
- **Logarithmic relaxation-complexity bound**: whenever `X` is finite with affine dimension `d ≥ 1`
  and `relaxationComplexity X ≤ m`, one has `Real.log d / (2 * Real.log 2) ≤ m`
  (`averkov_schymura_log_le`), specializing on `stdDiscreteSimplex ι` to
  `Real.log (Fintype.card ι) / (2 * Real.log 2) ≤ m`
  (`averkov_schymura_log_card_le_of_stdDiscreteSimplex`).
- **Base-case evaluations and hypothesis sharpness**: exact values
  `relaxationComplexity (stdDiscreteSimplex (Fin 0)) = 0` and
  `relaxationComplexity (stdDiscreteSimplex (Fin 1)) = 2`, together with the full lattice witness
  `Set.univ : Set (Fin d → ℤ)` showing that finiteness of `X` is essential
  (`exists_infinite_affineDim_eq_relaxationComplexity_zero`).

## Main declarations

- `Optimization.IntegerProgramming.averkov_schymura_two_mul_affineDim_le`,
  `Optimization.IntegerProgramming.averkov_schymura_two_mul_affineDim_le_of_le_natCast`,
  `Optimization.IntegerProgramming.averkov_schymura_log_le`.
- `Optimization.IntegerProgramming.averkov_schymura_two_mul_card_le_of_stdDiscreteSimplex`,
  `Optimization.IntegerProgramming.averkov_schymura_log_card_le_of_stdDiscreteSimplex`.
- `Optimization.IntegerProgramming.relaxationComplexity_stdDiscreteSimplex_fin_zero`,
  `Optimization.IntegerProgramming.relaxationComplexity_stdDiscreteSimplex_fin_one`,
  `Optimization.IntegerProgramming.exists_infinite_affineDim_eq_relaxationComplexity_zero`.
-/

public section

open Set

namespace Optimization.IntegerProgramming

/-! ### 1. Combinatorial, Diophantine, and linear-algebraic preliminaries -/

section Preliminaries

private lemma two_mul_sum_sub_card (m : ℕ) :
    2 * ∑ I : Finset (Fin m), (m - I.card) = m * 2 ^ m := by
  have hsymm : (∑ I : Finset (Fin m), (m - Iᶜ.card)) = ∑ I : Finset (Fin m), (m - I.card) :=
    Fintype.sum_equiv
      (Function.Involutive.toPerm (Compl.compl : Finset (Fin m) → Finset (Fin m)) compl_involutive)
      _ _ fun _ ↦ rfl
  calc 2 * ∑ I : Finset (Fin m), (m - I.card)
      = (∑ I : Finset (Fin m), (m - I.card)) + ∑ I : Finset (Fin m), (m - Iᶜ.card) := by
        rw [two_mul, hsymm]
    _ = ∑ I : Finset (Fin m), ((m - I.card) + (m - Iᶜ.card)) := Finset.sum_add_distrib.symm
    _ = ∑ _I : Finset (Fin m), m := Finset.sum_congr rfl fun I _ ↦ by
        have h1 : I.card ≤ m := by simpa using I.card_le_univ
        have h2 : Iᶜ.card = m - I.card := by simpa using Finset.card_compl I
        omega
    _ = m * 2 ^ m := by simp [Finset.card_univ, Fintype.card_finset, mul_comm]

private lemma exists_dirichlet_approx {k M : ℕ} (hM : 1 ≤ M) (w : Fin k → ℝ) :
    ∃ (q : ℕ) (z : Fin k → ℤ), 1 ≤ q ∧
      ‖Pi.intCastAddMonoidHom (Fin k) z - (q : ℝ) • w‖ < 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℕ → Fin k → ℝ := fun r s ↦ (M : ℝ) * Int.fract ((r : ℝ) * w s)
  have hfl_nn (r : ℕ) (s : Fin k) : 0 ≤ ⌊u r s⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have hfl_lt (r : ℕ) (s : Fin k) : ⌊u r s⌋ < (M : ℤ) :=
    Int.floor_lt.mpr (by simpa [u] using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM_pos)
  let cell : Fin (M ^ k + 1) → (Fin k → Fin M) := fun r s ↦
    ⟨⌊u r.1 s⌋.toNat, by have := hfl_nn r.1 s; have := hfl_lt r.1 s; omega⟩
  obtain ⟨r₁, r₂, hr_ne, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  have hfl_eq (s : Fin k) : ⌊u r₁.1 s⌋ = ⌊u r₂.1 s⌋ := by
    have hnat : ⌊u r₁.1 s⌋.toNat = ⌊u r₂.1 s⌋.toNat := congrArg Fin.val (congrFun hcell s)
    have := hfl_nn r₁.1 s; have := hfl_nn r₂.1 s; omega
  suffices ∀ a b : ℕ, a < b → (∀ s : Fin k, ⌊u a s⌋ = ⌊u b s⌋) →
      ∃ (q : ℕ) (z : Fin k → ℤ), 1 ≤ q ∧
        ‖Pi.intCastAddMonoidHom (Fin k) z - (q : ℝ) • w‖ < 1 / (M : ℝ) by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt | hgt
    · exact this r₁.1 r₂.1 hlt hfl_eq
    · exact this r₂.1 r₁.1 hgt fun s ↦ (hfl_eq s).symm
  intro a b hab heq
  refine ⟨b - a, fun s ↦ ⌊(b : ℝ) * w s⌋ - ⌊(a : ℝ) * w s⌋, by omega,
    (pi_norm_lt_iff (one_div_pos.mpr hM_pos)).mpr fun s ↦ ?_⟩
  have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
  have hdiff : ((⌊(b : ℝ) * w s⌋ - ⌊(a : ℝ) * w s⌋ : ℤ) : ℝ) - ((b - a : ℕ) : ℝ) * w s =
      Int.fract ((a : ℝ) * w s) - Int.fract ((b : ℝ) * w s) := by
    rw [hba]; push_cast
    linarith [Int.floor_add_fract ((a : ℝ) * w s), Int.floor_add_fract ((b : ℝ) * w s)]
  have hfl_cast : (⌊u a s⌋ : ℝ) = (⌊u b s⌋ : ℝ) := by exact_mod_cast heq s
  have habs_M : (M : ℝ) * |Int.fract ((a : ℝ) * w s) - Int.fract ((b : ℝ) * w s)| < 1 := by
    rw [← abs_of_pos hM_pos, ← abs_mul,
      show (M : ℝ) * (Int.fract ((a : ℝ) * w s) - Int.fract ((b : ℝ) * w s)) = u a s - u b s
        by dsimp only [u]; ring]
    exact abs_lt.mpr ⟨by linarith [Int.floor_le (u a s), Int.lt_floor_add_one (u b s)],
      by linarith [Int.lt_floor_add_one (u a s), Int.floor_le (u b s)]⟩
  change |((⌊(b : ℝ) * w s⌋ - ⌊(a : ℝ) * w s⌋ : ℤ) : ℝ) - ((b - a : ℕ) : ℝ) * w s| < 1 / (M : ℝ)
  rwa [hdiff, lt_div_iff₀' hM_pos]

private lemma exists_linearIndependent_sub_of_mem {ι : Type*} [Finite ι]
    {S : Set (ι → ℤ)} {z₀ : ι → ℤ} (hz₀ : z₀ ∈ S) :
    ∃ z : Fin (Convex.affineDim (Pi.intCastAddMonoidHom ι '' S)) → (ι → ℤ),
      (∀ s, z s ∈ S) ∧
      LinearIndependent ℝ (fun s ↦
        Pi.intCastAddMonoidHom ι (z s) - Pi.intCastAddMonoidHom ι z₀) := by
  classical
  let _ := Fintype.ofFinite ι
  let x₀ : ι → ℝ := Pi.intCastAddMonoidHom ι z₀
  let Sℝ : Set (ι → ℝ) := Pi.intCastAddMonoidHom ι '' S
  let T : Set (ι → ℝ) := (fun z : ι → ℤ ↦ Pi.intCastAddMonoidHom ι z - x₀) '' S
  have hspan : Submodule.span ℝ T = vectorSpan ℝ Sℝ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact vsub_mem_vectorSpan ℝ ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩
      dsimp only
      rw [show Pi.intCastAddMonoidHom ι z₁ -ᵥ Pi.intCastAddMonoidHom ι z₂ =
          (Pi.intCastAddMonoidHom ι z₁ - x₀) - (Pi.intCastAddMonoidHom ι z₂ - x₀) by
        simp [vsub_eq_sub]]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨z₁, hz₁, rfl⟩) (Submodule.subset_span ⟨z₂, hz₂, rfl⟩)
  obtain ⟨B, hBT, hspanB, hliB⟩ := exists_linearIndependent ℝ T
  let bB := Module.Basis.span hliB
  have _ : Finite B := Module.Finite.finite_basis bB
  let _ : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = Convex.affineDim Sℝ := by
    have hfr := Module.finrank_eq_card_basis bB
    rw [Subtype.range_coe, hspanB, hspan, ← Convex.affineDim_def] at hfr
    exact hfr.symm
  let e : Fin (Convex.affineDim Sℝ) ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  choose z hzS hzx using fun s : Fin (Convex.affineDim Sℝ) ↦ hBT (e s).2
  refine ⟨z, hzS, ?_⟩
  rw [show (fun s ↦ Pi.intCastAddMonoidHom ι (z s) - x₀) = fun s ↦ (e s).1 from funext hzx]
  exact hliB.comp e e.injective

private lemma finrank_finsetSup_le_sum {α E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (s : Finset α) (f : α → Submodule ℝ E) :
    Module.finrank ℝ (s.sup f : Submodule ℝ E) ≤ ∑ a ∈ s, Module.finrank ℝ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, finrank_bot, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank (f a) (s.sup f)).trans
      (Nat.add_le_add_left ih _)

private lemma exists_nonpos_direction_of_card_le {k : ℕ} {α : Type*} [Fintype α]
    (hk : 1 ≤ k) (hcard : Fintype.card α ≤ k) (ℓ : α → ((Fin k → ℝ) →ₗ[ℝ] ℝ)) :
    ∃ w : Fin k → ℝ, w ≠ 0 ∧ ∀ j : α, ℓ j w ≤ 0 := by
  let L : (Fin k → ℝ) →ₗ[ℝ] (α → ℝ) := LinearMap.pi ℓ
  by_cases hinj : Function.Injective L
  · have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hfr_dom : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
    have hfr_cod : Module.finrank ℝ (α → ℝ) = Fintype.card α := Module.finrank_pi ℝ
    have hfr_eq : Module.finrank ℝ (Fin k → ℝ) = Module.finrank ℝ (α → ℝ) := by omega
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp hinj
      (fun _ ↦ -1)
    obtain ⟨j₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    refine ⟨w, fun hw0 ↦ ?_, fun j ↦ ?_⟩
    · have h0 : L w j₀ = 0 := by simp [hw0]
      linarith [congrFun hw j₀]
    · change L w j ≤ 0; linarith [congrFun hw j]
  · obtain ⟨w, hw_mem, hw_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp hinj)
    refine ⟨w, hw_ne, fun j ↦ ?_⟩
    have hj : L w j = 0 := by rw [LinearMap.mem_ker.mp hw_mem]; rfl
    exact hj.le

private lemma infinite_intPoints_of_nonpos_direction {k : ℕ} {α : Type*}
    {ℓ : α → ((Fin k → ℝ) →ₗ[ℝ] ℝ)} {b : α → ℝ} {w : Fin k → ℝ}
    (hw_ne : w ≠ 0) (hw_nonpos : ∀ j, ℓ j w ≤ 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε : ∀ v : Fin k → ℝ, ‖v‖ < ε → ∀ j, ℓ j v ≤ b j) :
    ¬ {u : Fin k → ℤ | ∀ j, ℓ j (Pi.intCastAddMonoidHom (Fin k) u) ≤ b j}.Finite := by
  intro hSZ_fin
  set SZ : Set (Fin k → ℤ) := {u | ∀ j, ℓ j (Pi.intCastAddMonoidHom (Fin k) u) ≤ b j}
  let N : ℕ := SZ.ncard
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 (max (1 / ‖w‖) ((N + 2 : ℝ) / ε)))
  have h1_lt_M : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_ge_one : 1 ≤ M := Nat.le_of_lt (by exact_mod_cast h1_lt_M)
  have hinv_lt_w : 1 / (M : ℝ) < ‖w‖ := by
    have hlt : 1 / ‖w‖ < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM_gt
    rwa [div_lt_iff₀ hw_pos, mul_comm, ← div_lt_iff₀ hM_pos] at hlt
  have hN_mul_lt : (N + 2 : ℝ) * (1 / (M : ℝ)) < ε := by
    have hlt : (N + 2 : ℝ) / ε < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM_gt
    rw [div_lt_iff₀ hε_pos] at hlt
    rwa [mul_one_div, div_lt_iff₀ hM_pos, mul_comm]
  obtain ⟨q, zApprox, hq_ge, hv_lt⟩ := exists_dirichlet_approx hM_ge_one w
  let v : Fin k → ℝ := Pi.intCastAddMonoidHom (Fin k) zApprox - (q : ℝ) • w
  have hzApprox_ne : zApprox ≠ 0 := fun hz0 ↦ by
    have hq_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have hnorm_v : ‖v‖ = (q : ℝ) * ‖w‖ := by
      rw [show v = -((q : ℝ) • w) by simp [v, hz0], norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity)]
    linarith [show ‖w‖ ≤ ‖v‖ by rw [hnorm_v]; nlinarith, ( hv_lt : ‖v‖ < 1 / (M : ℝ) )]
  have hmem_SZ : ∀ t ∈ Finset.Icc 1 (N + 1), (t : ℤ) • zApprox ∈ SZ := fun t ht ↦ by
    have ht_le : t ≤ N + 1 := (Finset.mem_Icc.mp ht).2
    have huR : Pi.intCastAddMonoidHom (Fin k) ((t : ℤ) • zApprox) =
        ((t * q : ℕ) : ℝ) • w + (t : ℝ) • v := by
      ext s
      have hv_s : (zApprox s : ℝ) = (q : ℝ) * w s + v s := by simp [v]
      change (((t : ℤ) * zApprox s : ℤ) : ℝ) = ((t * q : ℕ) : ℝ) * w s + (t : ℝ) * v s
      push_cast; rw [hv_s]; ring
    have htv_lt : ‖(t : ℝ) • v‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg t)]
      have ht_cast : (t : ℝ) ≤ (N + 2 : ℝ) := by exact_mod_cast (by omega : t ≤ N + 2)
      exact (mul_le_mul_of_nonneg_right ht_cast (norm_nonneg v)).trans_lt
        ((mul_lt_mul_of_pos_left hv_lt (by positivity)).trans hN_mul_lt)
    intro j
    rw [huR, map_add, map_smul, smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (t * q)) (hw_nonpos j),
      hε ((t : ℝ) • v) htv_lt j]
  have hinj_smul : Function.Injective (fun t : ℕ ↦ ((t : ℤ) • zApprox : Fin k → ℤ)) := by
    have ⟨s, hs_ne⟩ : ∃ s : Fin k, zApprox s ≠ 0 := by
      by_contra hall; push Not at hall; exact hzApprox_ne (funext hall)
    exact fun t₁ t₂ ht ↦ Int.ofNat.inj (mul_right_cancel₀ hs_ne (by simpa using congrFun ht s))
  have himg_sub : (fun t : ℕ ↦ ((t : ℤ) • zApprox : Fin k → ℤ)) ''
      (Finset.Icc 1 (N + 1) : Set ℕ) ⊆ SZ := by
    rintro _ ⟨t, ht, rfl⟩; exact hmem_SZ t (Finset.mem_coe.mp ht)
  have hcard_le := ncard_le_ncard himg_sub hSZ_fin
  rw [Set.ncard_image_of_injective _ hinj_smul, Set.ncard_coe_finset, Nat.card_Icc] at hcard_le
  omega

end Preliminaries

/-! ### 2. Averkov–Schymura facet-fiber bound and exponential lower bound -/

section MainLowerBound

private lemma affineDim_fiber_add_one_le {ι : Type*} [Finite ι]
    {X : Set (ι → ℤ)} {P : Set (ι → ℝ)} (hX : X.Finite) (hrel : IsPolyhedralRelaxation X P)
    {m : ℕ} (g : Fin m → ((ι → ℝ) →ᴬ[ℝ] ℝ))
    (hP : P = {x ∈ (affineSpan ℝ P : Set (ι → ℝ)) | ∀ j, g j x ≤ 0})
    (I : Finset (Fin m))
    (hk : 1 ≤ Convex.affineDim (Pi.intCastAddMonoidHom ι ''
      {z ∈ X | (Finset.univ.filter fun j ↦ g j (Pi.intCastAddMonoidHom ι z) = 0) = I})) :
    Convex.affineDim (Pi.intCastAddMonoidHom ι ''
      {z ∈ X | (Finset.univ.filter fun j ↦ g j (Pi.intCastAddMonoidHom ι z) = 0) = I}) + 1 ≤
      m - I.card := by
  classical
  let _ := Fintype.ofFinite ι
  set XI : Set (ι → ℤ) :=
    {z ∈ X | (Finset.univ.filter fun j ↦ g j (Pi.intCastAddMonoidHom ι z) = 0) = I}
  set k : ℕ := Convex.affineDim (Pi.intCastAddMonoidHom ι '' XI)
  have hXI_ne : XI.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hk0 : k = 0 := by simp [k, hemp]
    omega
  obtain ⟨z₀, hz₀⟩ := hXI_ne
  obtain ⟨z, hzXI, hli⟩ := exists_linearIndependent_sub_of_mem hz₀
  let x₀ : ι → ℝ := Pi.intCastAddMonoidHom ι z₀
  let x : Fin k → (ι → ℝ) := fun s ↦ Pi.intCastAddMonoidHom ι (z s)
  have hPint := (isPolyhedralRelaxation_iff.mp hrel).2
  have hx₀P : x₀ ∈ P := by have h := hz₀.1; rwa [← hPint] at h
  have hxP (s : Fin k) : x s ∈ P := by have h := (hzXI s).1; rwa [← hPint] at h
  let ψZ : (Fin k → ℤ) → (ι → ℤ) := fun u ↦ z₀ + ∑ s : Fin k, u s • (z s - z₀)
  let Ψ : (Fin k → ℝ) → (ι → ℝ) := fun u ↦ x₀ + ∑ s : Fin k, u s • (x s - x₀)
  have hcomm (u : Fin k → ℤ) :
      Ψ (Pi.intCastAddMonoidHom (Fin k) u) = Pi.intCastAddMonoidHom ι (ψZ u) := by
    ext i; simp [Ψ, ψZ, x₀, x]
  have hψZ_inj : Function.Injective ψZ := fun u₁ u₂ hu ↦ by
    have hΨeq : Ψ (Pi.intCastAddMonoidHom (Fin k) u₁) = Ψ (Pi.intCastAddMonoidHom (Fin k) u₂) := by
      rw [hcomm u₁, hcomm u₂, hu]
    have hzero : ∑ s : Fin k, ((u₁ s : ℝ) - (u₂ s : ℝ)) •
        (Pi.intCastAddMonoidHom ι (z s) - Pi.intCastAddMonoidHom ι z₀) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (add_left_cancel hΨeq)
    have hcoef := Fintype.linearIndependent_iff.mp hli (fun s ↦ (u₁ s : ℝ) - (u₂ s : ℝ)) hzero
    ext s; exact Int.cast_injective (sub_eq_zero.mp (hcoef s))
  have hΨ_aff (u : Fin k → ℝ) : Ψ u ∈ (affineSpan ℝ P : Set (ι → ℝ)) := by
    have hdir : ∑ s : Fin k, u s • (x s - x₀) ∈ (affineSpan ℝ P).direction :=
      Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ (u s)
        (AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ P (hxP s)) (subset_affineSpan ℝ P hx₀P))
    simpa [Ψ, vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ P hx₀P)
  have hgΨ (j : Fin m) (u : Fin k → ℝ) :
      g j (Ψ u) = g j x₀ + ∑ s : Fin k, u s * (g j (x s) - g j x₀) := by
    have h1 := (g j).contLinear_apply_vsub (Ψ u) x₀
    simp only [Ψ, vsub_eq_sub, add_sub_cancel_left, map_sum, map_smul, smul_eq_mul] at h1
    have h2 (s : Fin k) : (g j).contLinear (x s - x₀) = g j (x s) - g j x₀ := by
      simpa [vsub_eq_sub] using (g j).contLinear_apply_vsub (x s) x₀
    simp_rw [h2] at h1; linarith
  have hg_mem_I {j : Fin m} (hj : j ∈ I) (u : Fin k → ℝ) : g j (Ψ u) = 0 := by
    have h0 : g j x₀ = 0 := (Finset.mem_filter.mp
      (show j ∈ Finset.univ.filter (fun i ↦ g i x₀ = 0) from hz₀.2 ▸ hj)).2
    have hs (s : Fin k) : g j (x s) = 0 := (Finset.mem_filter.mp
      (show j ∈ Finset.univ.filter (fun i ↦ g i (x s) = 0) from (hzXI s).2 ▸ hj)).2
    rw [hgΨ j u, h0]; simp [hs]
  let J : Finset (Fin m) := Iᶜ
  have hJ_card : J.card = m - I.card := by simpa [J] using Finset.card_compl I
  by_contra hcontra
  have hJ_le : Fintype.card J ≤ k := by rw [Fintype.card_coe, hJ_card]; omega
  let ℓ : J → ((Fin k → ℝ) →ₗ[ℝ] ℝ) := fun j ↦
    ∑ s : Fin k, (g j.1 (x s) - g j.1 x₀) • LinearMap.proj s
  have hℓ_apply (j : J) (u : Fin k → ℝ) :
      ℓ j u = ∑ s : Fin k, u s * (g j.1 (x s) - g j.1 x₀) := by simp [ℓ, mul_comm]
  let b : J → ℝ := fun j ↦ -g j.1 x₀
  have hb_pos (j : J) : 0 < b j := neg_pos.mpr (lt_of_le_of_ne ((hP ▸ hx₀P).2 j.1) fun heq ↦
    Finset.mem_compl.mp j.2 (hz₀.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, heq⟩))
  obtain ⟨w, hw_ne, hw_nonpos⟩ := exists_nonpos_direction_of_card_le hk hJ_le ℓ
  obtain ⟨ε, hε_pos, hε⟩ : ∃ ε > 0, ∀ v : Fin k → ℝ, ‖v‖ < ε → ∀ j : J, ℓ j v ≤ b j := by
    rcases isEmpty_or_nonempty J with _ | _
    · exact ⟨1, zero_lt_one, fun _ _ j ↦ False.elim (IsEmpty.false j)⟩
    · let rowNorm : J → ℝ := fun i ↦ ∑ s : Fin k, |g i.1 (x s) - g i.1 x₀|
      let C : ℝ := 1 + ∑ i : J, rowNorm i
      have hC_pos : 0 < C := by
        have hnn : 0 ≤ ∑ i : J, rowNorm i :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp only [C]; linarith
      let bmin : ℝ := Finset.univ.inf' Finset.univ_nonempty b
      have hbmin_pos : 0 < bmin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hb_pos j
      refine ⟨bmin / C, div_pos hbmin_pos hC_pos, fun v hv j ↦ ?_⟩
      have hvs (s : Fin k) : |v s| ≤ bmin / C :=
        (Real.norm_eq_abs (v s) ▸ norm_le_pi_norm v s).trans hv.le
      have hrow_le : rowNorm j ≤ C := by
        have hsub := Finset.single_le_sum (f := rowNorm)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        dsimp only [C]; linarith
      calc ℓ j v
          = ∑ s : Fin k, v s * (g j.1 (x s) - g j.1 x₀) := hℓ_apply j v
        _ ≤ ∑ s : Fin k, (bmin / C) * |g j.1 (x s) - g j.1 x₀| :=
            Finset.sum_le_sum fun s _ ↦ (le_abs_self _).trans
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hvs s) (abs_nonneg _))
        _ = (bmin / C) * rowNorm j := (Finset.mul_sum _ _ _).symm
        _ ≤ (bmin / C) * C :=
            mul_le_mul_of_nonneg_left hrow_le (div_nonneg hbmin_pos.le hC_pos.le)
        _ = bmin := div_mul_cancel₀ bmin hC_pos.ne'
        _ ≤ b j := Finset.inf'_le b (Finset.mem_univ j)
  refine infinite_intPoints_of_nonpos_direction hw_ne hw_nonpos hε_pos hε
    ((hX.preimage hψZ_inj.injOn).subset fun u hu ↦ ?_)
  have hΨP : Ψ (Pi.intCastAddMonoidHom (Fin k) u) ∈ P := by
    rw [hP]; refine ⟨hΨ_aff _, fun j ↦ ?_⟩
    by_cases hjI : j ∈ I
    · exact (hg_mem_I hjI _).le
    · let jJ : J := ⟨j, Finset.mem_compl.mpr hjI⟩
      have hle := hu jJ
      rw [hgΨ j _, ← hℓ_apply jJ]
      dsimp only [b, jJ] at hle; linarith
  rw [hcomm u] at hΨP
  exact hPint ▸ hΨP

/-- **Averkov–Schymura facet-count lower bound** (Averkov and Schymura, 2022): for every finite
subset `X ⊆ (ι → ℤ)` (`[Finite ι]`) and every polyhedral relaxation `P ⊆ (ι → ℝ)` of `X`, twice
the affine dimension of `X` in `ι → ℝ` is at most `m * 2 ^ m`, where
`m = polyhedronFacetCount P`. -/
theorem averkov_schymura_two_mul_affineDim_le {ι : Type*} [Finite ι]
    {X : Set (ι → ℤ)} {P : Set (ι → ℝ)} (hX : X.Finite)
    (hrel : IsPolyhedralRelaxation X P) :
    2 * Convex.affineDim (Pi.intCastAddMonoidHom ι '' X) ≤
      polyhedronFacetCount P * 2 ^ polyhedronFacetCount P := by
  classical
  let _ := Fintype.ofFinite ι
  rcases X.eq_empty_or_nonempty with rfl | ⟨z_init, hz_init⟩
  · simp
  · obtain ⟨hPpoly, hPint⟩ := isPolyhedralRelaxation_iff.mp hrel
    have hz_init_P : Pi.intCastAddMonoidHom ι z_init ∈ P := by rwa [← hPint] at hz_init
    let m : ℕ := polyhedronFacetCount P
    obtain ⟨g, hPeq, -, -, -⟩ :=
      exists_intrinsic_irredundant_of_isConvexPolyhedron hPpoly ⟨_, hz_init_P⟩
    let fiber : Finset (Fin m) → Set (ι → ℤ) := fun I ↦
      {z ∈ X | (Finset.univ.filter fun j ↦ g j (Pi.intCastAddMonoidHom ι z) = 0) = I}
    let fiberR : Finset (Fin m) → Set (ι → ℝ) := fun I ↦ Pi.intCastAddMonoidHom ι '' fiber I
    let k : Finset (Fin m) → ℕ := fun I ↦ Convex.affineDim (fiberR I)
    let A : Finset (Finset (Fin m)) := Finset.univ.filter fun I ↦ (fiber I).Nonempty
    have hA_ne : A.Nonempty := ⟨Finset.univ.filter fun j ↦
      g j (Pi.intCastAddMonoidHom ι z_init) = 0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z_init, hz_init, rfl⟩⟩⟩
    let I₀ : Finset (Fin m) := if Finset.univ ∈ A then Finset.univ else hA_ne.choose
    have hI₀_mem : I₀ ∈ A := by dsimp only [I₀]; split_ifs with h; exacts [h, hA_ne.choose_spec]
    have hI₀_ne : (fiberR I₀).Nonempty :=
      ((Finset.mem_filter.mp hI₀_mem).2).image (Pi.intCastAddMonoidHom ι)
    let xStar : ι → ℝ := hI₀_ne.some
    let rep : Finset (Fin m) → (ι → ℝ) := fun I ↦
      if I = I₀ then xStar
      else if hI : I ∈ A then
        (((Finset.mem_filter.mp hI).2).image (Pi.intCastAddMonoidHom ι)).some
      else 0
    have hrep_mem {I : Finset (Fin m)} (hI : I ∈ A) : rep I ∈ fiberR I := by
      dsimp only [rep]; split_ifs with heq
      · exact heq ▸ hI₀_ne.some_mem
      · exact (((Finset.mem_filter.mp hI).2).image (Pi.intCastAddMonoidHom ι)).some_mem
    let S_conn : Finset (ι → ℝ) := (A.erase I₀).image (fun I ↦ rep I - xStar)
    let W : Submodule ℝ (ι → ℝ) :=
      A.sup (fun I ↦ vectorSpan ℝ (fiberR I)) ⊔ Submodule.span ℝ (S_conn : Set (ι → ℝ))
    have hvspan_le : vectorSpan ℝ (Pi.intCastAddMonoidHom ι '' X) ≤ W := by
      have hsub_xStar {y : ι → ℝ} (hy : y ∈ Pi.intCastAddMonoidHom ι '' X) : y - xStar ∈ W := by
        obtain ⟨z, hzX, rfl⟩ := hy
        let Iz : Finset (Fin m) :=
          Finset.univ.filter fun j ↦ g j (Pi.intCastAddMonoidHom ι z) = 0
        have hz_fib : z ∈ fiber Iz := ⟨hzX, rfl⟩
        have hIz_A : Iz ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz_fib⟩⟩
        have h1 : Pi.intCastAddMonoidHom ι z - rep Iz ∈ W :=
          Submodule.mem_sup_left (Finset.le_sup (f := fun I ↦ vectorSpan ℝ (fiberR I)) hIz_A
            (vsub_mem_vectorSpan ℝ ⟨z, hz_fib, rfl⟩ (hrep_mem hIz_A)))
        have h2 : rep Iz - xStar ∈ W := by
          by_cases heq : Iz = I₀
          · rw [heq]; simp [rep]
          · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨heq, hIz_A⟩))))
        simpa using Submodule.add_mem W h1 h2
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩; dsimp only
      rw [show y₁ -ᵥ y₂ = (y₁ - xStar) - (y₂ - xStar) by simp [vsub_eq_sub]]
      exact Submodule.sub_mem W (hsub_xStar hy₁) (hsub_xStar hy₂)
    have hdim_le : Convex.affineDim (Pi.intCastAddMonoidHom ι '' X) ≤
        k I₀ + ∑ I ∈ A.erase I₀, (k I + 1) := by
      calc Convex.affineDim (Pi.intCastAddMonoidHom ι '' X)
          ≤ Module.finrank ℝ W := Submodule.finrank_mono hvspan_le
        _ ≤ Module.finrank ℝ (A.sup (fun I ↦ vectorSpan ℝ (fiberR I)) : Submodule ℝ (ι → ℝ)) +
            Module.finrank ℝ (Submodule.span ℝ (S_conn : Set (ι → ℝ))) :=
            Submodule.finrank_add_le_finrank_add_finrank _ _
        _ ≤ (∑ I ∈ A, k I) + S_conn.card :=
            Nat.add_le_add (finrank_finsetSup_le_sum A _) (finrank_span_finset_le_card S_conn)
        _ ≤ (∑ I ∈ A, k I) + (A.erase I₀).card := Nat.add_le_add_left Finset.card_image_le _
        _ = (k I₀ + ∑ I ∈ A.erase I₀, k I) + ∑ _I ∈ A.erase I₀, 1 := by
            rw [← Finset.add_sum_erase A k hI₀_mem, Finset.card_eq_sum_ones]
        _ = k I₀ + ∑ I ∈ A.erase I₀, (k I + 1) := by rw [add_assoc, Finset.sum_add_distrib]
    have hkI₀_le : k I₀ ≤ m - I₀.card := by
      rcases Nat.eq_zero_or_pos (k I₀) with hk0 | hkpos
      · omega
      · have hbd := affineDim_fiber_add_one_le hX hrel g hPeq I₀ hkpos
        change k I₀ + 1 ≤ m - I₀.card at hbd; omega
    have hk_erase_le {I : Finset (Fin m)} (hI : I ∈ A.erase I₀) : k I + 1 ≤ m - I.card := by
      rcases Nat.eq_zero_or_pos (k I) with hk0 | hkpos
      · have hne_I₀ : I ≠ I₀ := (Finset.mem_erase.mp hI).1
        have hI_A : I ∈ A := (Finset.mem_erase.mp hI).2
        have hne_univ : I ≠ Finset.univ := fun huniv ↦ by
          rw [huniv] at hI_A hne_I₀; dsimp only [I₀] at hne_I₀; simp [hI_A] at hne_I₀
        have hlt_card : I.card < m := by
          simpa [m] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ)
        omega
      · exact affineDim_fiber_add_one_le hX hrel g hPeq I hkpos
    have hsum_le : k I₀ + ∑ I ∈ A.erase I₀, (k I + 1) ≤ ∑ I : Finset (Fin m), (m - I.card) := by
      calc k I₀ + ∑ I ∈ A.erase I₀, (k I + 1)
          ≤ (m - I₀.card) + ∑ I ∈ A.erase I₀, (m - I.card) :=
            Nat.add_le_add hkI₀_le (Finset.sum_le_sum fun I hI ↦ hk_erase_le hI)
        _ = ∑ I ∈ A, (m - I.card) := Finset.add_sum_erase A (fun I ↦ m - I.card) hI₀_mem
        _ ≤ ∑ I : Finset (Fin m), (m - I.card) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    calc 2 * Convex.affineDim (Pi.intCastAddMonoidHom ι '' X)
        ≤ 2 * ∑ I : Finset (Fin m), (m - I.card) :=
          Nat.mul_le_mul_left 2 (hdim_le.trans hsum_le)
      _ = m * 2 ^ m := two_mul_sum_sub_card m

/-- Upper-bound form of the Averkov–Schymura inequality: if `X ⊆ (ι → ℤ)` is finite and
`relaxationComplexity X ≤ m`, then
`2 * Convex.affineDim (Pi.intCastAddMonoidHom ι '' X) ≤ m * 2 ^ m` (Averkov and Schymura, 2022). -/
theorem averkov_schymura_two_mul_affineDim_le_of_le_natCast {ι : Type*} [Finite ι]
    {X : Set (ι → ℤ)} {m : ℕ} (hX : X.Finite) (hm : relaxationComplexity X ≤ (m : ℕ∞)) :
    2 * Convex.affineDim (Pi.intCastAddMonoidHom ι '' X) ≤ m * 2 ^ m := by
  obtain ⟨P, hrel, hPm⟩ := relaxationComplexity_le_natCast_iff.mp hm
  exact (averkov_schymura_two_mul_affineDim_le hX hrel).trans
    (Nat.mul_le_mul hPm (Nat.pow_le_pow_right (by omega) hPm))

/-- Logarithmic form of the Averkov–Schymura lower bound (Averkov and Schymura, 2022): for any
finite subset `X ⊆ (ι → ℤ)` of positive affine dimension `d ≥ 1` satisfying
`relaxationComplexity X ≤ m`, one has `Real.log d / (2 * Real.log 2) ≤ m`. -/
theorem averkov_schymura_log_le {ι : Type*} [Finite ι] {X : Set (ι → ℤ)} {m : ℕ}
    (hX : X.Finite) (hd : 1 ≤ Convex.affineDim (Pi.intCastAddMonoidHom ι '' X))
    (hm : relaxationComplexity X ≤ (m : ℕ∞)) :
    Real.log (Convex.affineDim (Pi.intCastAddMonoidHom ι '' X) : ℝ) / (2 * Real.log 2) ≤ m := by
  set d : ℕ := Convex.affineDim (Pi.intCastAddMonoidHom ι '' X)
  have h2d : 2 * d ≤ m * 2 ^ m := averkov_schymura_two_mul_affineDim_le_of_le_natCast hX hm
  have hd_pow : d ≤ 2 ^ (2 * m) := by
    calc d ≤ 2 * d := by omega
      _ ≤ m * 2 ^ m := h2d
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) m.lt_two_pow_self.le
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_cast : (d : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hd_pow
  have hlog : Real.log (d : ℝ) ≤ (m : ℝ) * (2 * Real.log 2) := by
    calc Real.log (d : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (2 * m)) := Real.log_le_log hd_pos hd_cast
      _ = ((2 * m : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * m)
      _ = (m : ℝ) * (2 * Real.log 2) := by push_cast; ring
  exact (div_le_iff₀ (mul_pos zero_lt_two (Real.log_pos one_lt_two))).mpr hlog

end MainLowerBound

/-! ### 3. Discrete standard simplex bounds, base cases, and sharpness witnesses -/

section SimplexAndSharpness

/-- Specialization of the Averkov–Schymura bound to the discrete standard simplex
`stdDiscreteSimplex ι`: `relaxationComplexity (stdDiscreteSimplex ι) ≤ m` implies
`2 * Fintype.card ι ≤ m * 2 ^ m` (Averkov and Schymura, 2022). -/
theorem averkov_schymura_two_mul_card_le_of_stdDiscreteSimplex {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : relaxationComplexity (stdDiscreteSimplex ι) ≤ (m : ℕ∞)) :
    2 * Fintype.card ι ≤ m * 2 ^ m := by
  rw [← affineDim_stdDiscreteSimplex ι]
  exact averkov_schymura_two_mul_affineDim_le_of_le_natCast (finite_stdDiscreteSimplex ι) hm

/-- Logarithmic relaxation-complexity lower bound for the discrete standard simplex on a nonempty
finite index type `ι` (Averkov and Schymura, 2022):
`Real.log (Fintype.card ι) / (2 * Real.log 2) ≤ m` whenever
`relaxationComplexity (stdDiscreteSimplex ι) ≤ m`. -/
theorem averkov_schymura_log_card_le_of_stdDiscreteSimplex {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : relaxationComplexity (stdDiscreteSimplex ι) ≤ (m : ℕ∞)) :
    Real.log (Fintype.card ι : ℝ) / (2 * Real.log 2) ≤ m := by
  have hd : 1 ≤ Convex.affineDim (Pi.intCastAddMonoidHom ι '' stdDiscreteSimplex ι) := by
    rw [affineDim_stdDiscreteSimplex ι]; exact Fintype.card_pos
  simpa [affineDim_stdDiscreteSimplex ι] using
    averkov_schymura_log_le (finite_stdDiscreteSimplex ι) hd hm

/-- In dimension `0`, `stdDiscreteSimplex (Fin 0)` equals `Set.univ` and has relaxation complexity
`0`. -/
@[simp]
theorem relaxationComplexity_stdDiscreteSimplex_fin_zero :
    relaxationComplexity (stdDiscreteSimplex (Fin 0)) = 0 := by
  have huniv : stdDiscreteSimplex (Fin 0) = Set.univ := by
    ext z; rw [mem_stdDiscreteSimplex_iff_nonneg_sum_le_one]; simp
  rw [huniv, relaxationComplexity_univ]

/-- Exact relaxation complexity in dimension `1`:
`relaxationComplexity (stdDiscreteSimplex (Fin 1)) = 2`, matching `d + 1` for `{0, 1} ⊆ ℤ¹`. -/
@[simp]
theorem relaxationComplexity_stdDiscreteSimplex_fin_one :
    relaxationComplexity (stdDiscreteSimplex (Fin 1)) = 2 := by
  refine le_antisymm (by simpa using relaxationComplexity_stdDiscreteSimplex_le (Fin 1)) ?_
  by_contra hlt
  have hle1 : relaxationComplexity (stdDiscreteSimplex (Fin 1)) ≤ ((1 : ℕ) : ℕ∞) := by
    have hlt2 : relaxationComplexity (stdDiscreteSimplex (Fin 1)) < ((2 : ℕ) : ℕ∞) := not_le.mp hlt
    obtain ⟨m, -, -, -, hm⟩ := exists_isPolyhedralRelaxation_eq_of_ne_top
      (relaxationComplexity_stdDiscreteSimplex_ne_top (Fin 1))
    rw [hm] at hlt2 ⊢
    exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_lt_coe.mp hlt2; omega)
  obtain ⟨P, hrel, hPm⟩ := relaxationComplexity_le_natCast_iff.mp hle1
  obtain ⟨hPpoly, hPint⟩ := isPolyhedralRelaxation_iff.mp hrel
  have h0_mem : (0 : Fin 1 → ℤ) ∈ stdDiscreteSimplex (Fin 1) := zero_mem_stdDiscreteSimplex _
  have h1_mem : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ stdDiscreteSimplex (Fin 1) := by
    rw [mem_stdDiscreteSimplex_iff_nonneg_sum_le_one]; simp
  have h0P : (0 : Fin 1 → ℝ) ∈ P := by
    have hm : (0 : Fin 1 → ℤ) ∈ {z | Pi.intCastAddMonoidHom (Fin 1) z ∈ P} := hPint.symm ▸ h0_mem
    simpa using hm
  have h1P : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ P := by
    have hm : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ {z | Pi.intCastAddMonoidHom (Fin 1) z ∈ P} := by
      rwa [hPint]
    have heq : Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ (1 : ℤ)) = fun _ ↦ (1 : ℝ) := by ext; simp
    exact heq ▸ hm
  have haff_top : (affineSpan ℝ P : Set (Fin 1 → ℝ)) = Set.univ := by
    ext y; simp only [mem_univ, iff_true]
    have hdir : (fun _ : Fin 1 ↦ (1 : ℝ)) - 0 ∈ (affineSpan ℝ P).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P h1P) (subset_affineSpan ℝ P h0P)
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ (y 0) hdir) (subset_affineSpan ℝ P h0P)
    have hy_eq : y = y 0 • ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) +ᵥ (0 : Fin 1 → ℝ) := by
      ext i; fin_cases i; simp
    rw [hy_eq]; exact hvadd
  obtain ⟨g, hPeq, -, -, -⟩ := exists_intrinsic_irredundant_of_isConvexPolyhedron hPpoly ⟨0, h0P⟩
  have hnot_two : (fun _ : Fin 1 ↦ (2 : ℤ)) ∉ stdDiscreteSimplex (Fin 1) := by
    rw [mem_stdDiscreteSimplex_iff_nonneg_sum_le_one]; simp
  have hnot_neg_one : (fun _ : Fin 1 ↦ (-1 : ℤ)) ∉ stdDiscreteSimplex (Fin 1) := by
    rw [mem_stdDiscreteSimplex_iff_nonneg_sum_le_one]; simp
  have hm_pos : 1 ≤ polyhedronFacetCount P := by
    have hbd := averkov_schymura_two_mul_affineDim_le (finite_stdDiscreteSimplex (Fin 1)) hrel
    rw [affineDim_stdDiscreteSimplex (Fin 1), Fintype.card_fin] at hbd
    by_contra hm0; simp [show polyhedronFacetCount P = 0 by omega] at hbd
  let i₀ : Fin (polyhedronFacetCount P) := ⟨0, hm_pos⟩
  have hmemP (t : ℝ) : (fun _ : Fin 1 ↦ t) ∈ P ↔ g i₀ (fun _ : Fin 1 ↦ t) ≤ 0 := by
    rw [hPeq, haff_top]; simp only [mem_ofPred_eq, mem_univ, true_and]
    exact ⟨fun h ↦ h i₀, fun h i ↦ (Fin.ext (by omega) : i = i₀) ▸ h⟩
  have hg_line (t : ℝ) :
      g i₀ (fun _ : Fin 1 ↦ t) = g i₀ 0 + t * (g i₀ (fun _ : Fin 1 ↦ (1 : ℝ)) - g i₀ 0) := by
    have h1 := (g i₀).contLinear_apply_vsub (fun _ : Fin 1 ↦ t) 0
    have h2 := (g i₀).contLinear_apply_vsub (fun _ : Fin 1 ↦ (1 : ℝ)) 0
    have hsmul : (fun _ : Fin 1 ↦ t) - (0 : Fin 1 → ℝ) = t • ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) := by
      ext; simp
    simp only [vsub_eq_sub] at h1 h2
    rw [hsmul, map_smul, smul_eq_mul, h2] at h1; linarith
  have hg0 : g i₀ 0 ≤ 0 := (hmemP 0).mp h0P
  have hg1 : g i₀ (fun _ : Fin 1 ↦ (1 : ℝ)) ≤ 0 := (hmemP 1).mp h1P
  by_cases hslope : g i₀ (fun _ : Fin 1 ↦ (1 : ℝ)) - g i₀ 0 ≤ 0
  · have h2P : Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ (2 : ℤ)) ∈ P := by
      have heq : Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ (2 : ℤ)) = fun _ ↦ (2 : ℝ) := by ext; simp
      rw [heq, hmemP 2, hg_line 2]; linarith
    exact hnot_two (hPint ▸ h2P)
  · have hneg1P : Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ (-1 : ℤ)) ∈ P := by
      have heq : Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ (-1 : ℤ)) = fun _ ↦ (-1 : ℝ) := by
        ext; simp
      rw [heq, hmemP (-1), hg_line (-1)]; linarith
    exact hnot_neg_one (hPint ▸ hneg1P)

/-- Finiteness sharpness witness: in every dimension `d`, the infinite full lattice
`Set.univ : Set (Fin d → ℤ)` has affine dimension `d` in `Fin d → ℝ` yet relaxation complexity `0`,
showing that the finiteness hypothesis `hX : X.Finite` in `averkov_schymura_two_mul_affineDim_le`
cannot be dropped. -/
theorem exists_infinite_affineDim_eq_relaxationComplexity_zero (d : ℕ) :
    Convex.affineDim (Pi.intCastAddMonoidHom (Fin d) '' (Set.univ : Set (Fin d → ℤ))) = d ∧
      relaxationComplexity (Set.univ : Set (Fin d → ℤ)) = 0 := by
  refine ⟨le_antisymm ?_ ?_, relaxationComplexity_univ⟩
  · calc Convex.affineDim (Pi.intCastAddMonoidHom (Fin d) '' (Set.univ : Set (Fin d → ℤ)))
        ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
      _ = d := Module.finrank_fin_fun ℝ
  · have hmono : Convex.affineDim (Pi.intCastAddMonoidHom (Fin d) '' stdDiscreteSimplex (Fin d)) ≤
        Convex.affineDim (Pi.intCastAddMonoidHom (Fin d) '' (Set.univ : Set (Fin d → ℤ))) :=
      Convex.affineDim_mono (Set.image_mono (Set.subset_univ _))
    simpa [affineDim_stdDiscreteSimplex (Fin d)] using hmono

end SimplexAndSharpness

end Optimization.IntegerProgramming
