module

public import PaperLib.Analysis.Matrix.FermionicFock
public import PaperLib.Analysis.Spectral.MatrixSpectralGap

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Occupation-Basis Trotter Polydisc Lee–Yang Property and Particle-Number Spectral Gap

For finite occupation-subset Fock spaces `Finset ι`, this module defines the occupation-basis
Trotter polydisc Lee–Yang zero-freeness property `PaperLib.Spectral.HasTrotterPolydiscLeeYang`
and proves base-case spectral-gap identities for particle-number operators `totalNumberOp ι`
under `PaperLib.Spectral`.

## Main definitions

- `PaperLib.Spectral.HasTrotterPolydiscLeeYang`: existence of slice transfer matrices `K β M` on
  `Finset ι` converging in the Trotter limit to `exp(-β H)` whose field-weighted partition function
  is nonvanishing on the open unit polydisc for sufficiently small step sizes.

## Main results

- `PaperLib.Spectral.hasTrotterPolydiscLeeYang_iff`: unfolding characterization of
  `HasTrotterPolydiscLeeYang`.
- `PaperLib.Spectral.hasTrotterPolydiscLeeYang_zero`: `0` satisfies `HasTrotterPolydiscLeeYang`.
- `PaperLib.Spectral.isHermitian_add_real_totalNumberOp`: `H + (h : ℂ) • totalNumberOp ι` is
  Hermitian whenever `H` is Hermitian and `h : ℝ`.
- `PaperLib.Spectral.spectralGap_totalNumberOp`: on nonempty finite mode types `ι`,
  `totalNumberOp ι` has fundamental spectral gap `1`.
- `PaperLib.Spectral.spectralGap_smul_totalNumberOp`: for `0 ≤ h` on nonempty finite mode types
  `ι`, `(h : ℂ) • totalNumberOp ι` has fundamental spectral gap `h`.
-/

public section
noncomputable section

namespace PaperLib.Spectral

open PaperLib.FermionicFock Matrix
open scoped ComplexOrder Matrix

/-! ### 1. Occupation-Basis Trotter Polydisc Lee–Yang Property -/

/-- Occupation-basis Trotter polydisc Lee–Yang property: a matrix `H` on
`Finset ι` admits slice transfer matrices `K β M` whose `M`-th powers converge to `exp(-β H)` as
`M → ∞` for every `β ≥ 0` and whose field-weighted Trotterized partition function
`Tr[∏_{m < M} (K β M * fieldLayer (u_{·,m}))]` is nonvanishing throughout the open unit polydisc
`∀ i m, ‖u i m‖ < 1` for all sufficiently small step sizes `β / M < ε₀`. -/
def HasTrotterPolydiscLeeYang {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (Finset ι) (Finset ι) ℂ) : Prop :=
  ∃ K : ℝ → ℕ → Matrix (Finset ι) (Finset ι) ℂ,
    (∀ ⦃β : ℝ⦄, 0 ≤ β →
      Filter.Tendsto (fun M : ℕ ↦ (K β M) ^ M) Filter.atTop
        (nhds (NormedSpace.exp (-(β : ℂ) • H)))) ∧
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ⦃M : ℕ⦄, 0 < M → ∀ ⦃β : ℝ⦄, 0 ≤ β → β / (M : ℝ) < ε₀ →
      ∀ ⦃u : ι → Fin M → ℂ⦄, (∀ i m, ‖u i m‖ < 1) →
        Matrix.trace ((List.ofFn fun m : Fin M ↦ K β M * fieldLayer (fun i ↦ u i m)).prod) ≠ 0)

/-- Characterization of `PaperLib.Spectral.HasTrotterPolydiscLeeYang`. -/
theorem hasTrotterPolydiscLeeYang_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix (Finset ι) (Finset ι) ℂ} :
    HasTrotterPolydiscLeeYang H ↔
      ∃ K : ℝ → ℕ → Matrix (Finset ι) (Finset ι) ℂ,
        (∀ ⦃β : ℝ⦄, 0 ≤ β →
          Filter.Tendsto (fun M : ℕ ↦ (K β M) ^ M) Filter.atTop
            (nhds (NormedSpace.exp (-(β : ℂ) • H)))) ∧
        (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ⦃M : ℕ⦄, 0 < M → ∀ ⦃β : ℝ⦄, 0 ≤ β → β / (M : ℝ) < ε₀ →
          ∀ ⦃u : ι → Fin M → ℂ⦄, (∀ i m, ‖u i m‖ < 1) →
            Matrix.trace
              ((List.ofFn fun m : Fin M ↦ K β M * fieldLayer (fun i ↦ u i m)).prod) ≠ 0) :=
  Iff.rfl

private lemma trace_prod_fieldLayer_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (u : ι → Fin M → ℂ) :
    Matrix.trace ((List.ofFn fun m : Fin M ↦ fieldLayer (fun i ↦ u i m)).prod) =
      ∏ i : ι, (1 + ∏ m : Fin M, u i m) := by
  have hprod (L : List (Fin M)) :
      (L.map fun m ↦ fieldLayer (fun i ↦ u i m)).prod =
        fieldLayer (fun i ↦ (L.map (u i)).prod) := by
    induction L with
    | nil =>
      ext S T
      simp [fieldLayer_eq_diagonal, Matrix.one_apply]
    | cons m L ih =>
      rw [List.map_cons, List.prod_cons, ih, fieldLayer_eq_diagonal, fieldLayer_eq_diagonal,
        fieldLayer_eq_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext S; simp [Finset.prod_mul_distrib]
  have hlist :
      (List.ofFn fun m : Fin M ↦ fieldLayer (fun i ↦ u i m)).prod =
        fieldLayer (fun i ↦ ∏ m : Fin M, u i m) := by
    rw [List.ofFn_eq_map]; exact hprod (List.finRange M)
  rw [hlist, fieldLayer_eq_diagonal, Matrix.trace_diagonal, ← Finset.powerset_univ,
    Finset.prod_one_add]

/-- The zero Hamiltonian `0` on `Finset ι` satisfies `HasTrotterPolydiscLeeYang`. -/
@[simp] theorem hasTrotterPolydiscLeeYang_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    HasTrotterPolydiscLeeYang (0 : Matrix (Finset ι) (Finset ι) ℂ) := by
  refine ⟨fun _ _ ↦ 1, fun β _ ↦ ?_, ⟨1, zero_lt_one, fun M hM _ _ _ u hu ↦ ?_⟩⟩
  · simp
  · simp only [one_mul]
    rw [trace_prod_fieldLayer_eq_prod, Finset.prod_ne_zero_iff]
    intro i _
    have hprod_le (s : Finset (Fin M)) : ∏ m ∈ s, ‖u i m‖ ≤ 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (mul_le_mul (hu i a).le ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
    have hnorm : ‖∏ m : Fin M, u i m‖ < 1 := by
      rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hM⟩ : Fin M))]
      exact (mul_le_mul_of_nonneg_left (hprod_le _)
        (norm_nonneg _)).trans_lt (by simpa using hu i _)
    intro h0
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hnorm
    linarith

/-- Adding a real multiple `(h : ℂ) • totalNumberOp ι` to a Hermitian matrix `H` preserves
Hermiticity. -/
theorem isHermitian_add_real_totalNumberOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix (Finset ι) (Finset ι) ℂ} (hH : H.IsHermitian) (h : ℝ) :
    (H + (h : ℂ) • totalNumberOp ι).IsHermitian :=
  hH.add ((totalNumberOp_isHermitian ι).smul (isSelfAdjoint_iff.mpr (by simp)))

/-! ### 2. Base-Case Spectral Gap of `totalNumberOp` and Private Sharpness Witnesses -/

private lemma one_lt_card_finset (ι : Type*) [Fintype ι] [Nonempty ι] :
    1 < Fintype.card (Finset ι) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact Fintype.one_lt_card_iff.mpr ⟨∅, {a}, (Finset.singleton_ne_empty a).symm⟩

/-- On any nonempty finite mode type `ι`, `totalNumberOp ι` has fundamental spectral gap `1`. -/
@[simp] theorem spectralGap_totalNumberOp (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    spectralGap (totalNumberOp_isHermitian ι) = 1 := by
  let k := Fintype.card (Finset ι)
  have hk : 1 < k := one_lt_card_finset ι
  let e₀ : Finset ι ≃ Fin k := Fintype.equivFin (Finset ι)
  let f : Fin k → ℕ := fun i ↦ (e₀.symm i).card
  let σ : Equiv.Perm (Fin k) := Tuple.sort f
  let e : Finset ι ≃ Fin k := e₀.trans σ.symm
  let d : Fin k → ℝ := fun i ↦ ((e.symm i).card : ℝ)
  have hd : Monotone d := fun i j hij ↦ by
    have heq : ∀ r, d r = ((f (σ r) : ℕ) : ℝ) := fun r ↦ by simp [d, f, e, Equiv.symm_trans]
    rw [heq, heq]
    exact Nat.cast_le.mpr (Tuple.monotone_sort f hij)
  have hd0 : d ⟨0, Nat.zero_lt_of_lt hk⟩ = 0 :=
    le_antisymm (by simpa [d] using hd (Fin.zero_le (e ∅))) (Nat.cast_nonneg _)
  have he_empty : e.symm ⟨0, Nat.zero_lt_of_lt hk⟩ = ∅ := by
    rw [← Finset.card_eq_zero]; exact_mod_cast (by simpa [d] using hd0)
  have hd1 : d ⟨1, hk⟩ = 1 := by
    obtain ⟨a⟩ := ‹Nonempty ι›
    have hne_a : e {a} ≠ ⟨0, Nat.zero_lt_of_lt hk⟩ := fun heq ↦ by
      have h0 := congrArg e.symm heq
      rw [Equiv.symm_apply_apply, he_empty] at h0
      exact Finset.singleton_ne_empty a h0
    have hle : d ⟨1, hk⟩ ≤ 1 := by
      simpa [d] using hd (show (⟨1, hk⟩ : Fin k) ≤ e {a} from
        Nat.pos_of_ne_zero fun h0 ↦ hne_a (Fin.ext h0))
    have hne10 : e.symm ⟨1, hk⟩ ≠ ∅ := fun heq ↦ by
      have h0 := congrArg Fin.val (e.symm.injective (heq.trans he_empty.symm))
      norm_num at h0
    have hge : 1 ≤ d ⟨1, hk⟩ := by
      simpa [d] using (Nat.cast_le (α := ℝ)).mpr
        (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne10))
    linarith
  let b : OrthonormalBasis (Fin (Fintype.card (Finset ι))) ℂ (EuclideanSpace ℂ (Finset ι)) :=
    (EuclideanSpace.basisFun (Finset ι) ℂ).reindex (e.trans Fin.revPerm)
  let μ : Fin (Fintype.card (Finset ι)) → ℝ := fun r ↦ d r.rev
  have hμ : Antitone μ := fun r₁ r₂ hr ↦ hd (Fin.rev_le_rev.mpr hr)
  have hb : ∀ r, (totalNumberOp ι).toEuclideanLin (b r) = (μ r : ℂ) • b r := fun r ↦ by
    have hbr : b r = EuclideanSpace.single (e.symm r.rev) 1 := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hbr]
    ext S
    by_cases hS : S = e.symm r.rev
    · subst hS
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, totalNumberOp_eq_diagonal, μ, d]
    · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, totalNumberOp_eq_diagonal, hS]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (totalNumberOp_isHermitian ι))
    finrank_euclideanSpace b hμ hb
  rw [spectralGap_eq_sub_of_one_lt_card hk, eigenvaluesInc_eq_eigenvalues₀_rev,
    eigenvaluesInc_eq_eigenvalues₀_rev]
  have h0 : (totalNumberOp_isHermitian ι).eigenvalues₀
      (⟨0, Nat.zero_lt_of_lt hk⟩ : Fin k).rev = 0 := by
    rw [← hd0]
    simpa only [Matrix.IsHermitian.eigenvalues₀, μ, Fin.rev_rev] using
      congrFun heq (⟨0, Nat.zero_lt_of_lt hk⟩ : Fin k).rev
  have h1 : (totalNumberOp_isHermitian ι).eigenvalues₀ (⟨1, hk⟩ : Fin k).rev = 1 := by
    rw [← hd1]
    simpa only [Matrix.IsHermitian.eigenvalues₀, μ, Fin.rev_rev] using
      congrFun heq (⟨1, hk⟩ : Fin k).rev
  rw [h1, h0, sub_zero]

/-- For `h ≥ 0` on a nonempty finite mode type `ι`, `(h : ℂ) • totalNumberOp ι` has spectral gap
`h`. -/
theorem spectralGap_smul_totalNumberOp (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {h : ℝ} (hh : 0 ≤ h) :
    spectralGap ((totalNumberOp_isHermitian ι).smul
      (isSelfAdjoint_iff.mpr (by simp) : IsSelfAdjoint (h : ℂ))) = h := by
  have heq : (h : ℂ) • totalNumberOp ι = h • totalNumberOp ι := by
    ext S T; simp [Complex.real_smul]
  rw [spectralGap_congr heq _ ((totalNumberOp_isHermitian ι).smul (IsSelfAdjoint.all h)),
    spectralGap_smul_of_nonneg (totalNumberOp_isHermitian ι) hh, spectralGap_totalNumberOp, mul_one]

private theorem exists_zero_gap_at_zero_field :
    ∃ (H : Matrix (Finset (Fin 2)) (Finset (Fin 2)) ℂ) (hH : H.IsHermitian),
      HasTrotterPolydiscLeeYang H ∧ spectralGap hH = 0 :=
  ⟨0, Matrix.isHermitian_zero, hasTrotterPolydiscLeeYang_zero (Fin 2), spectralGap_zero⟩

private theorem exists_zero_gap_without_polydisc_lee_yang :
    ∃ (H : Matrix (Finset (Fin 2)) (Finset (Fin 2)) ℂ) (hH : H.IsHermitian) (h : ℝ),
      0 < h ∧ spectralGap (isHermitian_add_real_totalNumberOp hH h) = 0 ∧
        spectralGap (isHermitian_add_real_totalNumberOp hH h) < h / 8 := by
  let H : Matrix (Finset (Fin 2)) (Finset (Fin 2)) ℂ := ((-2 : ℝ) : ℂ) • totalNumberOp (Fin 2)
  have hH : H.IsHermitian :=
    (totalNumberOp_isHermitian (Fin 2)).smul (isSelfAdjoint_iff.mpr (by simp))
  have hsum : H + ((2 : ℝ) : ℂ) • totalNumberOp (Fin 2) = 0 := by
    dsimp only [H]; rw [← add_smul]; norm_num
  have hgap : spectralGap (isHermitian_add_real_totalNumberOp hH 2) = 0 :=
    (spectralGap_congr hsum _ Matrix.isHermitian_zero).trans spectralGap_zero
  exact ⟨H, hH, 2, by norm_num, hgap, by linarith⟩

end PaperLib.Spectral

end
end
