module

public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Representation

/-!
# Strand-Inclusion Stability, Permutation Specialization, and Nontriviality Witnesses

This module establishes strand-inclusion equivariance and principal-submatrix stability of the
Lawrence–Krammer–Bigelow (LKB) representation `TauCeti.BraidGroup.krammerRep` under
`TauCeti.BraidGroup.castSuccHom`, proves that the specialization at `(q, t) = (1, 1)` recovers
the permutation representation on `TauCeti.BraidGroup.StrandPair n`, and records concrete
`[Nontrivial]` separation witnesses over `ℚ`.

## Main declarations

- `BraidGroup.strandPairCastSuccLinearMap`,
  `BraidGroup.strandPairCastSuccLinearMap_injective`:
  injective `R`-linear pushforward along `StrandPair.castSucc`.
- `BraidGroup.krammerModuleRep_castSuccHom_comp`,
  `BraidGroup.submatrix_krammerRep_castSuccHom`:
  strand-inclusion equivariance and principal-submatrix stability under `castSuccHom n`.
- `BraidGroup.krammerRep_one_one_mulVec_single`,
  `BraidGroup.col_krammerRep_one_one`, `BraidGroup.krammerRep_one_one_apply`:
  permutation specialization of `krammerRep n 1 1` via `StrandPair.permAct (permHom n b)`.
- `BraidGroup.krammerRep_three_rat_sigma_zero_ne_one`,
  `BraidGroup.krammerRep_three_rat_sigma_zero_sq_ne_one`:
  concrete `[Nontrivial]` generator and pure-braid separation witnesses over `ℚ`.
-/

public section

open Matrix TauCeti TauCeti.BraidGroup

namespace BraidGroup

/-! ### 4. Strand Inclusion, Permutation Specialization, and Nontriviality Witnesses -/

section StrandInclusionSemiring

variable (R : Type*) [Semiring R]

/-- Pushforward `R`-linear injection `(StrandPair n → R) →ₗ[R] (StrandPair (n + 1) → R)` along
`StrandPair.castSucc`. -/
@[expose] def strandPairCastSuccLinearMap (n : ℕ) :
    (StrandPair n → R) →ₗ[R] (StrandPair (n + 1) → R) where
  toFun v r := ∑ p : StrandPair n, if r = p.castSucc then v p else 0
  map_add' u v := by
    ext r; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  map_smul' c v := by
    ext r; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

variable {R}

/-- Pushforward of a scaled standard basis vector `Pi.single p c` along
`strandPairCastSuccLinearMap R n`. -/
@[simp, grind =]
theorem strandPairCastSuccLinearMap_single (n : ℕ) (p : StrandPair n) (c : R) :
    strandPairCastSuccLinearMap R n (Pi.single p c) = Pi.single p.castSucc c := by
  ext r
  simp only [strandPairCastSuccLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single p]
  · simp [Pi.single_apply]
  · intro p' _ hp'
    split_ifs with h
    · exact Pi.single_eq_of_ne (M := fun _ : StrandPair n ↦ R) hp' c
    · rfl
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Evaluating `strandPairCastSuccLinearMap R n v` at `p.castSucc` recovers `v p`. -/
@[simp, grind =]
theorem strandPairCastSuccLinearMap_apply_castSucc (n : ℕ) (v : StrandPair n → R)
    (p : StrandPair n) :
    strandPairCastSuccLinearMap R n v p.castSucc = v p := by
  simp [strandPairCastSuccLinearMap, StrandPair.castSucc_injective.eq_iff]

/-- `strandPairCastSuccLinearMap R n` is injective. -/
theorem strandPairCastSuccLinearMap_injective (n : ℕ) :
    Function.Injective (strandPairCastSuccLinearMap R n) := fun u v huv ↦ by
  ext p; simpa using congrFun huv p.castSucc

end StrandInclusionSemiring

section InclusionAndPerm

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem krammerVec_castSucc (q t : R) (i : Fin (n - 1)) (p : StrandPair n) :
    krammerVec q t ⟨i.1, by have := i.isLt; omega⟩ p.castSucc =
      strandPairCastSuccLinearMap R n (krammerVec q t i p) := by
  let i' : Fin (n + 1 - 1) := ⟨i.1, by have := i.isLt; omega⟩
  have hst : strand i' = (strand i).castSucc := Fin.ext (by simp [i'])
  have hstS : strandSucc i' = (strandSucc i).castSucc := Fin.ext (by simp [i'])
  have hadj : adjPair i' = (adjPair i).castSucc := StrandPair.ext hst hstS
  rcases p with ⟨⟨j, k⟩, hjk⟩
  rcases strandPair_rel_cases i hjk with ⟨hj, hk | rfl | rfl | hk⟩ | ⟨rfl, rfl | hk⟩ | rfl | hj
  · have hk' : k.castSucc < strand i' := by rw [hst]; exact Fin.castSucc_lt_castSucc_iff.mpr hk
    rw [krammerVec_of_disjoint q t i' (Or.inl hk'), krammerVec_of_disjoint q t i (Or.inl hk),
      strandPairCastSuccLinearMap_single]
  · have hk' : (strand i).castSucc = strand i' := hst.symm
    rw [krammerVec_of_lt_eq_strand q t i' hk', krammerVec_of_lt_eq_strand q t i rfl,
      map_add, map_smul, map_smul, strandPairCastSuccLinearMap_single,
      strandPairCastSuccLinearMap_single]
    congr 3; exact StrandPair.ext rfl hstS
  · have hj' : j.castSucc < strand i' := by rw [hst]; exact Fin.castSucc_lt_castSucc_iff.mpr hj
    have hk' : (strandSucc i).castSucc = strandSucc i' := hstS.symm
    rw [krammerVec_of_lt_eq_strandSucc q t i' hj' hk',
      krammerVec_of_lt_eq_strandSucc q t i hj rfl, map_add, map_smul,
      strandPairCastSuccLinearMap_single, strandPairCastSuccLinearMap_single, hadj]
    congr 2; exact StrandPair.ext rfl hst
  · have hj' : j.castSucc < strand i' := by rw [hst]; exact Fin.castSucc_lt_castSucc_iff.mpr hj
    have hk' : strandSucc i' < k.castSucc := by rw [hstS]; exact Fin.castSucc_lt_castSucc_iff.mpr hk
    rw [krammerVec_of_straddle q t i' hj' hk', krammerVec_of_straddle q t i hj hk,
      map_add, map_smul, strandPairCastSuccLinearMap_single, strandPairCastSuccLinearMap_single,
      hadj]
  · change krammerVec q t i' (adjPair i).castSucc =
      strandPairCastSuccLinearMap R n (krammerVec q t i (adjPair i))
    rw [← hadj, krammerVec_adjPair, krammerVec_adjPair, map_smul,
      strandPairCastSuccLinearMap_single, hadj]
  · have hj' : (strand i).castSucc = strand i' := hst.symm
    have hk' : strandSucc i' < k.castSucc := by rw [hstS]; exact Fin.castSucc_lt_castSucc_iff.mpr hk
    rw [krammerVec_of_eq_strand_lt q t i' hj' hk', krammerVec_of_eq_strand_lt q t i rfl hk,
      map_add, map_smul, strandPairCastSuccLinearMap_single, strandPairCastSuccLinearMap_single,
      hadj]
    congr 2; exact StrandPair.ext hstS rfl
  · have hj' : (strandSucc i).castSucc = strandSucc i' := hstS.symm
    rw [krammerVec_of_eq_strandSucc_lt q t i' hj', krammerVec_of_eq_strandSucc_lt q t i rfl,
      map_add, map_smul, map_smul, strandPairCastSuccLinearMap_single,
      strandPairCastSuccLinearMap_single]
    congr 3; exact StrandPair.ext hst rfl
  · have hj' : strandSucc i' < j.castSucc := by rw [hstS]; exact Fin.castSucc_lt_castSucc_iff.mpr hj
    rw [krammerVec_of_disjoint q t i' (Or.inr hj'), krammerVec_of_disjoint q t i (Or.inr hj),
      strandPairCastSuccLinearMap_single]

/-- Strand-inclusion equivariance: `strandPairCastSuccLinearMap R n` intertwines
`krammerModuleRep n q t b` with `krammerModuleRep (n + 1) q t (castSuccHom n b)`. -/
theorem krammerModuleRep_castSuccHom_comp (q t : Rˣ) (b : BraidGroup n) (v : StrandPair n → R) :
    krammerModuleRep (n + 1) q t (castSuccHom n b) (strandPairCastSuccLinearMap R n v) =
      strandPairCastSuccLinearMap R n (krammerModuleRep n q t b v) := by
  induction b using BraidGroup.sigma_induction_on generalizing v with
  | sigma i =>
    have hvsum : v = ∑ p : StrandPair n, v p • Pi.single p 1 := by ext r; simp [Pi.single_apply]
    rw [hvsum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul, strandPairCastSuccLinearMap_single,
      krammerModuleRep_apply, krammerModuleRep_apply, castSuccHom_sigma,
      coe_krammerRep_sigma, coe_krammerRep_sigma, krammerMatrix_mulVec_single,
      krammerMatrix_mulVec_single, krammerVec_castSucc]
  | one => simp
  | mul b₁ b₂ hb₁ hb₂ =>
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb₂, hb₁]
  | inv b hb =>
    have h₁ := congrArg (krammerModuleRep (n + 1) q t (castSuccHom n b)⁻¹)
      (hb (krammerModuleRep n q t b⁻¹ v))
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
      ← map_inv] at h₁
    exact h₁.symm

/-- Principal-submatrix stability of `krammerRep` under `castSuccHom n`: restricting rows and
columns to `StrandPair.castSucc` recovers `krammerRep n q t b`. -/
@[simp, grind =]
theorem submatrix_krammerRep_castSuccHom (q t : Rˣ) (b : BraidGroup n) :
    (krammerRep (n + 1) q t (castSuccHom n b) :
      Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R).submatrix
        StrandPair.castSucc StrandPair.castSucc =
      (krammerRep n q t b : Matrix (StrandPair n) (StrandPair n) R) := by
  ext r p
  have h := congrFun (krammerModuleRep_castSuccHom_comp q t b (Pi.single p 1)) r.castSucc
  simpa [Matrix.submatrix_apply, Matrix.mulVec_single_one] using h

private theorem krammerVec_one_one (i : Fin (n - 1)) (p : StrandPair n) :
    krammerVec (1 : R) (1 : R) i p =
      Pi.single (StrandPair.permAct (transposition i) p) 1 := by
  rcases p with ⟨⟨j, k⟩, hjk⟩
  rcases strandPair_rel_cases i hjk with ⟨hj, hk | rfl | rfl | hk⟩ | ⟨rfl, rfl | hk⟩ | rfl | hj
  · rw [krammerVec_of_disjoint 1 1 i (Or.inl hk)]; congr 1; symm
    have hj_fix : transposition i j = j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hj.ne (hj.trans (strand_lt_strandSucc i)).ne
    have hk_fix : transposition i k = k := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans (strand_lt_strandSucc i)).ne
    exact StrandPair.ext (by simp [hj_fix, hk_fix, min_eq_left hjk.le])
      (by simp [hj_fix, hk_fix, max_eq_right hjk.le])
  · rw [krammerVec_of_lt_eq_strand 1 1 i rfl, sub_self, zero_smul, zero_add, one_smul]; congr 1
    have hj_fix : transposition i j = j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hj.ne (hj.trans (strand_lt_strandSucc i)).ne
    have hlt' : j < strandSucc i := hj.trans (strand_lt_strandSucc i)
    exact StrandPair.ext (by simp [hj_fix, min_eq_left hlt'.le])
      (by simp [hj_fix, max_eq_right hlt'.le])
  · rw [krammerVec_of_lt_eq_strandSucc 1 1 i hj rfl, sub_self, mul_zero, zero_smul, add_zero]
    congr 1
    have hj_fix : transposition i j = j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hj.ne (hj.trans (strand_lt_strandSucc i)).ne
    exact StrandPair.ext (by simp [hj_fix, min_eq_left hj.le])
      (by simp [hj_fix, max_eq_right hj.le])
  · rw [krammerVec_of_straddle 1 1 i hj hk, sub_self, zero_pow two_ne_zero, mul_zero, zero_smul,
      add_zero]; congr 1; symm
    have hj_fix : transposition i j = j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hj.ne (hj.trans (strand_lt_strandSucc i)).ne
    have hk_fix : transposition i k = k := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne ((strand_lt_strandSucc i).trans hk).ne' hk.ne'
    exact StrandPair.ext (by simp [hj_fix, hk_fix, min_eq_left hjk.le])
      (by simp [hj_fix, hk_fix, max_eq_right hjk.le])
  · change krammerVec 1 1 i (adjPair i) =
      Pi.single (StrandPair.permAct (transposition i) (adjPair i)) 1
    rw [krammerVec_adjPair, one_pow, mul_one, one_smul]; congr 1; symm
    have hlt := (strand_lt_strandSucc i).le
    exact StrandPair.ext (by simp [min_comm, min_eq_left hlt])
      (by simp [max_comm, max_eq_right hlt])
  · rw [krammerVec_of_eq_strand_lt 1 1 i rfl hk, sub_self, mul_zero, zero_smul, add_zero]; congr 1
    have hk_fix : transposition i k = k := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne ((strand_lt_strandSucc i).trans hk).ne' hk.ne'
    exact StrandPair.ext (by simp [hk_fix, min_eq_left hk.le])
      (by simp [hk_fix, max_eq_right hk.le])
  · rw [krammerVec_of_eq_strandSucc_lt 1 1 i rfl, sub_self, zero_smul, add_zero, one_smul]; congr 1
    have hk_fix : transposition i k = k := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne ((strand_lt_strandSucc i).trans hjk).ne' hjk.ne'
    have hlt' : strand i < k := (strand_lt_strandSucc i).trans hjk
    exact StrandPair.ext (by simp [hk_fix, min_eq_left hlt'.le])
      (by simp [hk_fix, max_eq_right hlt'.le])
  · rw [krammerVec_of_disjoint 1 1 i (Or.inr hj)]; congr 1; symm
    have hj_fix : transposition i j = j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne ((strand_lt_strandSucc i).trans hj).ne' hj.ne'
    have hk_fix : transposition i k = k := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne
        (((strand_lt_strandSucc i).trans hj).trans hjk).ne' (hj.trans hjk).ne'
    exact StrandPair.ext (by simp [hj_fix, hk_fix, min_eq_left hjk.le])
      (by simp [hj_fix, hk_fix, max_eq_right hjk.le])

/-- Permutation specialization at `q = 1` and `t = 1`: `krammerRep n 1 1 b` permutes the standard
basis `{v_{j, k}}` via `StrandPair.permAct (permHom n b)`. -/
@[grind =]
theorem krammerRep_one_one_mulVec_single (b : BraidGroup n) (p : StrandPair n) :
    (krammerRep n (1 : Rˣ) (1 : Rˣ) b : Matrix (StrandPair n) (StrandPair n) R) *ᵥ
      Pi.single p 1 = Pi.single (StrandPair.permAct (permHom n b) p) 1 := by
  induction b using BraidGroup.sigma_induction_on generalizing p with
  | sigma i =>
    rw [coe_krammerRep_sigma, Units.val_one, krammerMatrix_mulVec_single, permHom_sigma,
      krammerVec_one_one]
  | one => rw [map_one, Units.val_one, Matrix.one_mulVec, map_one, StrandPair.permAct_one]; rfl
  | mul b₁ b₂ hb₁ hb₂ =>
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hb₂, hb₁, map_mul,
      StrandPair.permAct_mul_apply]
  | inv b hb =>
    have hmul : (krammerRep n (1 : Rˣ) (1 : Rˣ) b⁻¹ : Matrix (StrandPair n) (StrandPair n) R) *ᵥ
        ((krammerRep n (1 : Rˣ) (1 : Rˣ) b : Matrix (StrandPair n) (StrandPair n) R) *ᵥ
          Pi.single (StrandPair.permAct (permHom n b)⁻¹ p) 1) =
        Pi.single (StrandPair.permAct (permHom n b)⁻¹ p) 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, Matrix.one_mulVec]
    rw [hb, ← StrandPair.permAct_mul_apply, mul_inv_cancel, StrandPair.permAct_one,
      Equiv.refl_apply, ← map_inv] at hmul
    exact hmul

/-- Column `p` of `krammerRep n 1 1 b` is the unit vector at
`StrandPair.permAct (permHom n b) p`. -/
@[simp, grind =]
theorem col_krammerRep_one_one (b : BraidGroup n) (p : StrandPair n) :
    (krammerRep n (1 : Rˣ) (1 : Rˣ) b : Matrix (StrandPair n) (StrandPair n) R).col p =
      Pi.single (StrandPair.permAct (permHom n b) p) 1 := by
  rw [← Matrix.mulVec_single_one, krammerRep_one_one_mulVec_single]

/-- Entrywise permutation-matrix identity for `krammerRep n 1 1 b`. -/
theorem krammerRep_one_one_apply (b : BraidGroup n) (r p : StrandPair n) :
    (krammerRep n (1 : Rˣ) (1 : Rˣ) b : Matrix (StrandPair n) (StrandPair n) R) r p =
      if r = StrandPair.permAct (permHom n b) p then 1 else 0 := by
  have h := congrFun (col_krammerRep_one_one (R := R) b p) r
  rwa [Matrix.col_apply, Pi.single_apply] at h

/-- `[Nontrivial]` positive witness over `ℚ`: on `3` strands (`Nat.choose 3 2 = 3`),
`krammerRep 3 2 3 (sigma 0)` is non-identity. -/
theorem krammerRep_three_rat_sigma_zero_ne_one :
    krammerRep 3 (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
      (sigma 0) ≠ 1 := by
  intro h
  have hadj := congrArg
    (fun g : GL (StrandPair 3) ℚ ↦ (g : Matrix (StrandPair 3) (StrandPair 3) ℚ)
      (adjPair 0) (adjPair 0)) h
  rw [coe_krammerRep_sigma, krammerMatrix_apply, krammerVec_adjPair, Units.val_one] at hadj
  norm_num [Matrix.one_apply] at hadj

/-- `[Nontrivial]` pure-braid witness over `ℚ`: at `(q, t) = (1, 1)` every pure braid acts as `1`,
whereas at `(q, t) = (2, 3)` the pure braid `sigma 0 ^ 2 ∈ BraidGroup 3` acts nontrivially. -/
theorem krammerRep_three_rat_sigma_zero_sq_ne_one :
    krammerRep 3 (1 : ℚˣ) (1 : ℚˣ) (sigma 0 ^ 2) = 1 ∧
      krammerRep 3 (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
        (sigma 0 ^ 2) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro p
    have hpure : permHom 3 (sigma (0 : Fin 2) ^ 2) = 1 :=
      mem_pureSubgroup.mp (sigma_sq_mem_pureSubgroup 0)
    rw [krammerRep_one_one_mulVec_single, hpure, StrandPair.permAct_one, Equiv.refl_apply,
      Units.val_one, Matrix.one_mulVec]
  · intro h
    have hadj := congrArg
      (fun g : GL (StrandPair 3) ℚ ↦
        (g : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ Pi.single (adjPair 0) 1) h
    rw [sq, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, coe_krammerRep_sigma,
      krammerMatrix_mulVec_single, krammerVec_adjPair, Matrix.mulVec_smul,
      krammerMatrix_mulVec_single, krammerVec_adjPair, Units.val_one, Matrix.one_mulVec] at hadj
    have heval := congrFun hadj (adjPair 0)
    norm_num [Pi.single_apply] at heval

end InclusionAndPerm

end BraidGroup
