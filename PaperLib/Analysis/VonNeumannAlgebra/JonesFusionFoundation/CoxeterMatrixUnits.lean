module

public import PaperLib.Analysis.VonNeumannAlgebra.CoxeterPathAlgebra

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Endpoint-Sector Matrix-Unit Generation of the Coxeter Path Representation

This module establishes the endpoint-sector matrix-unit generation theorem for the
finite-dimensional Coxeter–Dynkin $A_{m-1}$ path matrix representation of the Temperley–Lieb algebra
$\mathrm{TL}_n(2\cos(\pi/m))$ ($m \ge 3$), together with left-inclusion Markov trace symmetry,
left-sandwich reduction, and constancy of bounded discrete harmonic functions on parity classes
of $A_{m-1}$.

## Main declarations

* `PaperLib.VonNeumannAlgebra.cPathInit`, `PaperLib.VonNeumannAlgebra.cPathInit_apply`,
  `PaperLib.VonNeumannAlgebra.cPathSnoc`, `PaperLib.VonNeumannAlgebra.cPathSnoc_last`,
  `PaperLib.VonNeumannAlgebra.cPathInit_snoc`, `PaperLib.VonNeumannAlgebra.cPath_ext`,
  `PaperLib.VonNeumannAlgebra.cPathExtend`, `PaperLib.VonNeumannAlgebra.cPathExtend_apply`:
  prefix truncation, one-step extension, extensionality, and endpoint-block matrix extension on
  $A_{m-1}$ Coxeter paths.
* `PaperLib.VonNeumannAlgebra.isEndpointPreserving_pathMatrixRep`,
  `PaperLib.VonNeumannAlgebra.pathMatrixRep_strandIncl`: endpoint preservation and strand-inclusion
  compatibility of `pathMatrixRep`.
* `PaperLib.VonNeumannAlgebra.coxeterPath_le_and_parity`,
  `PaperLib.VonNeumannAlgebra.exists_coxeterPath_last`: endpoint bound, parity, and existence of
  $n$-step Coxeter paths ending at any admissible vertex.
* `PaperLib.VonNeumannAlgebra.single_mem_range_pathMatrixRep`: every matrix unit between $n$-step
  Coxeter paths sharing the same endpoint belongs to the range of `pathMatrixRep`.
* `PaperLib.VonNeumannAlgebra.exists_endpoint_scalar_of_comm_pathMatrixRep`: every element of the
  center of the image of `pathMatrixRep` is diagonal and constant on each endpoint sector.
* `PaperLib.VonNeumannAlgebra.tlEmbed`, `PaperLib.VonNeumannAlgebra.tlEmbed_e`,
  `PaperLib.VonNeumannAlgebra.tlLeftIncl`, `PaperLib.VonNeumannAlgebra.tlLeftIncl_e`,
  `PaperLib.VonNeumannAlgebra.tlLeftIncl_strandIncl`,
  `PaperLib.VonNeumannAlgebra.isMarkovTrace_tlLeftIncl`,
  `PaperLib.VonNeumannAlgebra.isMarkovTrace_tlLeftIncl_mul_e_zero`,
  `PaperLib.VonNeumannAlgebra.tl_left_sandwich`: shifted Temperley–Lieb embeddings, left strand
  inclusion, left Markov trace identities, and left-sandwich reduction.
* `PaperLib.VonNeumannAlgebra.harmonic_real_const_on_parity`: bounded Perron–Frobenius harmonic
  functions on the $A_{m-1}$ Bratteli diagram are constant on each parity class.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25.
* V. F. R. Jones and V. S. Sunder, *Introduction to Subfactors*, Cambridge University Press, 1997.

All proofs use only standard Lean axioms.
-/

public section

open scoped TauCeti.TemperleyLieb
open TauCeti TauCeti.TemperleyLieb

namespace PaperLib.VonNeumannAlgebra

/-- Truncate an `(n + 1)`-step Coxeter path to its `n`-step initial prefix. -/
def cPathInit {m n : ℕ} (γ : CoxeterPath m (n + 1)) : CoxeterPath m n :=
  ⟨Fin.init γ.1, γ.2.1, fun k ↦ γ.2.2 k.castSucc⟩

/-- Vertex evaluation of `cPathInit`. -/
theorem cPathInit_apply {m n : ℕ} (γ : CoxeterPath m (n + 1)) (k : Fin (n + 1)) :
    (cPathInit γ).1 k = γ.1 k.castSucc := by
  rfl

/-- Extend an `n`-step Coxeter path by one adjacent vertex `v`. -/
def cPathSnoc {m n : ℕ} (ξ : CoxeterPath m n) (v : Fin (m - 1))
    (hv : IsPathAdj (ξ.1 (Fin.last n)) v) : CoxeterPath m (n + 1) :=
  ⟨Fin.snoc ξ.1 v,
    ⟨by
      rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl,
        Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1))]
      exact ξ.2.1,
     fun k ↦ Fin.lastCases (by
        rw [Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1)),
          show (Fin.last n).succ = Fin.last (n + 1) from rfl,
          Fin.snoc_last (α := fun _ ↦ Fin (m - 1))]
        exact hv)
      (fun j ↦ by
        rw [Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1)),
          show j.castSucc.succ = j.succ.castSucc from rfl,
          Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1))]
        exact ξ.2.2 j) k⟩⟩

/-- The final vertex of `cPathSnoc ξ v hv` is `v`. -/
@[simp] theorem cPathSnoc_last {m n : ℕ} (ξ : CoxeterPath m n) (v : Fin (m - 1))
    (hv : IsPathAdj (ξ.1 (Fin.last n)) v) :
    (cPathSnoc ξ v hv).1 (Fin.last (n + 1)) = v :=
  Fin.snoc_last (α := fun _ ↦ Fin (m - 1)) v ξ.1

private lemma cPathSnoc_castSucc {m n : ℕ} (ξ : CoxeterPath m n) (v : Fin (m - 1))
    (hv : IsPathAdj (ξ.1 (Fin.last n)) v) (k : Fin (n + 1)) :
    (cPathSnoc ξ v hv).1 k.castSucc = ξ.1 k :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1)) v ξ.1 k

/-- Truncating `cPathSnoc ξ v hv` recovers `ξ`. -/
@[simp] theorem cPathInit_snoc {m n : ℕ} (ξ : CoxeterPath m n) (v : Fin (m - 1))
    (hv : IsPathAdj (ξ.1 (Fin.last n)) v) :
    cPathInit (cPathSnoc ξ v hv) = ξ :=
  Subtype.ext (Fin.init_snoc (α := fun _ ↦ Fin (m - 1)) v ξ.1)

/-- Two `(n + 1)`-step Coxeter paths are equal if their prefixes and final vertices coincide. -/
theorem cPath_ext {m n : ℕ} {a b : CoxeterPath m (n + 1)} (hi : cPathInit a = cPathInit b)
    (hl : a.1 (Fin.last (n + 1)) = b.1 (Fin.last (n + 1))) : a = b :=
  Subtype.ext <| funext fun k ↦
    Fin.lastCases hl (fun j ↦ congrFun (congrArg Subtype.val hi) j) k

/-- Extend a matrix on `n`-step Coxeter paths to `(n + 1)`-step Coxeter paths diagonally in the
final vertex. -/
def cPathExtend {m n : ℕ} (M : Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ) :
    Matrix (CoxeterPath m (n + 1)) (CoxeterPath m (n + 1)) ℂ :=
  Matrix.of fun γ' γ ↦
    if γ'.1 (Fin.last (n + 1)) = γ.1 (Fin.last (n + 1)) then
      M (cPathInit γ') (cPathInit γ)
    else 0

/-- Matrix entry evaluation of `cPathExtend`. -/
theorem cPathExtend_apply {m n : ℕ} (M : Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ)
    (γ' γ : CoxeterPath m (n + 1)) :
    cPathExtend M γ' γ =
      if γ'.1 (Fin.last (n + 1)) = γ.1 (Fin.last (n + 1)) then
        M (cPathInit γ') (cPathInit γ)
      else 0 := by
  rfl

/-- Every operator in the image of `pathMatrixRep` preserves the final vertex of Coxeter paths. -/
theorem isEndpointPreserving_pathMatrixRep {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (x : TemperleyLieb ℂ (pathLoopParam m : ℂ) n)
    {γ' γ : CoxeterPath m n} (hne : γ'.1 (Fin.last n) ≠ γ.1 (Fin.last n)) :
    pathMatrixRep hm n x γ' γ = 0 := by
  induction x using TemperleyLieb.induction generalizing γ' γ with
  | e i =>
    rw [pathMatrixRep_e, Matrix.smul_apply, pathProjMatrix_apply]
    split_ifs with hc
    · exact absurd (hc.2 (Fin.last n) (by simp; omega)) hne
    · simp
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Matrix.smul_apply,
      Matrix.one_apply_ne (fun h ↦ hne (congrArg (fun ξ : CoxeterPath m n ↦ ξ.1 (Fin.last n)) h)),
      smul_zero]
  | add _ _ hu hv => rw [map_add, Matrix.add_apply, hu hne, hv hne, add_zero]
  | mul _ _ hu hv =>
    rw [map_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ζ _ ↦ ?_
    by_cases hζ : γ'.1 (Fin.last n) = ζ.1 (Fin.last n)
    · rw [hv (hζ ▸ hne), mul_zero]
    · rw [hu hζ, zero_mul]

/-- The Temperley–Lieb strand inclusion corresponds under `pathMatrixRep` to `cPathExtend`. -/
theorem pathMatrixRep_strandIncl {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (y : TemperleyLieb ℂ (pathLoopParam m : ℂ) (n + 1)) :
    pathMatrixRep hm (n + 2) (strandIncl y) = cPathExtend (pathMatrixRep hm (n + 1) y) := by
  induction y using TemperleyLieb.induction with
  | e i =>
    rw [strandIncl_e, pathMatrixRep_e, pathMatrixRep_e]
    ext γ' γ
    simp only [Matrix.smul_apply, cPathExtend_apply, pathProjMatrix_apply, Fin.val_castSucc]
    by_cases hlast : γ'.1 (Fin.last (n + 2)) = γ.1 (Fin.last (n + 2))
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hlast).elim]
      have hiff : (γ.1 ⟨i.1, by omega⟩ = γ.1 ⟨i.1 + 2, by omega⟩ ∧
            ∀ k : Fin (n + 2 + 1), (k : ℕ) ≠ i.1 + 1 → γ'.1 k = γ.1 k) ↔
          ((cPathInit γ).1 ⟨i.1, by omega⟩ = (cPathInit γ).1 ⟨i.1 + 2, by omega⟩ ∧
            ∀ k : Fin (n + 1 + 1), (k : ℕ) ≠ i.1 + 1 →
              (cPathInit γ').1 k = (cPathInit γ).1 k) :=
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk ↦ h2 k.castSucc hk⟩,
         fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦
          Fin.lastCases (fun _ ↦ hlast)
            (fun j hj ↦ h2 j (by simpa [Fin.val_castSucc] using hj)) k⟩⟩
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (hiff.mp h1)).elim
      · exact (h1 (hiff.mpr h2)).elim
      · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hlast h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hlast (h.2 (Fin.last (n + 2)) (by simp; omega))).elim,
        smul_zero]
  | algebraMap c =>
    ext γ' γ
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Matrix.smul_apply,
      cPathExtend_apply]
    split_ifs with hlast
    · by_cases hγ : γ' = γ
      · subst hγ; simp
      · rw [Matrix.one_apply_ne hγ, Matrix.one_apply_ne fun hi ↦ hγ (cPath_ext hi hlast)]
    · rw [Matrix.one_apply_ne (fun h ↦ hlast (congrArg (fun ξ : CoxeterPath m (n + 2) ↦
        ξ.1 (Fin.last (n + 2))) h)), smul_zero]
  | add _ _ ha hb =>
    ext γ' γ
    simp only [map_add, Matrix.add_apply, ha, hb, cPathExtend_apply]
    split_ifs <;> simp
  | mul a b ha hb =>
    rw [map_mul, map_mul, ha, hb]
    ext γ' γ
    set A := pathMatrixRep hm (n + 1) a
    set B := pathMatrixRep hm (n + 1) b
    simp only [Matrix.mul_apply, cPathExtend_apply]
    split_ifs with hlast
    · have hsum : ∑ ξ : CoxeterPath m (n + 2),
          (if γ'.1 (Fin.last (n + 2)) = ξ.1 (Fin.last (n + 2)) then
              A (cPathInit γ') (cPathInit ξ)
            else 0) *
          (if ξ.1 (Fin.last (n + 2)) = γ.1 (Fin.last (n + 2)) then
              B (cPathInit ξ) (cPathInit γ)
            else 0) =
          ∑ ξ : CoxeterPath m (n + 2) with ξ.1 (Fin.last (n + 2)) = γ.1 (Fin.last (n + 2)),
            A (cPathInit γ') (cPathInit ξ) * B (cPathInit ξ) (cPathInit γ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp_all
      have h0 : ∑ η : CoxeterPath m (n + 1) with
            ¬IsPathAdj (η.1 (Fin.last (n + 1))) (γ.1 (Fin.last (n + 2))),
          A (cPathInit γ') η * B η (cPathInit γ) = 0 :=
        Finset.sum_eq_zero fun η hη ↦ by
          dsimp only [B]
          rw [isEndpointPreserving_pathMatrixRep hm (n + 1) b (fun heq ↦
            (Finset.mem_filter.mp hη).2 (by rw [heq]; exact γ.2.2 (Fin.last (n + 1)))), mul_zero]
      have hRHS : pathMatrixRep hm (n + 1) (a * b) (cPathInit γ') (cPathInit γ) =
          ∑ η : CoxeterPath m (n + 1) with
              IsPathAdj (η.1 (Fin.last (n + 1))) (γ.1 (Fin.last (n + 2))),
            A (cPathInit γ') η * B η (cPathInit γ) := by
        rw [map_mul, Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun η : CoxeterPath m (n + 1) ↦
            IsPathAdj (η.1 (Fin.last (n + 1))) (γ.1 (Fin.last (n + 2)))),
          h0, add_zero]
      rw [hsum, hRHS]
      exact Finset.sum_bij' (fun ξ _ ↦ cPathInit ξ)
        (fun η hη ↦ cPathSnoc η (γ.1 (Fin.last (n + 2))) (Finset.mem_filter.mp hη).2)
        (fun ξ hξ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← (Finset.mem_filter.mp hξ).2]; exact ξ.2.2 (Fin.last (n + 1))⟩)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, cPathSnoc_last _ _ _⟩)
        (fun ξ hξ ↦ cPath_ext (cPathInit_snoc _ _ _)
          (by rw [cPathSnoc_last, (Finset.mem_filter.mp hξ).2]))
        (fun _ _ ↦ cPathInit_snoc _ _ _) (fun _ _ ↦ rfl)
    · refine Finset.sum_eq_zero fun ξ _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hlast
      all_goals simp

private lemma cPathExtend_mem_range {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    {M : Matrix (CoxeterPath m (n + 1)) (CoxeterPath m (n + 1)) ℂ}
    (hM : M ∈ (pathMatrixRep hm (n + 1)).range) :
    cPathExtend M ∈ (pathMatrixRep hm (n + 2)).range := by
  obtain ⟨x, rfl⟩ := hM
  exact ⟨strandIncl x, pathMatrixRep_strandIncl hm n x⟩

/-- The endpoint of an `n`-step Coxeter path is bounded by `n` and has the same parity as `n`. -/
theorem coxeterPath_le_and_parity {m : ℕ} :
    ∀ {n : ℕ} (γ : CoxeterPath m n),
      (γ.1 (Fin.last n) : ℕ) ≤ n ∧ (γ.1 (Fin.last n) : ℕ) % 2 = n % 2
  | 0, γ => ⟨by rw [Fin.last_zero, γ.2.1], by rw [Fin.last_zero, γ.2.1]⟩
  | n + 1, γ => by
    have ⟨hle, hpar⟩ := coxeterPath_le_and_parity (cPathInit γ)
    have hadj := γ.2.2 (Fin.last n)
    rw [isPathAdj_iff] at hadj
    change ((cPathInit γ).1 (Fin.last n) : ℕ) + 1 = (γ.1 (Fin.last (n + 1)) : ℕ) ∨
      (γ.1 (Fin.last (n + 1)) : ℕ) + 1 = ((cPathInit γ).1 (Fin.last n) : ℕ) at hadj
    omega

/-- Every vertex `v` of $A_{m-1}$ with `v ≤ n` and `v ≡ n [MOD 2]` is the endpoint of some
`n`-step Coxeter path. -/
theorem exists_coxeterPath_last {m n : ℕ} (hm : 3 ≤ m) {v : Fin (m - 1)}
    (hv : (v : ℕ) ≤ n) (hpar : (v : ℕ) % 2 = n % 2) :
    ∃ γ : CoxeterPath m n, γ.1 (Fin.last n) = v := by
  by_cases hv0 : (v : ℕ) = 0
  · refine ⟨⟨fun k ↦ ⟨if k.1 % 2 = 0 then 0 else 1, by split_ifs <;> omega⟩, by simp, fun k ↦ by
      rw [isPathAdj_iff]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega⟩,
      by ext; simp only [Fin.val_last]; split_ifs <;> omega⟩
  · refine ⟨⟨fun k ↦ ⟨if k.1 ≤ v.1 then k.1 else if (k.1 - v.1) % 2 = 0 then v.1 else v.1 - 1,
        by split_ifs <;> omega⟩, by simp, fun k ↦ by
      rw [isPathAdj_iff]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega⟩,
      by ext; simp only [Fin.val_last]; split_ifs <;> omega⟩

private lemma single_mul_mat_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι)
    (M : Matrix ι ι ℂ) :
    Matrix.single a a (1 : ℂ) * M * Matrix.single b b (1 : ℂ) =
      M a b • Matrix.single a b (1 : ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [hcb.symm]) (by simp),
    Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca.symm]) (by simp)]
  split_ifs <;> simp_all

private lemma matrix_single_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : ι) :
    Matrix.single a b (1 : ℂ) * Matrix.single b c (1 : ℂ) = Matrix.single a c (1 : ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b (fun z _ hzb ↦ by simp [hzb.symm]) (by simp)]
  split_ifs <;> simp_all

private lemma cPathExtend_single_mul_mat_mul_single {m n : ℕ} (ξ : CoxeterPath m (n + 1))
    (M : Matrix (CoxeterPath m (n + 2)) (CoxeterPath m (n + 2)) ℂ)
    (a b : CoxeterPath m (n + 2)) :
    (cPathExtend (Matrix.single ξ ξ (1 : ℂ)) * M *
        cPathExtend (Matrix.single ξ ξ (1 : ℂ))) a b =
      if cPathInit a = ξ ∧ cPathInit b = ξ then M a b else 0 := by
  simp only [Matrix.mul_apply, cPathExtend_apply, Matrix.single_apply]
  have h1 (x : CoxeterPath m (n + 2)) :
      (∑ c, (if a.1 (Fin.last (n + 2)) = c.1 (Fin.last (n + 2))
        then if ξ = cPathInit a ∧ ξ = cPathInit c then (1 : ℂ) else 0 else 0) * M c x) =
      if cPathInit a = ξ then M a x else 0 := by
    rw [Finset.sum_eq_single a (fun c _ hca ↦ by
      split_ifs with hl h2
      · exact (hca (cPath_ext (h2.2.symm.trans h2.1) hl.symm)).elim
      all_goals simp) (by simp)]
    by_cases ha : cPathInit a = ξ <;> simp [ha, Ne.symm]
  simp_rw [h1]
  rw [Finset.sum_eq_single b (fun c _ hcb ↦ by
    split_ifs with ha hl h2
    · exact (hcb (cPath_ext (h2.1.symm.trans h2.2) hl)).elim
    all_goals simp) (by simp)]
  by_cases ha : cPathInit a = ξ <;> by_cases hb : cPathInit b = ξ <;> simp [ha, hb, Ne.symm]

/-- **Endpoint-sector matrix-unit generation**: for every $m \ge 3$ and $n \in \mathbb{N}$, every
matrix unit $E_{\gamma_1, \gamma_2}$ between $n$-step Coxeter paths on $A_{m-1}$ sharing the same
endpoint belongs to the range of `pathMatrixRep hm n`. -/
theorem single_mem_range_pathMatrixRep {m : ℕ} (hm : 3 ≤ m) :
    ∀ (n : ℕ) (γ₁ γ₂ : CoxeterPath m n), γ₁.1 (Fin.last n) = γ₂.1 (Fin.last n) →
      Matrix.single γ₁ γ₂ (1 : ℂ) ∈ (pathMatrixRep hm n).range
  | 0, γ₁, γ₂, _ => by
    have hu : ∀ γ : CoxeterPath m 0, γ = γ₁ := fun γ ↦
      Subtype.ext <| funext fun k ↦ by fin_cases k; exact Fin.ext (γ.2.1.trans γ₁.2.1.symm)
    rw [show Matrix.single γ₁ γ₂ (1 : ℂ) = 1 by ext a b; rw [hu a, hu b, hu γ₂]; simp]
    exact one_mem _
  | 1, γ₁, γ₂, _ => by
    have h1 : ∀ γ : CoxeterPath m 1, (γ.1 1 : ℕ) = 1 := fun γ ↦ by
      have hadj := γ.2.2 0
      rw [isPathAdj_iff] at hadj
      have := γ.2.1
      change (γ.1 0 : ℕ) + 1 = (γ.1 1 : ℕ) ∨ (γ.1 1 : ℕ) + 1 = (γ.1 0 : ℕ) at hadj
      omega
    have hu : ∀ γ : CoxeterPath m 1, γ = γ₁ := fun γ ↦ Subtype.ext <| funext fun k ↦ by
      fin_cases k
      · exact Fin.ext (γ.2.1.trans γ₁.2.1.symm)
      · exact Fin.ext ((h1 γ).trans (h1 γ₁).symm)
    rw [show Matrix.single γ₁ γ₂ (1 : ℂ) = 1 by ext a b; rw [hu a, hu b, hu γ₂]; simp]
    exact one_mem _
  | n + 2, γ₁, γ₂, hend => by
    set R := (pathMatrixRep hm (n + 2)).range
    set P := pathProjMatrix m (n + 2) (Fin.last n)
    have hδ0 : (pathLoopParam m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
    have hP_mem : P ∈ R := ⟨(pathLoopParam m : ℂ)⁻¹ • e (pathLoopParam m : ℂ) (Fin.last n), by
      change pathMatrixRep hm (n + 2) _ = P
      rw [map_smul, pathMatrixRep_e, smul_smul, inv_mul_cancel₀ hδ0, one_smul]⟩
    have hdiag : ∀ γ : CoxeterPath m (n + 2), Matrix.single γ γ (1 : ℂ) ∈ R := fun γ ↦ by
      set ξ := cPathInit γ
      set r := ξ.1 (Fin.last (n + 1))
      set u := ξ.1 ⟨n, by omega⟩
      have hu_adj : IsPathAdj r u := (ξ.2.2 ⟨n, by omega⟩).symm
      set γ_u := cPathSnoc ξ u hu_adj
      set E := cPathExtend (Matrix.single ξ ξ (1 : ℂ))
      have hEξ : E ∈ R :=
        cPathExtend_mem_range hm n (single_mem_range_pathMatrixRep hm (n + 1) ξ ξ rfl)
      set c_u : ℂ := ((pathVertexWeight m r / (pathLoopParam m * pathVertexWeight m u) : ℝ) : ℂ)
      have hprod_eq : E * P * E = c_u • Matrix.single γ_u γ_u (1 : ℂ) := by
        ext a b
        rw [cPathExtend_single_mul_mat_mul_single, Matrix.smul_apply, smul_eq_mul,
          Matrix.single_apply]
        by_cases hab : γ_u = a ∧ γ_u = b
        · rcases hab with ⟨rfl, rfl⟩
          have hi : cPathInit γ_u = ξ := cPathInit_snoc ξ u hu_adj
          have h0 : γ_u.1 ⟨n, by omega⟩ = u := cPathSnoc_castSucc ξ u hu_adj ⟨n, by omega⟩
          have h1 : γ_u.1 ⟨n + 1, by omega⟩ = r := cPathSnoc_castSucc ξ u hu_adj (Fin.last (n + 1))
          have h2 : γ_u.1 ⟨n + 2, by omega⟩ = u := cPathSnoc_last ξ u hu_adj
          simp only [P, hi, and_self, ite_true, mul_one, pathProjMatrix_apply, Fin.val_last, h0,
            h1, h2, ← sq, Real.sqrt_sq (pathVertexWeight_pos r).le, implies_true]
          rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim, mul_zero]
          split_ifs with hinit
          · dsimp only [P]
            rw [pathProjMatrix_apply]
            split_ifs with hc
            · exfalso
              apply hab
              have hb : b.1 (Fin.last (n + 2)) = u :=
                (show b.1 (Fin.last (n + 2)) = b.1 ⟨n, by omega⟩ by
                  simpa only [Fin.last] using hc.1.symm).trans
                (show (cPathInit b).1 ⟨n, by omega⟩ = u by rw [hinit.2])
              have ha : a.1 (Fin.last (n + 2)) = u :=
                (hc.2 (Fin.last (n + 2)) (by simp)).trans hb
              exact ⟨cPath_ext ((cPathInit_snoc _ _ _).trans hinit.1.symm)
                ((cPathSnoc_last _ _ _).trans ha.symm),
                cPath_ext ((cPathInit_snoc _ _ _).trans hinit.2.symm)
                ((cPathSnoc_last _ _ _).trans hb.symm)⟩
            · rfl
          · rfl
      have hcu_ne : c_u ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (pathVertexWeight_pos r)
        (mul_pos (pathLoopParam_pos hm) (pathVertexWeight_pos u))).ne'
      have hγu_mem : Matrix.single γ_u γ_u (1 : ℂ) ∈ R := by
        have hmem := mul_mem (mul_mem hEξ hP_mem) hEξ
        rw [hprod_eq] at hmem
        have hsm := SMulMemClass.smul_mem c_u⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hcu_ne, one_smul] at hsm
      by_cases hvu : γ.1 (Fin.last (n + 2)) = u
      · rwa [cPath_ext (cPathInit_snoc _ _ _).symm (hvu.trans (cPathSnoc_last _ _ _).symm)]
      · have hdiff : E - Matrix.single γ_u γ_u (1 : ℂ) = Matrix.single γ γ (1 : ℂ) := by
          have hor_eq : ∀ c : CoxeterPath m (n + 2), cPathInit c = ξ → c = γ_u ∨ c = γ :=
            fun c hc ↦ by
            have hγ_adj : IsPathAdj r (γ.1 (Fin.last (n + 2))) := γ.2.2 (Fin.last (n + 1))
            have hc_adj : IsPathAdj r (c.1 (Fin.last (n + 2))) := by
              have := c.2.2 (Fin.last (n + 1))
              rwa [show c.1 (Fin.last (n + 1)).castSucc = (cPathInit c).1 (Fin.last (n + 1))
                from rfl, hc] at this
            rw [isPathAdj_iff] at hu_adj hγ_adj hc_adj
            have : (γ.1 (Fin.last (n + 2)) : ℕ) ≠ (u : ℕ) := fun h ↦ hvu (Fin.ext h)
            have hor : (c.1 (Fin.last (n + 2)) : ℕ) = (u : ℕ) ∨
                (c.1 (Fin.last (n + 2)) : ℕ) = (γ.1 (Fin.last (n + 2)) : ℕ) := by omega
            exact (hor.imp Fin.ext Fin.ext).imp
              (fun hcu ↦ cPath_ext (hc.trans (cPathInit_snoc _ _ _).symm)
                (hcu.trans (cPathSnoc_last _ _ _).symm))
              (fun hcγ ↦ cPath_ext hc hcγ)
          have hne_uγ : γ_u ≠ γ := fun h ↦ hvu (by rw [← h, cPathSnoc_last])
          ext a b
          simp only [E, Matrix.sub_apply, cPathExtend_apply, Matrix.single_apply]
          by_cases hab : a = b
          · subst hab
            simp only [ite_true, and_self]
            by_cases hi : ξ = cPathInit a
            · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
              rcases hor_eq a hi.symm with rfl | rfl <;> simp [hne_uγ, hne_uγ.symm]
            · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
                ite_eq_right_iff.mpr fun h : γ_u = a ↦ (hi (h ▸ (cPathInit_snoc _ _ _).symm)).elim,
                ite_eq_right_iff.mpr fun h : γ = a ↦ (hi (h ▸ rfl)).elim, sub_self]
          · rw [ite_eq_right_iff.mpr fun h : γ_u = a ∧ γ_u = b ↦ (hab (h.1.symm.trans h.2)).elim,
              ite_eq_right_iff.mpr fun h : γ = a ∧ γ = b ↦ (hab (h.1.symm.trans h.2)).elim,
              sub_zero]
            split_ifs with hl hi
            · exact (hab (cPath_ext (hi.1.symm.trans hi.2) hl)).elim
            all_goals rfl
        rw [← hdiff]
        exact sub_mem hEξ hγu_mem
    have hsame : ∀ (a b : CoxeterPath m (n + 2)),
        a.1 (Fin.last (n + 2)) = b.1 (Fin.last (n + 2)) →
        (cPathInit a).1 (Fin.last (n + 1)) = (cPathInit b).1 (Fin.last (n + 1)) →
        Matrix.single a b (1 : ℂ) ∈ R := fun a b hlast hpen ↦ by
      have hext := cPathExtend_mem_range hm n
        (single_mem_range_pathMatrixRep hm (n + 1) (cPathInit a) (cPathInit b) hpen)
      have hmul := single_mul_mat_mul_single a b
        (cPathExtend (Matrix.single (cPathInit a) (cPathInit b) (1 : ℂ)))
      rw [show cPathExtend (Matrix.single (cPathInit a) (cPathInit b) (1 : ℂ)) a b = 1 by
        simp [cPathExtend_apply, hlast], one_smul] at hmul
      rw [← hmul]
      exact mul_mem (mul_mem (hdiag a) hext) (hdiag b)
    set v := γ₁.1 (Fin.last (n + 2))
    set r₁ := (cPathInit γ₁).1 (Fin.last (n + 1))
    set r₂ := (cPathInit γ₂).1 (Fin.last (n + 1))
    by_cases hr : r₁ = r₂
    · exact hsame γ₁ γ₂ hend hr
    · have hr1_adj : IsPathAdj r₁ v := γ₁.2.2 (Fin.last (n + 1))
      have hr2_adj : IsPathAdj r₂ v := hend ▸ γ₂.2.2 (Fin.last (n + 1))
      have ⟨h1_le, h1_par⟩ := coxeterPath_le_and_parity (cPathInit γ₁)
      have ⟨h2_le, _⟩ := coxeterPath_le_and_parity (cPathInit γ₂)
      have hv_le : (v : ℕ) ≤ n := by
        rw [isPathAdj_iff] at hr1_adj hr2_adj
        have : (r₁ : ℕ) ≠ (r₂ : ℕ) := fun h ↦ hr (Fin.ext h)
        omega
      obtain ⟨ζ, hζ⟩ := exists_coxeterPath_last hm hv_le (by rw [isPathAdj_iff] at hr1_adj; omega)
      set α₁ := cPathSnoc (cPathSnoc ζ r₁ (hζ ▸ hr1_adj.symm)) v
        (by rw [cPathSnoc_last]; exact hr1_adj)
      set α₂ := cPathSnoc (cPathSnoc ζ r₂ (hζ ▸ hr2_adj.symm)) v
        (by rw [cPathSnoc_last]; exact hr2_adj)
      have hα_ent : P α₁ α₂ ≠ 0 := by
        dsimp only [P]
        rw [pathProjMatrix_apply]
        have h2n : α₂.1 ⟨n, by omega⟩ = v := by
          change α₂.1 (Fin.last n).castSucc.castSucc = v
          rw [cPathSnoc_castSucc, cPathSnoc_castSucc, hζ]
        have hagree : ∀ k : Fin (n + 3), (k : ℕ) ≠ n + 1 → α₁.1 k = α₂.1 k := fun k ↦
          Fin.lastCases (fun _ ↦ by rw [cPathSnoc_last, cPathSnoc_last])
            (fun j ↦ Fin.lastCases (fun hk ↦ (hk (by simp [Fin.val_castSucc])).elim)
              (fun _ _ ↦ by dsimp only [α₁, α₂]; simp only [cPathSnoc_castSucc]) j) k
        simp only [Fin.val_last]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨h2n.trans (cPathSnoc_last _ _ _).symm, hagree⟩).elim]
        exact Complex.ofReal_ne_zero.mpr (div_pos (Real.sqrt_pos.mpr (mul_pos
          (pathVertexWeight_pos _) (pathVertexWeight_pos _)))
          (mul_pos (pathLoopParam_pos hm) (pathVertexWeight_pos _))).ne'
      have hα12 : Matrix.single α₁ α₂ (1 : ℂ) ∈ R := by
        have hmem := mul_mem (mul_mem (hdiag α₁) hP_mem) (hdiag α₂)
        rw [single_mul_mat_mul_single] at hmem
        have hsm := SMulMemClass.smul_mem (P α₁ α₂)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hα_ent, one_smul] at hsm
      rw [← matrix_single_mul_single γ₁ α₂ γ₂, ← matrix_single_mul_single γ₁ α₁ α₂]
      exact mul_mem (mul_mem (hsame γ₁ α₁ (cPathSnoc_last _ _ _).symm
        (by rw [cPathInit_snoc, cPathSnoc_last])) hα12)
        (hsame α₂ γ₂ ((cPathSnoc_last _ _ _).trans hend) (by rw [cPathInit_snoc, cPathSnoc_last]))

/-- Every matrix in the center of the range of `pathMatrixRep hm n` is diagonal and constant on
each endpoint sector. -/
theorem exists_endpoint_scalar_of_comm_pathMatrixRep {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    {Z : Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ} (hZ_mem : Z ∈ (pathMatrixRep hm n).range)
    (hZ_comm : ∀ M ∈ (pathMatrixRep hm n).range, Z * M = M * Z) :
    (∀ γ₁ γ₂ : CoxeterPath m n, γ₁ ≠ γ₂ → Z γ₁ γ₂ = 0) ∧
    (∀ γ₁ γ₂ : CoxeterPath m n, γ₁.1 (Fin.last n) = γ₂.1 (Fin.last n) → Z γ₁ γ₁ = Z γ₂ γ₂) := by
  refine ⟨fun γ₁ γ₂ hne ↦ ?_, fun γ₁ γ₂ hend ↦ ?_⟩
  · by_cases hend : γ₁.1 (Fin.last n) = γ₂.1 (Fin.last n)
    · have hcomm := congrArg (fun M ↦ M γ₁ γ₂)
        (hZ_comm (Matrix.single γ₁ γ₁ 1) (single_mem_range_pathMatrixRep hm n γ₁ γ₁ rfl))
      simp only [Matrix.mul_apply, Matrix.single_apply, true_and] at hcomm
      rw [Finset.sum_eq_zero fun c _ ↦ by simp [hne],
        Finset.sum_eq_single γ₁ (fun c _ hc ↦ by simp [hc.symm]) (by simp)] at hcomm
      simpa using hcomm.symm
    · obtain ⟨x, rfl⟩ := hZ_mem
      exact isEndpointPreserving_pathMatrixRep hm n x hend
  · have hcomm := congrArg (fun M ↦ M γ₁ γ₂)
      (hZ_comm (Matrix.single γ₁ γ₂ 1) (single_mem_range_pathMatrixRep hm n γ₁ γ₂ hend))
    simp only [Matrix.mul_apply, Matrix.single_apply, true_and, and_true] at hcomm
    rw [Finset.sum_eq_single γ₁ (fun c _ hc ↦ by simp [hc.symm]) (by simp),
      Finset.sum_eq_single γ₂ (fun c _ hc ↦ by simp [hc.symm]) (by simp)] at hcomm
    simpa using hcomm

/-! ### Section 2: Left-Inclusion Symmetry, Left-Markov Trace, and Sandwich Reduction -/

/-- Shifted $*$-algebra embedding $\mathrm{TL}_n(\delta) \to \mathrm{TL}_b(\delta)$ mapping
generator $e_i$ to $e_{i + a}$. -/
noncomputable def tlEmbed {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n a b : ℕ) (h : n + a ≤ b) :
    TemperleyLieb ℂ δ n →⋆ₐ[ℂ] TemperleyLieb ℂ δ b :=
  let φ := TemperleyLieb.lift (fun i : Fin (n - 1) ↦ e δ ⟨i.1 + a, by omega⟩)
    (fun _ ↦ e_mul_self _) (fun hij ↦ e_mul_e_mul_e (by dsimp only; omega))
    (fun hij ↦ (commute_e (by dsimp only; omega)).eq)
  { φ with
    map_star' := map_star_iff.mpr fun i ↦ by
      change star (φ (e δ i)) = φ (e δ i)
      rw [show φ (e δ i) = e δ ⟨i.1 + a, by omega⟩ from lift_e _ _ _ _ i]
      exact star_e _ }

/-- Generator evaluation of `tlEmbed`. -/
@[simp] theorem tlEmbed_e {δ : ℂ} [Fact (IsSelfAdjoint δ)] {n a b : ℕ} (h : n + a ≤ b)
    (i : Fin (n - 1)) :
    tlEmbed (δ := δ) n a b h (e δ i) = e δ ⟨i.1 + a, by omega⟩ :=
  lift_e _ _ _ _ i

/-- Left strand inclusion $\mathrm{TL}_n(\delta) \to \mathrm{TL}_{n+1}(\delta)$ sending
$e_i \mapsto e_{i+1}$. -/
noncomputable def tlLeftIncl {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ) :
    TemperleyLieb ℂ δ n →⋆ₐ[ℂ] TemperleyLieb ℂ δ (n + 1) :=
  tlEmbed n 1 (n + 1) le_rfl

/-- Generator evaluation of `tlLeftIncl`. -/
@[simp] theorem tlLeftIncl_e {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ) (i : Fin (n - 1)) :
    tlLeftIncl (δ := δ) n (e δ i) = e δ ⟨i.1 + 1, by omega⟩ :=
  lift_e _ _ _ _ i

/-- Compatibility of `tlLeftIncl` with the right strand inclusion `strandIncl`. -/
theorem tlLeftIncl_strandIncl {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ)
    (x : TemperleyLieb ℂ δ (n + 1)) :
    tlLeftIncl (δ := δ) (n + 2) (strandIncl x) = strandIncl (tlLeftIncl (n + 1) x) :=
  DFunLike.congr_fun (TemperleyLieb.hom_ext
    (F := (tlLeftIncl (δ := δ) (n + 2)).toAlgHom.comp strandIncl)
    (G := strandIncl.comp (tlLeftIncl (n + 1)).toAlgHom) fun i ↦ by
      change tlLeftIncl (n + 2) (strandIncl (e δ i)) = strandIncl (tlLeftIncl (n + 1) (e δ i))
      rw [strandIncl_e, tlLeftIncl_e, tlLeftIncl_e, strandIncl_e]; rfl) x

/-- Any Markov trace on the Temperley–Lieb tower scales by $\delta$ under `tlLeftIncl`. -/
theorem isMarkovTrace_tlLeftIncl {δ : ℂ} [Fact (IsSelfAdjoint δ)] (hδ : δ ≠ 0)
    {tr : ∀ n : ℕ, TemperleyLieb ℂ δ n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ δ tr)
    (n : ℕ) (x : TemperleyLieb ℂ δ n) :
    tr (n + 1) (tlLeftIncl n x) = δ * tr n x := by
  let tr' : ∀ k, TemperleyLieb ℂ δ k →ₗ[ℂ] ℂ :=
    fun k ↦ δ⁻¹ • ((tr (k + 1)).comp (tlLeftIncl k).toAlgHom.toLinearMap)
  have htr' : IsMarkovTrace ℂ δ tr' := ⟨fun k ↦ by
      change δ⁻¹ * tr (k + 1) (tlLeftIncl k 1) = δ ^ k
      rw [map_one, htr.map_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ hδ, one_mul],
    fun k a b ↦ by
      change δ⁻¹ * tr (k + 1) (tlLeftIncl k (a * b)) = δ⁻¹ * tr (k + 1) (tlLeftIncl k (b * a))
      rw [map_mul (tlLeftIncl k), map_mul (tlLeftIncl k), htr.map_mul_comm],
    fun k a ↦ by
      change δ⁻¹ * tr (k + 3) (tlLeftIncl (k + 2) (strandIncl a)) =
        δ * (δ⁻¹ * tr (k + 2) (tlLeftIncl (k + 1) a))
      rw [tlLeftIncl_strandIncl, htr.map_strandIncl]; ring,
    fun k a ↦ by
      change δ⁻¹ * tr (k + 3) (tlLeftIncl (k + 2) (strandIncl a * e δ (Fin.last k))) =
        δ⁻¹ * tr (k + 2) (tlLeftIncl (k + 1) a)
      rw [map_mul (tlLeftIncl (k + 2)), tlLeftIncl_strandIncl, tlLeftIncl_e,
        show (⟨(Fin.last k : ℕ) + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) by ext; simp,
        htr.map_strandIncl_mul_e_last]⟩
  rw [← congrFun (congrArg (fun f ↦ f n) (htr'.unique htr)) x]
  change tr (n + 1) (tlLeftIncl n x) = δ * (δ⁻¹ * tr (n + 1) (tlLeftIncl n x))
  rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul]

private lemma tl_one_eq_algebraMap {δ : ℂ} (x : TemperleyLieb ℂ δ 1) :
    ∃ c : ℂ, x = algebraMap ℂ _ c := by
  induction x using TemperleyLieb.induction with
  | e i => exact Fin.elim0 i
  | algebraMap c => exact ⟨c, rfl⟩
  | add _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a + b, (map_add _ _ _).symm⟩
  | mul _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a * b, (map_mul _ _ _).symm⟩

private lemma strandIncl_strandIncl_comm_e_last {δ : ℂ} (k : ℕ)
    (w : TemperleyLieb ℂ δ (k + 1)) :
    strandIncl (strandIncl w) * e δ (Fin.last (k + 1)) =
      e δ (Fin.last (k + 1)) * strandIncl (strandIncl w) := by
  induction w using TemperleyLieb.induction with
  | e i =>
    rw [strandIncl_e, strandIncl_e]
    exact (commute_e (by dsimp only [Fin.val_castSucc, Fin.val_last]; omega)).eq
  | algebraMap c => rw [AlgHomClass.commutes, AlgHomClass.commutes]; exact Algebra.commutes c _
  | add _ _ ha hb => rw [map_add, map_add, add_mul, mul_add, ha, hb]
  | mul _ _ ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

private lemma tl_right_normal_form {δ : ℂ} :
    ∀ (n : ℕ) (b : TemperleyLieb ℂ δ (n + 2)),
      b ∈ ((strandIncl : TemperleyLieb ℂ δ (n + 1) →ₐ[ℂ]
            TemperleyLieb ℂ δ (n + 2)).range.toSubmodule ⊔
        Submodule.span ℂ { x : TemperleyLieb ℂ δ (n + 2) |
          ∃ u v : TemperleyLieb ℂ δ (n + 1),
            x = strandIncl u * e δ (Fin.last n) * strandIncl v }) := by
  let W (k : ℕ) : Submodule ℂ (TemperleyLieb ℂ δ (k + 2)) :=
    (strandIncl : TemperleyLieb ℂ δ (k + 1) →ₐ[ℂ] TemperleyLieb ℂ δ (k + 2)).range.toSubmodule ⊔
      Submodule.span ℂ { x | ∃ u v : TemperleyLieb ℂ δ (k + 1),
        x = strandIncl u * e δ (Fin.last k) * strandIncl v }
  have hbuild : ∀ (k : ℕ),
      (∀ y : TemperleyLieb ℂ δ (k + 1), ∃ u : TemperleyLieb ℂ δ (k + 1),
        e δ (Fin.last k) * strandIncl y * e δ (Fin.last k) = strandIncl u * e δ (Fin.last k)) →
      ∀ b, b ∈ W k := fun k hsand b ↦ by
    have hmul_left_strand : ∀ (u : TemperleyLieb ℂ δ (k + 1)) {y}, y ∈ W k →
        strandIncl u * y ∈ W k := fun u y hy ↦ by
      rcases Submodule.mem_sup.mp hy with ⟨y₁, ⟨v, rfl⟩, y₂, hy₂, rfl⟩
      rw [mul_add]; refine add_mem (Submodule.mem_sup_left ⟨u * v, map_mul _ _ _⟩) ?_
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
        (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact SMulMemClass.smul_mem c ha) hy₂
      rintro _ ⟨a, b, rfl⟩
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨u * a, b, by
        simp only [map_mul, mul_assoc]⟩)
    have hmul_left_mid : ∀ (a b : TemperleyLieb ℂ δ (k + 1)) {y}, y ∈ W k →
        strandIncl a * e δ (Fin.last k) * strandIncl b * y ∈ W k := fun a b y hy ↦ by
      rcases Submodule.mem_sup.mp hy with ⟨y₁, ⟨v, rfl⟩, y₂, hy₂, rfl⟩
      rw [mul_add]; refine add_mem (Submodule.mem_sup_right
        (Submodule.subset_span ⟨a, b * v, by rw [map_mul, mul_assoc]; rfl⟩)) ?_
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
        (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact SMulMemClass.smul_mem c ha) hy₂
      rintro _ ⟨c, d, rfl⟩; obtain ⟨q, hq⟩ := hsand (b * c)
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨a * q, d, ?_⟩)
      calc strandIncl a * e δ (Fin.last k) * strandIncl b *
            (strandIncl c * e δ (Fin.last k) * strandIncl d)
          = strandIncl a * (e δ (Fin.last k) * strandIncl (b * c) * e δ (Fin.last k)) *
              strandIncl d := by rw [map_mul]; simp only [mul_assoc]
        _ = strandIncl (a * q) * e δ (Fin.last k) * strandIncl d := by
              rw [hq, map_mul]; simp only [mul_assoc]
    have hmul : ∀ x ∈ W k, ∀ y ∈ W k, x * y ∈ W k := fun x hx y hy ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨x₁, ⟨u, rfl⟩, x₂, hx₂, rfl⟩
      rw [add_mul]; refine add_mem (hmul_left_strand u hy) ?_
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
        (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact SMulMemClass.smul_mem c ha) hx₂
      rintro _ ⟨a, b, rfl⟩; exact hmul_left_mid a b hy
    induction b using TemperleyLieb.induction with
    | e i =>
      by_cases hi : i.1 < k
      · exact Submodule.mem_sup_left ⟨e δ ⟨i.1, by omega⟩, by
          change strandIncl (e δ ⟨i.1, by omega⟩) = e δ i; rw [strandIncl_e]; rfl⟩
      · rw [show i = Fin.last k by ext; dsimp; omega]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨1, 1, by simp⟩)
    | algebraMap c =>
      exact Submodule.mem_sup_left ⟨algebraMap ℂ _ c, by
        change strandIncl (algebraMap ℂ _ c) = _; exact AlgHomClass.commutes _ _⟩
    | add _ _ ha hb => exact add_mem ha hb
    | mul _ _ ha hb => exact hmul _ ha _ hb
  intro n; change ∀ b, b ∈ W n
  induction n with
  | zero =>
    exact hbuild 0 fun y ↦ by
      obtain ⟨c, rfl⟩ := tl_one_eq_algebraMap y; refine ⟨δ • algebraMap ℂ _ c, ?_⟩
      rw [AlgHomClass.commutes, map_smul, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, smul_mul_assoc, mul_one, e_mul_self, smul_mul_assoc, smul_mul_assoc,
        one_mul, smul_comm]
  | succ k ih =>
    exact hbuild (k + 1) fun y ↦ by
      rcases Submodule.mem_sup.mp (ih y) with ⟨y₁, ⟨w, rfl⟩, y₂, hy₂, rfl⟩
      have h1 : e δ (Fin.last (k + 1)) * strandIncl (strandIncl w) * e δ (Fin.last (k + 1)) =
          strandIncl (δ • strandIncl w) * e δ (Fin.last (k + 1)) := by
        rw [← strandIncl_strandIncl_comm_e_last k w, mul_assoc, e_mul_self, map_smul,
          smul_mul_assoc, mul_smul_comm]
      have h2 : ∃ u : TemperleyLieb ℂ δ (k + 2),
          e δ (Fin.last (k + 1)) * strandIncl y₂ * e δ (Fin.last (k + 1)) =
            strandIncl u * e δ (Fin.last (k + 1)) := by
        refine Submodule.span_induction ?_ ⟨0, by simp⟩
          (fun _ _ _ _ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨u₁ + u₂, by
            rw [map_add, map_add, mul_add, add_mul, add_mul, h₁, h₂]⟩)
          (fun c _ _ ⟨u, hu⟩ ↦ ⟨c • u, by
            rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hu]⟩) hy₂
        rintro _ ⟨u, v, rfl⟩; refine ⟨strandIncl (u * v), ?_⟩
        have hadj : e (R := ℂ) (n := k + 3) δ (Fin.last (k + 1)) *
            e (R := ℂ) (n := k + 3) δ (Fin.last k).castSucc *
            e (R := ℂ) (n := k + 3) δ (Fin.last (k + 1)) =
            e (R := ℂ) (n := k + 3) δ (Fin.last (k + 1)) :=
          e_mul_e_mul_e (by right; rfl)
        calc e δ (Fin.last (k + 1)) * strandIncl (strandIncl u * e δ (Fin.last k) * strandIncl v) *
              e δ (Fin.last (k + 1))
            = (e δ (Fin.last (k + 1)) * strandIncl (strandIncl u)) * e δ (Fin.last k).castSucc *
                (strandIncl (strandIncl v) * e δ (Fin.last (k + 1))) := by
              rw [map_mul, map_mul, strandIncl_e]; simp only [mul_assoc]
          _ = strandIncl (strandIncl u) *
                (e δ (Fin.last (k + 1)) * e δ (Fin.last k).castSucc * e δ (Fin.last (k + 1))) *
                strandIncl (strandIncl v) := by
              rw [← strandIncl_strandIncl_comm_e_last k u, strandIncl_strandIncl_comm_e_last k v]
              simp only [mul_assoc]
          _ = strandIncl (strandIncl u) * (e δ (Fin.last (k + 1)) * strandIncl (strandIncl v)) := by
              rw [hadj, mul_assoc]
          _ = strandIncl (strandIncl (u * v)) * e δ (Fin.last (k + 1)) := by
              rw [← strandIncl_strandIncl_comm_e_last k v, ← mul_assoc, map_mul, map_mul]
      obtain ⟨u₂, hu₂⟩ := h2
      refine ⟨δ • strandIncl w + u₂, ?_⟩
      change e δ (Fin.last (k + 1)) * strandIncl (strandIncl w + y₂) * e δ (Fin.last (k + 1)) = _
      rw [map_add, map_add, mul_add, add_mul, add_mul, h1, hu₂]

private lemma tl_right_sandwich {δ : ℂ} (k : ℕ) (y : TemperleyLieb ℂ δ (k + 2)) :
    ∃ u : TemperleyLieb ℂ δ (k + 1),
      e δ (Fin.last (k + 1)) * strandIncl y * e δ (Fin.last (k + 1)) =
        strandIncl (strandIncl u) * e δ (Fin.last (k + 1)) := by
  rcases Submodule.mem_sup.mp (tl_right_normal_form k y) with ⟨y₁, ⟨w, rfl⟩, y₂, hy₂, rfl⟩
  have h1 : e δ (Fin.last (k + 1)) * strandIncl (strandIncl w) * e δ (Fin.last (k + 1)) =
      strandIncl (strandIncl (δ • w)) * e δ (Fin.last (k + 1)) := by
    rw [← strandIncl_strandIncl_comm_e_last k w, mul_assoc, e_mul_self, map_smul, map_smul,
      smul_mul_assoc, mul_smul_comm]
  have h2 : ∃ u : TemperleyLieb ℂ δ (k + 1),
      e δ (Fin.last (k + 1)) * strandIncl y₂ * e δ (Fin.last (k + 1)) =
        strandIncl (strandIncl u) * e δ (Fin.last (k + 1)) := by
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨u₁ + u₂, by
        rw [map_add, map_add, map_add, mul_add, add_mul, add_mul, h₁, h₂]⟩)
      (fun c _ _ ⟨u, hu⟩ ↦ ⟨c • u, by
        rw [map_smul, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hu]⟩) hy₂
    rintro _ ⟨u, v, rfl⟩; refine ⟨u * v, ?_⟩
    have hadj : e (R := ℂ) (n := k + 3) δ (Fin.last (k + 1)) *
        e (R := ℂ) (n := k + 3) δ (Fin.last k).castSucc *
        e (R := ℂ) (n := k + 3) δ (Fin.last (k + 1)) =
        e (R := ℂ) (n := k + 3) δ (Fin.last (k + 1)) :=
      e_mul_e_mul_e (by right; rfl)
    calc e δ (Fin.last (k + 1)) * strandIncl (strandIncl u * e δ (Fin.last k) * strandIncl v) *
          e δ (Fin.last (k + 1))
        = (e δ (Fin.last (k + 1)) * strandIncl (strandIncl u)) * e δ (Fin.last k).castSucc *
            (strandIncl (strandIncl v) * e δ (Fin.last (k + 1))) := by
          rw [map_mul, map_mul, strandIncl_e]; simp only [mul_assoc]
      _ = strandIncl (strandIncl u) *
            (e δ (Fin.last (k + 1)) * e δ (Fin.last k).castSucc * e δ (Fin.last (k + 1))) *
            strandIncl (strandIncl v) := by
          rw [← strandIncl_strandIncl_comm_e_last k u, strandIncl_strandIncl_comm_e_last k v]
          simp only [mul_assoc]
      _ = strandIncl (strandIncl u) * (e δ (Fin.last (k + 1)) * strandIncl (strandIncl v)) := by
          rw [hadj, mul_assoc]
      _ = strandIncl (strandIncl (u * v)) * e δ (Fin.last (k + 1)) := by
          rw [← strandIncl_strandIncl_comm_e_last k v, ← mul_assoc, map_mul, map_mul]
  obtain ⟨u₂, hu₂⟩ := h2
  refine ⟨δ • w + u₂, ?_⟩
  change e δ (Fin.last (k + 1)) * strandIncl (strandIncl w + y₂) * e δ (Fin.last (k + 1)) = _
  rw [map_add, map_add, map_add, mul_add, add_mul, add_mul, h1, hu₂]

private noncomputable def tlRev {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ) :
    TemperleyLieb ℂ δ n →⋆ₐ[ℂ] TemperleyLieb ℂ δ n :=
  let φ := TemperleyLieb.lift (fun i : Fin (n - 1) ↦ e δ ⟨n - 2 - i.1, by omega⟩)
    (fun _ ↦ e_mul_self _) (fun hij ↦ e_mul_e_mul_e (by dsimp only; omega))
    (fun hij ↦ (commute_e (by dsimp only; omega)).eq)
  { φ with
    map_star' := map_star_iff.mpr fun i ↦ by
      change star (φ (e δ i)) = φ (e δ i)
      rw [show φ (e δ i) = e δ ⟨n - 2 - i.1, by omega⟩ from lift_e _ _ _ _ i]
      exact star_e _ }

private lemma tlRev_e {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ) (i : Fin (n - 1)) :
    tlRev (δ := δ) n (e δ i) = e δ ⟨n - 2 - i.1, by omega⟩ := lift_e _ _ _ _ i

private lemma tlRev_invol {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ) (x : TemperleyLieb ℂ δ n) :
    tlRev (δ := δ) n (tlRev n x) = x :=
  DFunLike.congr_fun (TemperleyLieb.hom_ext
    (F := (tlRev (δ := δ) n).toAlgHom.comp (tlRev n).toAlgHom) (G := AlgHom.id ℂ _) fun i ↦ by
      change tlRev n (tlRev n (e δ i)) = e δ i
      rw [tlRev_e, tlRev_e]; congr 1; ext; dsimp; omega) x

private lemma tlRev_strandIncl {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ)
    (x : TemperleyLieb ℂ δ (n + 1)) :
    tlRev (δ := δ) (n + 2) (strandIncl x) = tlLeftIncl (n + 1) (tlRev (n + 1) x) :=
  DFunLike.congr_fun (TemperleyLieb.hom_ext
    (F := (tlRev (δ := δ) (n + 2)).toAlgHom.comp strandIncl)
    (G := (tlLeftIncl (n + 1)).toAlgHom.comp (tlRev (n + 1)).toAlgHom) fun i ↦ by
      change tlRev (n + 2) (strandIncl (e δ i)) = tlLeftIncl (n + 1) (tlRev (n + 1) (e δ i))
      rw [strandIncl_e, tlRev_e, tlRev_e, tlLeftIncl_e]; congr 1; ext; dsimp; omega) x

/-- **Left-sandwich reduction in the Temperley–Lieb algebra**: compressing any element of
`tlLeftIncl (k + 2)` by the leftmost generator $e_0$ produces a multiple of $e_0$ by an element
of the double left inclusion. -/
theorem tl_left_sandwich {δ : ℂ} [Fact (IsSelfAdjoint δ)] (k : ℕ)
    (y : TemperleyLieb ℂ δ (k + 2)) :
    ∃ u : TemperleyLieb ℂ δ (k + 1),
      e δ ⟨0, by omega⟩ * tlLeftIncl (k + 2) y * e δ ⟨0, by omega⟩ =
        tlLeftIncl (k + 2) (tlLeftIncl (k + 1) u) * e δ ⟨0, by omega⟩ := by
  obtain ⟨u, hu⟩ := tl_right_sandwich k (tlRev (k + 2) y)
  refine ⟨tlRev (k + 1) u, ?_⟩
  have hrev := congrArg (tlRev (k + 3)) hu
  have he0 : tlRev (δ := δ) (k + 3) (e δ (Fin.last (k + 1))) = e δ ⟨0, by omega⟩ := by
    rw [tlRev_e]; congr 1; ext; simp
  simp only [map_mul, he0, tlRev_strandIncl, tlRev_invol] at hrev
  exact hrev

/-- **Left Markov trace identity**: for every Markov trace on the Temperley–Lieb tower,
multiplying `tlLeftIncl (n + 1) b` by the leftmost generator $e_0$ reproduces the trace of $b$. -/
theorem isMarkovTrace_tlLeftIncl_mul_e_zero {δ : ℂ} [Fact (IsSelfAdjoint δ)]
    {tr : ∀ n : ℕ, TemperleyLieb ℂ δ n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ δ tr) :
    ∀ (n : ℕ) (b : TemperleyLieb ℂ δ (n + 1)),
      tr (n + 2) (tlLeftIncl (n + 1) b * e δ ⟨0, by omega⟩) = tr (n + 1) b
  | 0, b => by
    obtain ⟨c, rfl⟩ := tl_one_eq_algebraMap b
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc, map_smul, map_smul,
      show (1 : TemperleyLieb ℂ δ 2) = strandIncl (1 : TemperleyLieb ℂ δ 1) from
        (map_one strandIncl).symm,
      show (⟨0, by omega⟩ : Fin 1) = Fin.last 0 from rfl, htr.map_strandIncl_mul_e_last]
  | k + 1, b => by
    have ih := isMarkovTrace_tlLeftIncl_mul_e_zero htr k
    rcases Submodule.mem_sup.mp (tl_right_normal_form k b) with ⟨y₁, ⟨u, rfl⟩, y₂, hy₂, rfl⟩
    have h1 : tr (k + 3) (tlLeftIncl (k + 2) (strandIncl u) * e δ ⟨0, by omega⟩) =
        tr (k + 2) (strandIncl u) := by
      have he0 : e δ (⟨0, by omega⟩ : Fin (k + 2)) =
          strandIncl (e δ (⟨0, by omega⟩ : Fin (k + 1))) := by rw [strandIncl_e]; rfl
      rw [tlLeftIncl_strandIncl, he0, ← map_mul, htr.map_strandIncl, ih u, htr.map_strandIncl]
    have h2 : tr (k + 3) (tlLeftIncl (k + 2) y₂ * e δ ⟨0, by omega⟩) = tr (k + 2) y₂ := by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, add_mul, map_add, map_add, ha, hb])
        (fun c _ _ ha ↦ by rw [map_smul, smul_mul_assoc, map_smul, map_smul, ha]) hy₂
      rintro _ ⟨u, v, rfl⟩
      cases k with
      | zero =>
        obtain ⟨c₁, rfl⟩ := tl_one_eq_algebraMap u
        obtain ⟨c₂, rfl⟩ := tl_one_eq_algebraMap v
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, tlLeftIncl_e]
        congr 1
        rw [htr.map_mul_comm,
          show e δ (⟨0, by omega⟩ : Fin 2) = strandIncl (e δ (⟨0, by omega⟩ : Fin 1)) by
            rw [strandIncl_e]; rfl,
          show (⟨(Fin.last 0 : ℕ) + 1, by omega⟩ : Fin 2) = Fin.last 1 by ext; simp,
          htr.map_strandIncl_mul_e_last]
        rfl
      | succ j =>
        have he0 : e δ (⟨0, by omega⟩ : Fin (j + 3)) =
            strandIncl (e δ (⟨0, by omega⟩ : Fin (j + 2))) := by rw [strandIncl_e]; rfl
        have hlast : (⟨(Fin.last (j + 1) : ℕ) + 1, by omega⟩ : Fin (j + 3)) = Fin.last (j + 2) := by
          ext; simp
        calc tr (j + 4) (tlLeftIncl (j + 3) (strandIncl u * e δ (Fin.last (j + 1)) * strandIncl v) *
              e δ ⟨0, by omega⟩)
            = tr (j + 4) ((strandIncl (tlLeftIncl (j + 2) u) * e δ (Fin.last (j + 2))) *
                strandIncl (tlLeftIncl (j + 2) v * e δ ⟨0, by omega⟩)) := by
              rw [map_mul (tlLeftIncl (j + 3)), map_mul (tlLeftIncl (j + 3)), tlLeftIncl_strandIncl,
                tlLeftIncl_strandIncl, tlLeftIncl_e, hlast, he0, map_mul strandIncl, mul_assoc]
          _ = tr (j + 4) (strandIncl (tlLeftIncl (j + 2) v * e δ ⟨0, by omega⟩ *
                tlLeftIncl (j + 2) u) * e δ (Fin.last (j + 2))) := by
              rw [htr.map_mul_comm, ← mul_assoc, ← map_mul strandIncl]
          _ = tr (j + 3) (tlLeftIncl (j + 2) v * e δ ⟨0, by omega⟩ * tlLeftIncl (j + 2) u) :=
              htr.map_strandIncl_mul_e_last (j + 2) _
          _ = tr (j + 3) (tlLeftIncl (j + 2) (u * v) * e δ ⟨0, by omega⟩) := by
              rw [htr.map_mul_comm, ← mul_assoc, ← map_mul (tlLeftIncl (j + 2))]
          _ = tr (j + 2) (u * v) := ih (u * v)
          _ = tr (j + 2) (v * u) := htr.map_mul_comm _ _ _
          _ = tr (j + 3) (strandIncl (v * u) * e δ (Fin.last (j + 1))) :=
              (htr.map_strandIncl_mul_e_last (j + 1) _).symm
          _ = tr (j + 3) (strandIncl u * e δ (Fin.last (j + 1)) * strandIncl v) := by
              rw [map_mul strandIncl, mul_assoc, htr.map_mul_comm]
    change tr (k + 3) (tlLeftIncl (k + 2) (strandIncl u + y₂) * e δ ⟨0, by omega⟩) =
      tr (k + 2) (strandIncl u + y₂)
    rw [map_add, add_mul, map_add, map_add, h1, h2]

/-! ### Section 3: Bounded Discrete Harmonic Functions on $A_{m-1}$ -/

/-- Any uniformly bounded real-valued function on the $A_{m-1}$ Bratteli diagram ($m \ge 4$) that
is harmonic with respect to the Perron–Frobenius transition kernel for $n \ge m$ is constant on
each parity class at level $n \ge m$. -/
theorem harmonic_real_const_on_parity {m : ℕ} (hm4 : 4 ≤ m) (f : ℕ → Fin (m - 1) → ℝ)
    {B : ℝ} (hB : ∀ n r, |f n r| ≤ B) (hharm : ∀ n ≥ m, ∀ r : Fin (m - 1), (r : ℕ) % 2 = n % 2 →
      f n r = (pathLoopParam m * pathVertexWeight m r)⁻¹ *
        ∑ s : Fin (m - 1) with IsPathAdj r s, pathVertexWeight m s * f (n + 1) s) :
    ∀ n ≥ m, ∀ r₁ r₂ : Fin (m - 1), (r₁ : ℕ) % 2 = n % 2 → (r₂ : ℕ) % 2 = n % 2 →
      f n r₁ = f n r₂ := by
  have hm : 3 ≤ m := by omega
  have : Nonempty (Fin (m - 1)) := ⟨⟨0, by omega⟩⟩
  let p : Fin (m - 1) → Fin (m - 1) → ℝ := fun r s ↦
    if IsPathAdj r s then pathVertexWeight m s / (pathLoopParam m * pathVertexWeight m r) else 0
  have hp_nn : ∀ r s, 0 ≤ p r s := fun r s ↦ by
    dsimp only [p]; split_ifs
    · exact div_nonneg (pathVertexWeight_pos _).le (mul_pos (pathLoopParam_pos hm)
        (pathVertexWeight_pos _)).le
    · exact le_rfl
  have hp_sum : ∀ r, ∑ s : Fin (m - 1), p r s = 1 := fun r ↦ by
    dsimp only [p]; rw [← Finset.sum_filter, ← Finset.sum_div, sum_pathVertexWeight_adj hm r,
      div_self (mul_pos (pathLoopParam_pos hm) (pathVertexWeight_pos _)).ne']
  have havg : ∀ n ≥ m, ∀ r : Fin (m - 1), (r : ℕ) % 2 = n % 2 →
      f n r = ∑ s, p r s * f (n + 1) s := fun n hn r hr ↦ by
    rw [hharm n hn r hr, Finset.mul_sum]; dsimp only [p]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
  set ε := Finset.univ.inf' Finset.univ_nonempty (pathVertexWeight m) /
    (pathLoopParam m * Finset.univ.sup' Finset.univ_nonempty (pathVertexWeight m))
  have hε_pos : 0 < ε := div_pos ((Finset.lt_inf'_iff _).mpr fun r _ ↦ pathVertexWeight_pos r)
    (mul_pos (pathLoopParam_pos hm) (lt_of_lt_of_le (pathVertexWeight_pos ⟨0, by omega⟩)
      (Finset.le_sup' (pathVertexWeight m) (Finset.mem_univ _))))
  have hε_le : ∀ r s, IsPathAdj r s → ε ≤ p r s := fun r s hadj ↦ by
    dsimp only [p]; rw [ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
    exact div_le_div₀ (pathVertexWeight_pos _).le (Finset.inf'_le (pathVertexWeight m)
      (Finset.mem_univ s)) (mul_pos (pathLoopParam_pos hm) (pathVertexWeight_pos r))
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (pathVertexWeight m) (Finset.mem_univ r))
        (pathLoopParam_pos hm).le)
  have hε_le1 : ε ≤ 1 := le_trans (hε_le ⟨1, by omega⟩ ⟨0, by omega⟩ (Or.inr rfl))
    (hp_sum ⟨1, by omega⟩ ▸ Finset.single_le_sum (fun s _ ↦ hp_nn _ s) (Finset.mem_univ _))
  let S : ℕ → Finset (Fin (m - 1)) := fun k ↦ Finset.univ.filter fun r ↦ (r : ℕ) % 2 = k % 2
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦
    ⟨⟨k % 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let M : ℕ → ℝ := fun k ↦ (S k).sup' (hS_ne k) (f k)
  let L : ℕ → ℝ := fun k ↦ (S k).inf' (hS_ne k) (f k)
  have hadj_S : ∀ {k r s}, r ∈ S k → IsPathAdj r s → s ∈ S (k + 1) := fun hr hadj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hr).2; rw [isPathAdj_iff] at hadj; omega⟩
  have hM_mono : ∀ k ≥ m, ∀ d, M k ≤ M (k + d) := fun k hk d ↦ by
    induction d with | zero => simp | succ d ih =>
      refine le_trans ih (Finset.sup'_le _ _ fun r hr ↦ ?_)
      rw [havg (k + d) (by omega) r (Finset.mem_filter.mp hr).2, ← one_mul (M (k + (d + 1))),
        ← hp_sum r, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_; by_cases hadj : IsPathAdj r s
      · exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f _) (hadj_S hr hadj)) (hp_nn r s)
      · dsimp only [p]; rw [ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]; simp
  have hL_anti : ∀ k ≥ m, ∀ d, L (k + d) ≤ L k := fun k hk d ↦ by
    induction d with | zero => simp | succ d ih =>
      refine le_trans (Finset.le_inf' _ _ fun r hr ↦ ?_) ih
      rw [havg (k + d) (by omega) r (Finset.mem_filter.mp hr).2, ← one_mul (L (k + (d + 1))),
        ← hp_sum r, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_; by_cases hadj : IsPathAdj r s
      · exact mul_le_mul_of_nonneg_left (Finset.inf'_le (f _) (hadj_S hr hadj)) (hp_nn r s)
      · dsimp only [p]; rw [ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]; simp
  have hdrop : ∀ (d k : ℕ), m ≤ k → ∀ r ∈ S k, ∀ s₀ ∈ S (k + d),
      (r : ℤ) - (s₀ : ℤ) ≤ d ∧ (s₀ : ℤ) - (r : ℤ) ≤ d →
        ε ^ d * (M (k + d) - f (k + d) s₀) ≤ M (k + d) - f k r := by
    intro d; induction d with
    | zero => intro k _ r _ s₀ _ hd; have : r = s₀ := Fin.ext (by omega); subst this; simp
    | succ d ih =>
      intro k hk r hr s₀ hs₀ hd
      have hrp := (Finset.mem_filter.mp hr).2; have hs0p := (Finset.mem_filter.mp hs₀).2
      obtain ⟨s, hadj, hsd⟩ : ∃ s : Fin (m - 1), IsPathAdj r s ∧
          ((s : ℤ) - (s₀ : ℤ) ≤ d ∧ (s₀ : ℤ) - (s : ℤ) ≤ d) := by
        by_cases hlt : (r : ℕ) < (s₀ : ℕ)
        · exact ⟨⟨r.1 + 1, by omega⟩, Or.inl rfl, by dsimp; omega⟩
        · by_cases hr0 : (r : ℕ) = 0
          · exact ⟨⟨1, by omega⟩, Or.inl (by dsimp; omega), by dsimp; omega⟩
          · exact ⟨⟨r.1 - 1, by omega⟩, Or.inr (by dsimp; omega), by dsimp; omega⟩
      have hkd : k + 1 + d = k + (d + 1) := by omega
      have hih := ih (k + 1) (by omega) s (hadj_S hr hadj) s₀ (hkd ▸ hs₀) hsd; rw [hkd] at hih
      have hsub_nn : ∀ t, IsPathAdj r t → 0 ≤ M (k + (d + 1)) - f (k + 1) t := fun t ht ↦
        sub_nonneg.mpr <| le_trans (Finset.le_sup' (f _) (hadj_S hr ht))
          (hkd ▸ hM_mono _ (by omega) d)
      calc ε ^ (d + 1) * (M (k + (d + 1)) - f (k + (d + 1)) s₀)
          = ε * (ε ^ d * (M (k + (d + 1)) - f (k + (d + 1)) s₀)) := by ring
        _ ≤ p r s * (M (k + (d + 1)) - f (k + 1) s) := le_trans (mul_le_mul_of_nonneg_left hih
            hε_pos.le) (mul_le_mul_of_nonneg_right (hε_le r s hadj) (hsub_nn s hadj))
        _ ≤ ∑ t, p r t * (M (k + (d + 1)) - f (k + 1) t) := Finset.single_le_sum (fun t _ ↦ by
            by_cases ht : IsPathAdj r t; · exact mul_nonneg (hp_nn r t) (hsub_nn t ht)
            · dsimp only [p]; rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]; simp)
              (Finset.mem_univ s)
        _ = M (k + (d + 1)) - f k r := by
            rw [havg k hk r hrp]
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum r, one_mul]
  have h1m_nn : 0 ≤ 1 - ε ^ m := by linarith [pow_le_one₀ hε_pos.le hε_le1 (n := m)]
  have hpow_le : ∀ k ≥ m, ∀ j : ℕ, M k - L k ≤ (1 - ε ^ m) ^ j * (2 * B) := fun k hk j ↦ by
    induction j generalizing k with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [Finset.sup'_le (hS_ne k) (f := f k) fun r _ ↦ (abs_le.mp (hB k r)).2,
        Finset.le_inf' (hS_ne k) (f := f k) fun r _ ↦ (abs_le.mp (hB k r)).1]
    | succ j ih =>
      obtain ⟨r, hr, hMr⟩ := Finset.exists_mem_eq_sup' (hS_ne k) (f k)
      obtain ⟨s₀, hs₀, hLs₀⟩ := Finset.exists_mem_eq_inf' (hS_ne (k + m)) (f (k + m))
      have hstep := hdrop m k hk r hr s₀ hs₀ (by omega); rw [← hMr, ← hLs₀] at hstep
      have hcon : M k - L k ≤ (1 - ε ^ m) * (M (k + m) - L (k + m)) := by linarith [hL_anti k hk m]
      calc M k - L k ≤ (1 - ε ^ m) * ((1 - ε ^ m) ^ j * (2 * B)) :=
            le_trans hcon (mul_le_mul_of_nonneg_left (ih (k + m) (by omega)) h1m_nn)
        _ = (1 - ε ^ m) ^ (j + 1) * (2 * B) := by ring
  intro n hn r₁ r₂ hr₁ hr₂
  have hlim : Filter.Tendsto (fun j : ℕ ↦ (1 - ε ^ m) ^ j * (2 * B)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1m_nn
      (by linarith [pow_pos hε_pos m])).mul_const (2 * B)
  have hML_le : M n - L n ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall (hpow_le n hn))
  have hr₁_m : r₁ ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩
  have hr₂_m : r₂ ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂⟩
  linarith [Finset.inf'_le (f n) hr₁_m, Finset.le_sup' (f n) hr₁_m,
    Finset.inf'_le (f n) hr₂_m, Finset.le_sup' (f n) hr₂_m]

end PaperLib.VonNeumannAlgebra
