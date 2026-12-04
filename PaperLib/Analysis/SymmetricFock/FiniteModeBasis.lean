/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Mode Bosonic Occupation Basis, Mode Hopping, and $\mathrm{d}\Gamma$ Lie Algebra

Develops the Lie algebra homomorphism property of sector-wise differential second quantization
`SymmetricFock.dGammaSector` on an arbitrary complex inner product space, together with the
finite-mode occupation-number basis `SymmetricFock.fockOrthonormalBasis` of
`SymmetricFock.SymSector` associated to an orthonormal basis `b : OrthonormalBasis ι ℂ H`,
mode-hopping and mode-number operators `SymmetricFock.modeHop` and `SymmetricFock.modeNumber`, the
second-quantized matrix expansion of `dGammaSector`, and diagonal unitary action on occupation
states.

## Main declarations

* `SymmetricFock.TensorPow.derivPow_lie`, `SymmetricFock.dGammaSector_lie`
* `SymmetricFock.OccupationConfig`, `SymmetricFock.OccupationConfig.zero`,
  `SymmetricFock.OccupationConfig.inc`, `SymmetricFock.OccupationConfig.dec`
* `SymmetricFock.fockBasisVec`, `SymmetricFock.createSector_fockBasisVec`,
  `SymmetricFock.annihilSector_fockBasisVec_of_eq_zero`,
  `SymmetricFock.annihilSector_fockBasisVec_of_pos`, `SymmetricFock.orthonormal_fockBasisVec`,
  `SymmetricFock.span_range_fockBasisVec`, `SymmetricFock.fockOrthonormalBasis`,
  `SymmetricFock.finiteDimensional_symSector_of_basis`,
  `SymmetricFock.finiteDimensional_symSector`, `SymmetricFock.finrank_symSector_eq_card`
* `SymmetricFock.modeHop`, `SymmetricFock.modeNumber`, `SymmetricFock.modeNumber_fockBasisVec`,
  `SymmetricFock.modeHop_fockBasisVec_of_eq_zero`, `SymmetricFock.modeHop_fockBasisVec_of_pos`,
  `SymmetricFock.modeHop_adjoint`, `SymmetricFock.isSelfAdjoint_modeNumber`,
  `SymmetricFock.modeHop_commutator`, `SymmetricFock.dGammaSector_eq_sum_modeHop`,
  `SymmetricFock.symEquiv_fockBasisVec_of_diag`
-/

public section

noncomputable section

open Complex Set Submodule
open scoped ComplexConjugate InnerProductSpace TensorProduct

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u v

/-! ### 1. Differential Second Quantization Lie Homomorphism -/

section LieBracket

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma ext_tensorPow_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {m : ℕ} {S T : TensorPow H (m + 1) →L[ℂ] F}
    (h : ∀ (v : H) (ψ : TensorPow H m),
      S (TensorPow.succIncl m (v ⊗ₜ[ℂ] ψ)) = T (TensorPow.succIncl m (v ⊗ₜ[ℂ] ψ))) :
    S = T := by
  refine ContinuousLinearMap.ext fun z ↦
    (TensorPow.denseRange_succIncl (H := H) m).induction_on z
      (isClosed_eq S.continuous T.continuous) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul v ψ => exact h v ψ
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Leibniz tensor derivation `TensorPow.derivPow` preserves operator commutators on every
$n$-particle tensor power `TensorPow H n`. -/
theorem TensorPow.derivPow_lie (n : ℕ) (A B : H →L[ℂ] H) :
    TensorPow.derivPow (A ∘L B - B ∘L A) n =
      TensorPow.derivPow A n ∘L TensorPow.derivPow B n -
        TensorPow.derivPow B n ∘L TensorPow.derivPow A n := by
  induction n with
  | zero => simp
  | succ m ih =>
    refine ext_tensorPow_succ fun v ψ ↦ ?_
    have hih := DFunLike.congr_fun ih ψ
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      TensorPow.derivPow_succ_tmul, map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      map_sub, hih]
    abel

/-- Sector-wise differential second quantization `dGammaSector n` is a Lie algebra homomorphism:
$\mathrm{d}\Gamma_n([A, B]) = [\mathrm{d}\Gamma_n(A), \mathrm{d}\Gamma_n(B)]$. -/
theorem dGammaSector_lie (n : ℕ) (A B : H →L[ℂ] H) :
    dGammaSector n (A ∘L B - B ∘L A) =
      dGammaSector n A ∘L dGammaSector n B - dGammaSector n B ∘L dGammaSector n A := by
  refine ContinuousLinearMap.ext fun ψ ↦ Subtype.ext ?_
  have h := DFunLike.congr_fun (TensorPow.derivPow_lie n A B) (ψ : TensorPow H n)
  simpa only [sub_apply, ContinuousLinearMap.comp_apply, Submodule.coe_sub,
    dGammaSector_def] using h

end LieBracket

/-! ### 2. Multi-Index Bosonic Occupation Configurations -/

/-- Multi-index occupation configuration of `N` indistinguishable bosons across a finite mode set
`ι`, represented as `{ m : ι → ℕ // ∑ i, m i = N }`. -/
@[expose] def OccupationConfig (ι : Type v) [Fintype ι] (N : ℕ) : Type v :=
  { m : ι → ℕ // ∑ i, m i = N }

section OccupationConfig

variable {ι : Type v} [Fintype ι]

/-- Extensionality for `OccupationConfig`: two occupation configurations coincide when they assign
the same occupation number to every mode. -/
@[ext] theorem OccupationConfig.ext {N : ℕ} {m₁ m₂ : OccupationConfig ι N}
    (h : ∀ i, m₁.1 i = m₂.1 i) : m₁ = m₂ := by
  exact Subtype.ext (funext h)

@[simp] theorem OccupationConfig.sum_val {N : ℕ} (m : OccupationConfig ι N) :
    ∑ i, m.1 i = N := by
  exact m.2

/-- Every single-mode occupation count in an `N`-particle configuration is at most `N`. -/
theorem OccupationConfig.val_le {N : ℕ} (m : OccupationConfig ι N) (i : ι) :
    m.1 i ≤ N :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans m.sum_val.le

/-- Finite-type instance on `OccupationConfig ι N`, constructed via bounded occupation functions
`ι → Fin (N + 1)`. -/
instance instFintypeOccupationConfig (N : ℕ) : Fintype (OccupationConfig ι N) := by
  classical
  refine Fintype.ofEquiv { m : ι → Fin (N + 1) // ∑ i, (m i : ℕ) = N }
    { toFun := fun f ↦ ⟨fun i ↦ (f.1 i : ℕ), f.2⟩
      invFun := fun m ↦ ⟨fun i ↦ ⟨m.1 i, Nat.lt_succ_of_le (m.val_le i)⟩, m.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun i ↦ Fin.ext rfl)
      right_inv := fun m ↦ Subtype.ext rfl }

/-- Decidable equality on `OccupationConfig ι N`. -/
instance instDecidableEqOccupationConfig (N : ℕ) :
    DecidableEq (OccupationConfig ι N) :=
  fun m₁ m₂ ↦ decidable_of_iff (∀ i, m₁.1 i = m₂.1 i)
    ⟨OccupationConfig.ext, fun h i ↦ congrArg (fun m : OccupationConfig ι N ↦ m.1 i) h⟩

/-- Vacuum occupation configuration in the `0`-particle sector with zero bosons in every mode. -/
def OccupationConfig.zero : OccupationConfig ι 0 := ⟨0, by simp⟩

@[simp] theorem OccupationConfig.zero_val (i : ι) :
    (OccupationConfig.zero : OccupationConfig ι 0).1 i = 0 := by rfl

/-- Uniqueness of the `0`-particle occupation configuration `OccupationConfig.zero`. -/
instance instUniqueOccupationConfigZero : Unique (OccupationConfig ι 0) where
  default := OccupationConfig.zero
  uniq m := by ext i; simpa using Finset.sum_eq_zero_iff.mp m.sum_val i (Finset.mem_univ i)

/-- Whenever `ι` is nonempty, `OccupationConfig ι N` is nonempty for every particle number `N`. -/
instance instNonemptyOccupationConfig [Nonempty ι] (N : ℕ) : Nonempty (OccupationConfig ι N) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨⟨fun i ↦ if i = i₀ then N else 0, by simp⟩⟩

private lemma OccupationConfig.exists_pos {N : ℕ} (m : OccupationConfig ι (N + 1)) :
    ∃ i : ι, 0 < m.1 i := by
  by_contra! h
  have h0 : ∑ i, m.1 i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
  exact Nat.succ_ne_zero N (m.sum_val.symm.trans h0)

/-- Increment the occupation count of mode `i` by `1`, passing from sector `N` to `N + 1`. -/
def OccupationConfig.inc [DecidableEq ι] {N : ℕ} (m : OccupationConfig ι N) (i : ι) :
    OccupationConfig ι (N + 1) :=
  ⟨Function.update m.1 i (m.1 i + 1), by
    have hsplit : m.1 i + ∑ j ∈ Finset.univ.erase i, m.1 j = N :=
      (Finset.add_sum_erase Finset.univ m.1 (Finset.mem_univ i)).trans m.sum_val
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.erase_eq]; omega⟩

@[simp] theorem OccupationConfig.inc_val [DecidableEq ι] {N : ℕ}
    (m : OccupationConfig ι N) (i j : ι) :
    (m.inc i).1 j = if j = i then m.1 i + 1 else m.1 j := by
  dsimp [OccupationConfig.inc]; by_cases h : j = i <;> simp [h]

/-- Decrement the occupation count of an occupied mode `i` (`0 < m.1 i`) by `1`, passing from
sector `N + 1` to `N`. -/
def OccupationConfig.dec [DecidableEq ι] {N : ℕ} (m : OccupationConfig ι (N + 1)) (i : ι)
    (hi : 0 < m.1 i) : OccupationConfig ι N :=
  ⟨Function.update m.1 i (m.1 i - 1), by
    have hsplit : m.1 i + ∑ j ∈ Finset.univ.erase i, m.1 j = N + 1 :=
      (Finset.add_sum_erase Finset.univ m.1 (Finset.mem_univ i)).trans m.sum_val
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.erase_eq]; omega⟩

@[simp] theorem OccupationConfig.dec_val [DecidableEq ι] {N : ℕ}
    (m : OccupationConfig ι (N + 1)) (i : ι) (hi : 0 < m.1 i) (j : ι) :
    (m.dec i hi).1 j = if j = i then m.1 i - 1 else m.1 j := by
  dsimp [OccupationConfig.dec]; by_cases h : j = i <;> simp [h]

@[simp] theorem OccupationConfig.inc_dec [DecidableEq ι] {N : ℕ}
    (m : OccupationConfig ι (N + 1)) (i : ι) (hi : 0 < m.1 i) :
    (m.dec i hi).inc i = m := by
  ext j; rcases eq_or_ne j i with rfl | h
  · simp; omega
  · simp [h]

@[simp] theorem OccupationConfig.dec_inc [DecidableEq ι] {N : ℕ}
    (m : OccupationConfig ι N) (i : ι) (hi : 0 < (m.inc i).1 i := by simp) :
    (m.inc i).dec i hi = m := by
  ext j; by_cases h : j = i <;> simp [h]

end OccupationConfig

/-! ### 3. Occupation Basis Vectors and Sector Orthonormal Basis -/

section OccupationBasis

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type v} [Fintype ι]

private def rawFockList (b : OrthonormalBasis ι ℂ H) : List ι → SymFock H
  | [] => vacuum
  | i :: l => sectorIncl (l.length + 1) (createSector l.length (b i) (rawFockList b l l.length))

private lemma rawFockList_perm (b : OrthonormalBasis ι ℂ H) {l₁ l₂ : List ι}
    (hp : l₁.Perm l₂) : rawFockList b l₁ = rawFockList b l₂ := by
  induction hp with
  | nil => rfl
  | cons x h ih => dsimp [rawFockList]; rw [h.length_eq, ih]
  | swap x y l =>
    dsimp [rawFockList]; rw [sectorIncl_apply_same, sectorIncl_apply_same]
    exact congrArg (sectorIncl (l.length + 2))
      (DFunLike.congr_fun (createSector_comm l.length (b y) (b x)) (rawFockList b l l.length))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def rawMultisetFock (b : OrthonormalBasis ι ℂ H) (s : Multiset ι) : SymFock H :=
  Quotient.liftOn s (rawFockList b) fun _ _ hp ↦ rawFockList_perm b hp

private lemma rawMultisetFock_zero (b : OrthonormalBasis ι ℂ H) : rawMultisetFock b 0 = vacuum :=
  rfl

private lemma rawMultisetFock_cons (b : OrthonormalBasis ι ℂ H) (i : ι) (s : Multiset ι) :
    rawMultisetFock b (i ::ₘ s) =
      sectorIncl (s.card + 1) (createSector s.card (b i) (rawMultisetFock b s s.card)) :=
  Quotient.inductionOn s fun _ ↦ rfl

private lemma rawMultisetFock_cons_apply (b : OrthonormalBasis ι ℂ H) (i : ι) (s : Multiset ι)
    {N : ℕ} (hs : s.card = N) :
    rawMultisetFock b (i ::ₘ s) (N + 1) = createSector N (b i) (rawMultisetFock b s N) := by
  subst hs; rw [rawMultisetFock_cons, sectorIncl_apply_same]

private def configMultiset (f : ι → ℕ) : Multiset ι := ∑ j : ι, Multiset.replicate (f j) j

private lemma card_configMultiset (f : ι → ℕ) : (configMultiset f).card = ∑ j : ι, f j := by
  simp [configMultiset, Multiset.card_sum]

private lemma configMultiset_zero : configMultiset (0 : ι → ℕ) = 0 := by simp [configMultiset]

private lemma configMultiset_inc [DecidableEq ι] {N : ℕ} (m : OccupationConfig ι N) (i : ι) :
    configMultiset (m.inc i).1 = i ::ₘ configMultiset m.1 := by
  dsimp [configMultiset]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ Multiset.replicate (m.1 j) j) (Finset.mem_univ i)]
  have herase : ∑ j ∈ Finset.univ.erase i, Multiset.replicate ((m.inc i).1 j) j =
      ∑ j ∈ Finset.univ.erase i, Multiset.replicate (m.1 j) j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [herase]
  simp [Multiset.replicate_succ, Multiset.cons_add]

private def occNormFactor (f : ι → ℕ) : ℝ :=
  ∏ j : ι, Real.sqrt ((f j).factorial : ℝ)

private lemma occNormFactor_pos (f : ι → ℕ) : 0 < occNormFactor f :=
  Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (f j).factorial_pos)

private lemma occNormFactor_zero : occNormFactor (0 : ι → ℕ) = 1 := by
  simp [occNormFactor]

private lemma occNormFactor_inc [DecidableEq ι] {N : ℕ} (m : OccupationConfig ι N) (i : ι) :
    occNormFactor (m.inc i).1 = Real.sqrt (m.1 i + 1 : ℝ) * occNormFactor m.1 := by
  dsimp [occNormFactor]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ Real.sqrt ((m.1 j).factorial : ℝ))
      (Finset.mem_univ i)]
  have herase : ∏ j ∈ Finset.univ.erase i, Real.sqrt (((m.inc i).1 j).factorial : ℝ) =
      ∏ j ∈ Finset.univ.erase i, Real.sqrt ((m.1 j).factorial : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [herase]
  simp only [OccupationConfig.inc_val, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  rw [Real.sqrt_mul (by positivity), mul_assoc]

/-- Normalized bosonic occupation basis vector
$|m\rangle = (\prod_i \sqrt{m_i!})^{-1} (\prod_i a^*(b_i)^{m_i}) \Omega$ in `SymSector H N`
associated to an orthonormal basis `b : OrthonormalBasis ι ℂ H`. -/
def fockBasisVec (b : OrthonormalBasis ι ℂ H) {N : ℕ} (m : OccupationConfig ι N) :
    SymSector H N :=
  (((occNormFactor m.1)⁻¹ : ℝ) : ℂ) • rawMultisetFock b (configMultiset m.1) N

@[simp] theorem fockBasisVec_zero (b : OrthonormalBasis ι ℂ H) (m : OccupationConfig ι 0) :
    fockBasisVec b m = symPow 0 (0 : H) := by
  rw [Subsingleton.elim m OccupationConfig.zero]
  have hm0 : (OccupationConfig.zero : OccupationConfig ι 0).1 = 0 := by rfl
  simp [fockBasisVec, hm0, occNormFactor_zero, configMultiset_zero, rawMultisetFock_zero]

/-- Action of `createSector N (b i)` on an occupation basis vector `fockBasisVec b m`:
$a_N^*(b_i)|m\rangle = \sqrt{m_i + 1}\,|m + e_i\rangle$. -/
theorem createSector_fockBasisVec [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) {N : ℕ}
    (m : OccupationConfig ι N) (i : ι) :
    createSector N (b i) (fockBasisVec b m) =
      ((Real.sqrt (m.1 i + 1 : ℝ) : ℝ) : ℂ) • fockBasisVec b (m.inc i) := by
  have hcard : (configMultiset m.1).card = N := (card_configMultiset m.1).trans m.sum_val
  have hraw : createSector N (b i) (rawMultisetFock b (configMultiset m.1) N) =
      rawMultisetFock b (configMultiset (m.inc i).1) (N + 1) := by
    rw [configMultiset_inc, rawMultisetFock_cons_apply b i _ hcard]
  rw [fockBasisVec, fockBasisVec, (createSector N (b i)).map_smul, hraw, smul_smul,
    occNormFactor_inc]
  congr 1
  have hpos1 : (0 : ℝ) < Real.sqrt (m.1 i + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : 0 < occNormFactor m.1 := occNormFactor_pos m.1
  push_cast
  field_simp [hpos1.ne', hpos2.ne']

private lemma fockBasisVec_eq_inv_sqrt_createSector [DecidableEq ι] (b : OrthonormalBasis ι ℂ H)
    {k : ℕ} (m : OccupationConfig ι (k + 1)) (i : ι) (hi : 0 < m.1 i) :
    fockBasisVec b m =
      (((Real.sqrt (m.1 i : ℝ))⁻¹ : ℝ) : ℂ) •
        createSector k (b i) (fockBasisVec b (m.dec i hi)) := by
  have hcr := createSector_fockBasisVec b (m.dec i hi) i
  rw [m.inc_dec i hi] at hcr
  have hm'_val : (m.dec i hi).1 i + 1 = m.1 i := by simp; omega
  have hpos : (0 : ℝ) < Real.sqrt (m.1 i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi)
  calc
    fockBasisVec b m
      = (((Real.sqrt (m.1 i : ℝ))⁻¹ * Real.sqrt ((m.dec i hi).1 i + 1 : ℝ) : ℝ) : ℂ) •
          fockBasisVec b m := by
          rw [show ((m.dec i hi).1 i + 1 : ℝ) = (m.1 i : ℝ) by exact_mod_cast hm'_val,
            inv_mul_cancel₀ hpos.ne', ofReal_one, one_smul]
    _ = (((Real.sqrt (m.1 i : ℝ))⁻¹ : ℝ) : ℂ) •
          createSector k (b i) (fockBasisVec b (m.dec i hi)) := by
          rw [hcr, smul_smul, ← ofReal_mul]

private lemma inner_basis_eq_ite [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp b.orthonormal i j

private lemma annihilSector_fockBasisVec_aux [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) :
    ∀ (N : ℕ) (m : OccupationConfig ι (N + 1)) (i : ι),
      (m.1 i = 0 → annihilSector N (b i) (fockBasisVec b m) = 0) ∧
      (∀ hi : 0 < m.1 i, annihilSector N (b i) (fockBasisVec b m) =
        ((Real.sqrt (m.1 i : ℝ) : ℝ) : ℂ) • fockBasisVec b (m.dec i hi))
  | 0, m, i => by
    obtain ⟨j, hj⟩ := m.exists_pos
    have hm_eq : m = (OccupationConfig.zero : OccupationConfig ι 0).inc j := by
      rw [← m.inc_dec j hj, Subsingleton.elim (m.dec j hj) OccupationConfig.zero]
    have hfock : fockBasisVec b m = createSector 0 (b j) (symPow 0 (0 : H)) := by
      have hc := createSector_fockBasisVec b (OccupationConfig.zero : OccupationConfig ι 0) j
      simpa [← hm_eq] using hc.symm
    refine ⟨fun hi0 ↦ ?_, fun hi ↦ ?_⟩
    · have hij : i ≠ j := fun h ↦ by subst h; omega
      rw [hfock, annihilSector_createSector_zero, inner_basis_eq_ite]
      simp [hij]
    · have hij : i = j := by
        by_contra hne
        have : m.1 i = 0 := by rw [hm_eq]; simp [hne]
        omega
      subst hij
      have hm1 : m.1 i = 1 := by rw [hm_eq]; simp
      rw [hfock, annihilSector_createSector_zero, inner_basis_eq_ite, hm1]
      simp
  | k + 1, m, i => by
    refine ⟨fun hi0 ↦ ?_, fun hi ↦ ?_⟩
    · obtain ⟨j, hj⟩ := m.exists_pos
      have hij : i ≠ j := fun h ↦ by subst h; omega
      let m' : OccupationConfig ι (k + 1) := m.dec j hj
      have hm'_i : m'.1 i = 0 := by simp [m', hij, hi0]
      have hvec := fockBasisVec_eq_inv_sqrt_createSector b m j hj
      have hccr := annihilSector_createSector_succ k (b i) (b j) (fockBasisVec b m')
      have hih0 := (annihilSector_fockBasisVec_aux b k m' i).1 hm'_i
      rw [hvec, (annihilSector (k + 1) (b i)).map_smul, sub_eq_iff_eq_add.mp hccr, hih0,
        map_zero, add_zero, inner_basis_eq_ite]
      simp [hij]
    · let m' : OccupationConfig ι (k + 1) := m.dec i hi
      have hm'_val : m'.1 i + 1 = m.1 i := by simp [m']; omega
      have hpos : (0 : ℝ) < Real.sqrt (m.1 i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi)
      have hvec := fockBasisVec_eq_inv_sqrt_createSector b m i hi
      have hccr := annihilSector_createSector_succ k (b i) (b i) (fockBasisVec b m')
      have han_cr : createSector k (b i) (annihilSector k (b i) (fockBasisVec b m')) =
          (m'.1 i : ℂ) • fockBasisVec b m' := by
        rcases Nat.eq_zero_or_pos (m'.1 i) with hm'0 | hm'pos
        · rw [(annihilSector_fockBasisVec_aux b k m' i).1 hm'0, map_zero, hm'0, Nat.cast_zero,
            zero_smul]
        · rw [(annihilSector_fockBasisVec_aux b k m' i).2 hm'pos,
            (createSector k (b i)).map_smul, createSector_fockBasisVec, m'.inc_dec i hm'pos,
            smul_smul]
          have hm'' : (m'.dec i hm'pos).1 i + 1 = m'.1 i := by simp; omega
          congr 1
          rw [show ((m'.dec i hm'pos).1 i + 1 : ℝ) = (m'.1 i : ℝ) by exact_mod_cast hm'',
            ← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
      have h1 : ⟪b i, b i⟫_ℂ = 1 := by simp
      have hsum : ⟪b i, b i⟫_ℂ • fockBasisVec b m' +
          createSector k (b i) (annihilSector k (b i) (fockBasisVec b m')) =
          (m.1 i : ℂ) • fockBasisVec b m' := by
        rw [han_cr, h1, ← add_smul,
          show (1 : ℂ) + (m'.1 i : ℂ) = (m.1 i : ℂ) by exact_mod_cast (by omega)]
      rw [hvec, (annihilSector (k + 1) (b i)).map_smul, sub_eq_iff_eq_add.mp hccr, hsum, smul_smul]
      congr 1
      exact_mod_cast (by
        field_simp [hpos.ne']
        exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm :
        (Real.sqrt (m.1 i : ℝ))⁻¹ * (m.1 i : ℝ) = Real.sqrt (m.1 i : ℝ))

/-- Annihilating an unoccupied mode (`m.1 i = 0`) kills `fockBasisVec b m`. -/
theorem annihilSector_fockBasisVec_of_eq_zero (b : OrthonormalBasis ι ℂ H) {N : ℕ}
    (m : OccupationConfig ι (N + 1)) (i : ι) (hi : m.1 i = 0) :
    annihilSector N (b i) (fockBasisVec b m) = 0 := by
  classical exact (annihilSector_fockBasisVec_aux b N m i).1 hi

/-- Action of `annihilSector N (b i)` on `fockBasisVec b m` when `0 < m.1 i`:
$a_N(b_i)|m\rangle = \sqrt{m_i}\,|m - e_i\rangle$. -/
theorem annihilSector_fockBasisVec_of_pos [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) {N : ℕ}
    (m : OccupationConfig ι (N + 1)) (i : ι) (hi : 0 < m.1 i) :
    annihilSector N (b i) (fockBasisVec b m) =
      ((Real.sqrt (m.1 i : ℝ) : ℝ) : ℂ) • fockBasisVec b (m.dec i hi) :=
  (annihilSector_fockBasisVec_aux b N m i).2 hi

/-- The occupation vectors `fockBasisVec b (N := N)` form an orthonormal family in
`SymSector H N`. -/
theorem orthonormal_fockBasisVec (b : OrthonormalBasis ι ℂ H) (N : ℕ) :
    Orthonormal ℂ (fockBasisVec b (N := N)) := by
  classical
  rw [orthonormal_iff_ite]
  induction N with
  | zero =>
    intro m₁ m₂
    rw [Subsingleton.elim m₁ OccupationConfig.zero, Subsingleton.elim m₂ OccupationConfig.zero]
    simp [pow_zero]
  | succ k ih =>
    intro m₁ m₂
    obtain ⟨i, hi₁⟩ := m₁.exists_pos
    let m₁' : OccupationConfig ι k := m₁.dec i hi₁
    have hpos₁ : (0 : ℝ) < Real.sqrt (m₁.1 i : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi₁)
    rw [fockBasisVec_eq_inv_sqrt_createSector b m₁ i hi₁, inner_smul_left,
      Complex.conj_ofReal, inner_createSector_left]
    rcases Nat.eq_zero_or_pos (m₂.1 i) with hm₂0 | hi₂
    · have hne : m₁ ≠ m₂ := fun h ↦ by subst h; omega
      rw [annihilSector_fockBasisVec_of_eq_zero b m₂ i hm₂0, inner_zero_right, mul_zero]
      simp [hne]
    · rw [annihilSector_fockBasisVec_of_pos b m₂ i hi₂, inner_smul_right, ih m₁' (m₂.dec i hi₂)]
      by_cases heq : m₁' = m₂.dec i hi₂
      · have hm_eq : m₁ = m₂ := by
          rw [← m₁.inc_dec i hi₁, ← m₂.inc_dec i hi₂, show m₁.dec i hi₁ = m₁' from rfl, heq]
        subst hm_eq
        simp only [heq, ↓reduceIte, mul_one, ← ofReal_mul, inv_mul_cancel₀ hpos₁.ne', ofReal_one]
      · have hm_ne : m₁ ≠ m₂ := fun h ↦ heq (by subst h; rfl)
        simp [heq, hm_ne]

private lemma createSector_mem_span_fockBasisVec (b : OrthonormalBasis ι ℂ H) (k : ℕ) (f : H)
    {ψ : SymSector H k} (hψ : ψ ∈ Submodule.span ℂ (Set.range (fockBasisVec b (N := k)))) :
    createSector k f ψ ∈ Submodule.span ℂ (Set.range (fockBasisVec b (N := k + 1))) := by
  classical
  have hmode : ∀ i : ι, createSector k (b i) ψ ∈
      Submodule.span ℂ (Set.range (fockBasisVec b (N := k + 1))) := fun i ↦ by
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hψ
    · rintro _ ⟨m, rfl⟩
      rw [createSector_fockBasisVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m.inc i, rfl⟩)
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [(createSector k (b i)).map_smul]
      exact Submodule.smul_mem _ c hx
  have hf_sum : createSector k f ψ = ∑ i : ι, b.repr f i • createSector k (b i) ψ := by
    conv_lhs => rw [← b.sum_repr f]
    have hlin : ∀ s : Finset ι,
        createSector k (∑ i ∈ s, b.repr f i • b i) ψ =
          ∑ i ∈ s, b.repr f i • createSector k (b i) ψ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a r har ih =>
        rw [Finset.sum_insert har, createSector_add_vec, createSector_smul_vec,
          add_apply, smul_apply, ih, Finset.sum_insert har]
    exact hlin Finset.univ
  rw [hf_sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmode i)

/-- The complex linear span of `Set.range (fockBasisVec b (N := N))` equals the entire sector
`SymSector H N`. -/
@[simp] theorem span_range_fockBasisVec (b : OrthonormalBasis ι ℂ H) (N : ℕ) :
    Submodule.span ℂ (Set.range (fockBasisVec b (N := N))) = ⊤ := by
  let S : Submodule ℂ (SymSector H N) :=
    Submodule.span ℂ (Set.range (fockBasisVec b (N := N)))
  have hiter : ∀ (k : ℕ) (f : H),
      Nat.rec (symPow 0 (0 : H)) (fun m ψ ↦ createSector m f ψ) k ∈
        Submodule.span ℂ (Set.range (fockBasisVec b (N := k))) := fun k f ↦ by
    induction k with
    | zero =>
      refine Submodule.subset_span ⟨OccupationConfig.zero, ?_⟩
      exact fockBasisVec_zero b OccupationConfig.zero
    | succ m ih => exact createSector_mem_span_fockBasisVec b m f ih
  have hsymPow : Submodule.span ℂ (Set.range (symPow (H := H) N)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have h := hiter N f
    rw [← createSector_iter_symPow_zero N f] at h
    have hpos : (0 : ℝ) < Real.sqrt (N.factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr N.factorial_pos)
    have hmem := S.smul_mem (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) h
    rwa [smul_smul, ← ofReal_mul, inv_mul_cancel₀ hpos.ne', ofReal_one, one_smul] at hmem
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hclosed : IsClosed (S : Set (SymSector H N)) := Submodule.isClosed_of_finiteDimensional S
  have htop : ⊤ ≤ S := by
    calc
      (⊤ : Submodule ℂ (SymSector H N))
        = (Submodule.span ℂ (Set.range (symPow (H := H) N))).topologicalClosure :=
          (topologicalClosure_span_range_symPow N).symm
      _ ≤ S.topologicalClosure := Submodule.topologicalClosure_mono hsymPow
      _ = S := hclosed.submodule_topologicalClosure_eq
  exact top_unique htop

/-- Canonical finite-mode bosonic occupation `OrthonormalBasis` of `SymSector H N` induced by an
orthonormal basis `b : OrthonormalBasis ι ℂ H`. -/
def fockOrthonormalBasis (b : OrthonormalBasis ι ℂ H) (N : ℕ) :
    OrthonormalBasis (OccupationConfig ι N) ℂ (SymSector H N) :=
  OrthonormalBasis.mk (orthonormal_fockBasisVec b N) (span_range_fockBasisVec b N).ge

@[simp] theorem fockOrthonormalBasis_apply (b : OrthonormalBasis ι ℂ H) {N : ℕ}
    (m : OccupationConfig ι N) :
    fockOrthonormalBasis b N m = fockBasisVec b m := by
  simp [fockOrthonormalBasis]

/-- Existence of a finite-mode orthonormal basis `b : OrthonormalBasis ι ℂ H` makes every symmetric
sector `SymSector H N` finite-dimensional over `ℂ`. -/
theorem finiteDimensional_symSector_of_basis (b : OrthonormalBasis ι ℂ H) (N : ℕ) :
    FiniteDimensional ℂ (SymSector H N) :=
  Module.Finite.of_basis (fockOrthonormalBasis b N).toBasis

/-- Every symmetric sector `SymSector H N` over a finite-dimensional complex Hilbert space `H` is
finite-dimensional. -/
theorem finiteDimensional_symSector [FiniteDimensional ℂ H] (N : ℕ) :
    FiniteDimensional ℂ (SymSector H N) :=
  finiteDimensional_symSector_of_basis (stdOrthonormalBasis ℂ H) N

/-- The complex dimension of `SymSector H N` equals `Fintype.card (OccupationConfig ι N)`. -/
theorem finrank_symSector_eq_card (b : OrthonormalBasis ι ℂ H) (N : ℕ) :
    Module.finrank ℂ (SymSector H N) = Fintype.card (OccupationConfig ι N) :=
  Module.finrank_eq_card_basis (fockOrthonormalBasis b N).toBasis

end OccupationBasis

/-! ### 4. Mode Hopping, Mode Number, $\mathrm{d}\Gamma$ Matrix Expansion, and Diagonal Unitary -/

section ModeOperators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type v} [Fintype ι]

/-- Bosonic mode-hopping operator $a^*(b_i) a(b_j)$ on `SymSector H N` (`0` on the vacuum sector
`N = 0`, and `createSector k (b i) ∘L annihilSector k (b j)` on sector `N = k + 1`). -/
def modeHop (b : OrthonormalBasis ι ℂ H) :
    ∀ (N : ℕ), ι → ι → (SymSector H N →L[ℂ] SymSector H N)
  | 0, _, _ => 0
  | k + 1, i, j => createSector k (b i) ∘L annihilSector k (b j)

@[simp] theorem modeHop_zero (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    modeHop b 0 i j = 0 := by rfl

@[simp] theorem modeHop_succ (b : OrthonormalBasis ι ℂ H) (k : ℕ) (i j : ι) :
    modeHop b (k + 1) i j = createSector k (b i) ∘L annihilSector k (b j) := by rfl

/-- Single-mode occupation number operator $\hat n_i = a^*(b_i) a(b_i)$ on `SymSector H N`. -/
def modeNumber (b : OrthonormalBasis ι ℂ H) (N : ℕ) (i : ι) :
    SymSector H N →L[ℂ] SymSector H N := modeHop b N i i

/-- Unfolding lemma for `modeNumber`. -/
theorem modeNumber_def (b : OrthonormalBasis ι ℂ H) (N : ℕ) (i : ι) :
    modeNumber b N i = modeHop b N i i := by rfl

/-- `modeHop b N i j` annihilates `fockBasisVec b m` whenever mode `j` is unoccupied (`m.1 j = 0`).
-/
theorem modeHop_fockBasisVec_of_eq_zero (b : OrthonormalBasis ι ℂ H) {N : ℕ}
    (m : OccupationConfig ι N) (i j : ι) (hj : m.1 j = 0) :
    modeHop b N i j (fockBasisVec b m) = 0 := by
  cases N with
  | zero => simp
  | succ k => simp [annihilSector_fockBasisVec_of_eq_zero b m j hj]

/-- Action of `modeHop b (N + 1) i j` on `fockBasisVec b m` when `0 < m.1 j`:
$a^*(b_i) a(b_j)|m\rangle = \sqrt{m_j}\,\sqrt{(m - e_j)_i + 1}\,|m - e_j + e_i\rangle$. -/
theorem modeHop_fockBasisVec_of_pos [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) {N : ℕ}
    (m : OccupationConfig ι (N + 1)) (i j : ι) (hj : 0 < m.1 j) :
    modeHop b (N + 1) i j (fockBasisVec b m) =
      ((Real.sqrt (m.1 j : ℝ) * Real.sqrt ((m.dec j hj).1 i + 1 : ℝ) : ℝ) : ℂ) •
        fockBasisVec b ((m.dec j hj).inc i) := by
  rw [modeHop_succ, ContinuousLinearMap.comp_apply, annihilSector_fockBasisVec_of_pos b m j hj,
    (createSector N (b i)).map_smul, createSector_fockBasisVec, smul_smul, ofReal_mul]

/-- Every occupation vector `fockBasisVec b m` is an eigenvector of `modeNumber b N i` with
eigenvalue `m.1 i`. -/
@[simp] theorem modeNumber_fockBasisVec (b : OrthonormalBasis ι ℂ H) {N : ℕ} (i : ι)
    (m : OccupationConfig ι N) :
    modeNumber b N i (fockBasisVec b m) = (m.1 i : ℂ) • fockBasisVec b m := by
  classical
  rw [modeNumber_def]
  cases N with
  | zero => rw [Subsingleton.elim m OccupationConfig.zero]; simp
  | succ k =>
    rcases Nat.eq_zero_or_pos (m.1 i) with hi0 | hi
    · rw [modeHop_fockBasisVec_of_eq_zero b m i i hi0, hi0, Nat.cast_zero, zero_smul]
    · rw [modeHop_fockBasisVec_of_pos b m i i hi, m.inc_dec i hi]
      have hm' : (m.dec i hi).1 i + 1 = m.1 i := by simp; omega
      congr 1
      rw [show ((m.dec i hi).1 i + 1 : ℝ) = (m.1 i : ℝ) by exact_mod_cast hm',
        Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]

/-- Hilbert-space adjoint of `modeHop b N i j` swaps the mode indices:
$(a^*(b_i) a(b_j))^* = a^*(b_j) a(b_i)$. -/
theorem modeHop_adjoint (b : OrthonormalBasis ι ℂ H) (N : ℕ) (i j : ι) :
    (modeHop b N i j).adjoint = modeHop b N j i := by
  cases N with
  | zero => simp
  | succ k => simp [ContinuousLinearMap.adjoint_comp]

/-- Self-adjointness of the single-mode number operator `modeNumber b N i`. -/
theorem isSelfAdjoint_modeNumber (b : OrthonormalBasis ι ℂ H) (N : ℕ) (i : ι) :
    IsSelfAdjoint (modeNumber b N i) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, modeNumber_def, modeHop_adjoint]

/-- Exact $\mathfrak{gl}(\iota)$ commutation relations among bosonic mode-hopping operators:
$[E_{ij}, E_{kl}] = \delta_{jk} E_{il} - \delta_{li} E_{kj}$. -/
theorem modeHop_commutator [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (N : ℕ) (i j k l : ι) :
    modeHop b N i j ∘L modeHop b N k l - modeHop b N k l ∘L modeHop b N i j =
      (if j = k then modeHop b N i l else 0) - (if l = i then modeHop b N k j else 0) := by
  match N with
  | 0 => simp
  | 1 =>
    have hprod : ∀ p q r s : ι,
        (createSector 0 (b p) ∘L annihilSector 0 (b q)) ∘L
          (createSector 0 (b r) ∘L annihilSector 0 (b s)) =
          if q = r then createSector 0 (b p) ∘L annihilSector 0 (b s) else 0 :=
      fun p q r s ↦ by
      have hassoc :
          (createSector 0 (b p) ∘L annihilSector 0 (b q)) ∘L
              (createSector 0 (b r) ∘L annihilSector 0 (b s)) =
            createSector 0 (b p) ∘L
              ((annihilSector 0 (b q) ∘L createSector 0 (b r)) ∘L annihilSector 0 (b s)) :=
        ContinuousLinearMap.ext fun ψ ↦ by simp only [ContinuousLinearMap.comp_apply]
      rw [hassoc, annihilSector_comp_createSector_zero, inner_basis_eq_ite]
      split_ifs <;> exact ContinuousLinearMap.ext fun ψ ↦ by simp
    simp only [modeHop_succ]; rw [hprod i j k l, hprod k l i j]
  | m + 2 =>
    have hexpand : ∀ p q r s : ι,
        (createSector (m + 1) (b p) ∘L annihilSector (m + 1) (b q)) ∘L
          (createSector (m + 1) (b r) ∘L annihilSector (m + 1) (b s)) =
          (createSector (m + 1) (b p) ∘L createSector m (b r)) ∘L
            (annihilSector m (b q) ∘L annihilSector (m + 1) (b s)) +
            (if q = r then createSector (m + 1) (b p) ∘L annihilSector (m + 1) (b s) else 0) :=
      fun p q r s ↦ by
      have hccr := sub_eq_iff_eq_add.mp (annihilSector_createSector_succ_comp m (b q) (b r))
      have hassoc :
          (createSector (m + 1) (b p) ∘L annihilSector (m + 1) (b q)) ∘L
              (createSector (m + 1) (b r) ∘L annihilSector (m + 1) (b s)) =
            createSector (m + 1) (b p) ∘L
              ((annihilSector (m + 1) (b q) ∘L createSector (m + 1) (b r)) ∘L
                annihilSector (m + 1) (b s)) :=
        ContinuousLinearMap.ext fun ψ ↦ by simp only [ContinuousLinearMap.comp_apply]
      rw [hassoc, hccr, inner_basis_eq_ite]
      split_ifs
      · exact ContinuousLinearMap.ext fun ψ ↦ by
          simp only [ContinuousLinearMap.comp_apply, add_apply, one_smul,
            ContinuousLinearMap.id_apply, map_add]
          abel
      · exact ContinuousLinearMap.ext fun ψ ↦ by
          simp only [ContinuousLinearMap.comp_apply, zero_smul, zero_add, add_zero]
    simp only [modeHop_succ]
    rw [hexpand i j k l, hexpand k l i j, createSector_comm m (b i) (b k),
      annihilSector_comm m (b j) (b l)]
    abel

private lemma dirDerivPurePow_add_right (n : ℕ) (h f₁ f₂ : H) :
    TensorPow.dirDerivPurePow n h (f₁ + f₂) =
      TensorPow.dirDerivPurePow n h f₁ + TensorPow.dirDerivPurePow n h f₂ := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [TensorPow.dirDerivPurePow_succ, TensorProduct.add_tmul, TensorProduct.tmul_add,
      map_add, ih]
    abel

private lemma dirDerivPurePow_smul_right (n : ℕ) (h : H) (c : ℂ) (f : H) :
    TensorPow.dirDerivPurePow n h (c • f) = c • TensorPow.dirDerivPurePow n h f := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [TensorPow.dirDerivPurePow_succ, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      map_smul, ih, smul_add]

private def dirDerivSymPowLinear (n : ℕ) (h : H) : H →ₗ[ℂ] SymSector H n where
  toFun f := dirDerivSymPow n h f
  map_add' f₁ f₂ := Subtype.ext (dirDerivPurePow_add_right n h f₁ f₂)
  map_smul' c f := Subtype.ext (dirDerivPurePow_smul_right n h c f)

/-- Second-quantized matrix expansion of `dGammaSector N A` in a finite-mode orthonormal basis:
$\mathrm{d}\Gamma_N(A) = \sum_{i, j} \langle b_i, A b_j\rangle\, a^*(b_i) a(b_j)$. -/
theorem dGammaSector_eq_sum_modeHop (b : OrthonormalBasis ι ℂ H) (N : ℕ) (A : H →L[ℂ] H) :
    dGammaSector N A = ∑ i, ∑ j, ⟪b i, A (b j)⟫_ℂ • modeHop b N i j := by
  cases N with
  | zero => simp
  | succ k =>
    refine ext_symSector_clm fun f ↦ ?_
    have hpos : (0 : ℝ) < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hhop : ∀ i j : ι,
        modeHop b (k + 1) i j (symPow (k + 1) f) =
          ⟪b j, f⟫_ℂ • dirDerivSymPow (k + 1) f (b i) := fun i j ↦ by
      rw [modeHop_succ, ContinuousLinearMap.comp_apply, annihilSector_symPow,
        (createSector k (b i)).map_smul, createSector_symPow, smul_smul, mul_right_comm,
        ← ofReal_mul, mul_inv_cancel₀ hpos.ne', ofReal_one, one_mul]
    have hsum_apply :
        (∑ i, ∑ j, ⟪b i, A (b j)⟫_ℂ • modeHop b (k + 1) i j) (symPow (k + 1) f) =
          ∑ i, ∑ j, (⟪b i, A (b j)⟫_ℂ * ⟪b j, f⟫_ℂ) • dirDerivSymPow (k + 1) f (b i) := by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, hhop, smul_smul]
    rw [hsum_apply]
    change dGammaSector (k + 1) A (symPow (k + 1) f) =
      ∑ i, ∑ j, (⟪b i, A (b j)⟫_ℂ * ⟪b j, f⟫_ℂ) • dirDerivSymPowLinear (k + 1) f (b i)
    simp_rw [← map_smul (dirDerivSymPowLinear (k + 1) f),
      ← map_sum (dirDerivSymPowLinear (k + 1) f)]
    have hinner_j : ∀ i : ι, ∑ j, (⟪b i, A (b j)⟫_ℂ * ⟪b j, f⟫_ℂ) • b i =
        ⟪b i, A f⟫_ℂ • b i := fun i ↦ by
      rw [← Finset.sum_smul]
      congr 1
      calc
        ∑ j, ⟪b i, A (b j)⟫_ℂ * ⟪b j, f⟫_ℂ
          = ∑ j, ⟪b i, ⟪b j, f⟫_ℂ • A (b j)⟫_ℂ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
        _ = ⟪b i, A (∑ j, ⟪b j, f⟫_ℂ • b j)⟫_ℂ := by
            rw [← inner_sum, map_sum]
            simp_rw [A.map_smul]
        _ = ⟪b i, A f⟫_ℂ := by rw [b.sum_repr' f]
    simp_rw [hinner_j, b.sum_repr' (A f)]
    exact dGammaSector_symPow (k + 1) A f

private lemma symEquiv_createSector (k : ℕ) (U : H ≃ₗᵢ[ℂ] H) (f : H) (φ : SymSector H k) :
    symEquiv (k + 1) U (createSector k f φ) = createSector k (U f) (symEquiv k U φ) := by
  let S : SymSector H k →L[ℂ] SymSector H (k + 1) :=
    (symEquiv (k + 1) U).toContinuousLinearEquiv.toContinuousLinearMap ∘L createSector k f
  let T : SymSector H k →L[ℂ] SymSector H (k + 1) :=
    createSector k (U f) ∘L (symEquiv k U).toContinuousLinearEquiv.toContinuousLinearMap
  refine DFunLike.congr_fun (ext_symSector_clm (S := S) (T := T) fun g ↦
    eq_of_inner_symPow_right fun h ↦ ?_) φ
  change ⟪symEquiv (k + 1) U (createSector k f (symPow k g)), symPow (k + 1) h⟫_ℂ =
    ⟪createSector k (U f) (symEquiv k U (symPow k g)), symPow (k + 1) h⟫_ℂ
  rw [LinearIsometryEquiv.inner_map_eq_flip, symEquiv_symm, symEquiv_symPow, symEquiv_symPow,
    inner_createSector_left, inner_createSector_left, annihilSector_symPow, annihilSector_symPow,
    inner_smul_right, inner_smul_right, inner_symPow, inner_symPow,
    ← LinearIsometryEquiv.inner_map_eq_flip U f h,
    ← LinearIsometryEquiv.inner_map_eq_flip U g h]

/-- Action of a diagonalized unitary second quantization `symEquiv N U` on an occupation basis
vector: if `U (b i) = χ i • b i` for every mode `i`, then
$U^{\vee N}|m\rangle = (\prod_i \chi_i^{m_i}) |m\rangle$. -/
theorem symEquiv_fockBasisVec_of_diag (b : OrthonormalBasis ι ℂ H) {U : H ≃ₗᵢ[ℂ] H} {χ : ι → ℂ}
    (hU : ∀ i, U (b i) = χ i • b i) {N : ℕ} (m : OccupationConfig ι N) :
    symEquiv N U (fockBasisVec b m) = (∏ i, (χ i) ^ (m.1 i)) • fockBasisVec b m := by
  classical
  induction N with
  | zero =>
    rw [Subsingleton.elim m OccupationConfig.zero, fockBasisVec_zero, symEquiv_symPow,
      symPow_zero_eq_const (U 0) 0]
    simp
  | succ k ih =>
    obtain ⟨i, hi⟩ := m.exists_pos
    let m' : OccupationConfig ι k := m.dec i hi
    have hm'_val : m'.1 i + 1 = m.1 i := by simp [m']; omega
    have hvec := fockBasisVec_eq_inv_sqrt_createSector b m i hi
    have hprod : ∏ j, (χ j) ^ (m.1 j) = χ i * ∏ j, (χ j) ^ (m'.1 j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ (χ j) ^ (m'.1 j)) (Finset.mem_univ i)]
      have herase : ∏ j ∈ Finset.univ.erase i, (χ j) ^ (m.1 j) =
          ∏ j ∈ Finset.univ.erase i, (χ j) ^ (m'.1 j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [m', Finset.ne_of_mem_erase hj]
      rw [herase, ← hm'_val, pow_succ', mul_assoc]
    rw [hvec, (symEquiv (k + 1) U).map_smul, symEquiv_createSector, hU i, ih m',
      createSector_smul_vec, smul_apply, (createSector k (b i)).map_smul,
      smul_comm (((Real.sqrt (m.1 i : ℝ))⁻¹ : ℝ) : ℂ),
      smul_comm (((Real.sqrt (m.1 i : ℝ))⁻¹ : ℝ) : ℂ), ← hvec, smul_smul, hprod]

end ModeOperators

end SymmetricFock

end

end
