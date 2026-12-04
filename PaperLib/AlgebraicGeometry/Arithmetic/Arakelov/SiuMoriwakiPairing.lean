/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.MoriwakiSmallSections
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ArakelovLatticeDegree
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.BostMorphismSlope

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Arithmetic Intersection Pairings, Hilbert–Samuel Asymptotics, Yuan–Siu, and Dual Slopes

Higher-dimensional Arakelov intersection calculus, Hilbert–Samuel asymptotics, Yuan's arithmetic
Siu inequality, and dual-lattice slope comparisons with integrable logarithmic cusp-singularity
errors under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Intersection pairing, nef cone, binomial expansion, telescoping, superadditivity, continuity.
2. `arithVolFunctional` homogeneity, superadditivity, Moriwaki continuity, Hilbert–Samuel rings.
3. Yuan's arithmetic Siu inequality (Yuan 2008, Thm 2.2), ample-to-nef perturbation, twists.
4. Dual/Serre-dual $\widehat{\chi}$ identities, finite-$n$ & $n\to\infty$ bounds with $L^1$ cusps.
5. Ground realizations ($\mathbb{P}^1$, $\mathbb{P}^2$, $\mathbb{P}^1\times\mathbb{P}^1$, cusp)
   and drop-one sharpness counterexamples.

## References
Gillet–Soulé (*Invent. Math.* **110**, 1992); Bost–Gillet–Soulé (*J. Amer. Math. Soc.* **7**,
1994); Zhang (*J. Amer. Math. Soc.* **8**, 1995); Bost (*Astérisque* **237**, 1996; *Publ. Math.
IHÉS* **93**, 2001); Moriwaki (*Invent. Math.* **140**, 2000; *J. Algebraic Geom.* **18**, 2009);
Yuan (*Invent. Math.* **173**, 2008); Siegel (*Ann. of Math.* **46**, 1945); Schmidt (*Duke Math.
J.* **35**, 1968).
-/

public section

open Filter MeasureTheory Module NumberField NumberField.InfinitePlace Set Submodule
open AlgebraicGeometry.Arakelov PaperLib.AlgebraicGeometry.Arakelov
open PaperLib.AlgebraicGeometry.Hermitian
open scoped BigOperators ENNReal Nat Pointwise Topology
namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Arithmetic Intersection Pairing, Nef Cone, Binomial & Ample Perturbation -/
section IntersectionPairingAndNefCone
variable {d : ℕ} {P PK : Type*}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
/-- Ample perturbation $\overline{L}_\varepsilon := \overline{L} + \varepsilon\,\overline{A}$. -/
@[expose] def amplePerturb (L A : P) (ε : ℝ) : P := L + ε • A
/-- Zero shift leaves `amplePerturb` unchanged. -/
@[simp] theorem amplePerturb_zero (L A : P) : amplePerturb L A 0 = L := by simp [amplePerturb]
namespace ArakelovIntersectionPairing
private theorem selfIntersection_eq (S : ArakelovIntersectionPairing d P PK) (L : P) :
    S.selfIntersection L = S.B.evalDiag L := rfl
private theorem mixedIntersection_eq (S : ArakelovIntersectionPairing d P PK) (A B : P) :
    S.mixedIntersection A B = S.B (Fin.cons B (fun _ : Fin d ↦ A)) := rfl
private theorem genericDeg_eq (S : ArakelovIntersectionPairing d P PK) (L : P) :
    S.genericDeg L = S.BK.evalDiag (S.res L) := rfl
private theorem siuDiff_eq (S : ArakelovIntersectionPairing d P PK) (A B : P) :
    S.siuDiff A B = S.selfIntersection A - ((d + 1 : ℕ) : ℝ) * S.mixedIntersection A B := rfl
/-- Mixed intersection number $\overline{L}^k \cdot \overline{M}^{d + 1 - k}$. -/
@[expose] def mixedPair (S : ArakelovIntersectionPairing d P PK) (L M : P) (k : ℕ) : ℝ :=
  mixedIntersectionSeq S.B L M k
/-- Endpoint `k = 0` of `mixedPair` evaluates `selfIntersection M`. -/
@[simp] theorem mixedPair_zero (S : ArakelovIntersectionPairing d P PK) (L M : P) :
    S.mixedPair L M 0 = S.selfIntersection M := mixedIntersectionSeq_zero S.B L M
/-- Endpoint `k = d + 1` of `mixedPair` evaluates `selfIntersection L`. -/
@[simp] theorem mixedPair_self (S : ArakelovIntersectionPairing d P PK) (L M : P) :
    S.mixedPair L M (d + 1) = S.selfIntersection L := mixedIntersectionSeq_self S.B L M
private theorem smul_mem_nefCone_of_nonneg (S : ArakelovIntersectionPairing d P PK) {A : P}
    (hA : A ∈ S.nefCone) {t : ℝ} (ht : 0 ≤ t) : t • A ∈ S.nefCone :=
  ht.eq_or_lt.elim (fun h ↦ by subst h; simpa using zero_mem_of_isArithNefCone S.isNefCone)
    fun hpos ↦ S.nefCone.smul_mem hpos hA
private theorem map_cons_smul (S : ArakelovIntersectionPairing d P PK) (a : P) (r : ℝ)
    (f : Fin d → P) : S.B (Fin.cons (r • a) f) = r * S.B (Fin.cons a f) := by
  let g : Fin (d + 1) → P := Fin.cons a f
  rw [show (Fin.cons (r • a) f : Fin (d + 1) → P) = Function.update g 0 (r • a) from
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, S.B.map_update_smul,
    show Function.update g 0 a = g from funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
    smul_eq_mul, RingHom.id_apply]
/-- Zero shift, diagonal cancellation, and nef-cone invariance of `amplePerturb`. -/
theorem amplePerturb_basic (S : ArakelovIntersectionPairing d P PK) (L M A : P) (ε : ℝ) :
    amplePerturb L A 0 = L ∧ amplePerturb L A ε - amplePerturb M A ε = L - M ∧
      (L ∈ S.nefCone → A ∈ S.nefCone → 0 ≤ ε → amplePerturb L A ε ∈ S.nefCone) :=
  ⟨amplePerturb_zero L A, by rw [amplePerturb, amplePerturb]; abel,
    fun hL hA hε ↦ S.nefCone.add_mem hL (S.smul_mem_nefCone_of_nonneg hA hε)⟩
/-- Nonnegativity on nef tuples and endpoint/mixed evaluations of `S.mixedPair`. -/
theorem nefCone_pairing_and_mixedPair (S : ArakelovIntersectionPairing d P PK) (L M : P) :
    (∀ T : Fin (d + 1) → P, (∀ i, T i ∈ S.nefCone) → 0 ≤ S.B T) ∧
      S.mixedPair L M 0 = S.selfIntersection M ∧ S.mixedPair L M (d + 1) = S.selfIntersection L ∧
      S.mixedPair L M 1 = S.mixedIntersection M L ∧ S.mixedPair L M d = S.mixedIntersection L M ∧
      (L ∈ S.nefCone → M ∈ S.nefCone → ∀ k, 0 ≤ S.mixedPair L M k) := by
  refine ⟨fun T hT ↦ S.isNefCone.pairing_nonneg T hT, S.mixedPair_zero L M, S.mixedPair_self L M,
    ?_, ?_, fun hL hM k ↦ ?_⟩
  · rw [mixedPair, mixedIntersectionSeq_def, S.mixedIntersection_eq]
    congr 1; ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  · rw [mixedPair, mixedIntersectionSeq_swap S.isPairing.isSymmetric L M (Nat.le_succ d),
      Nat.add_sub_cancel_left, mixedIntersectionSeq_def, S.mixedIntersection_eq]
    congr 1; ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  · rw [mixedPair, mixedIntersectionSeq_def]
    exact S.isNefCone.pairing_nonneg _ fun _ ↦ by split_ifs <;> assumption
/-- Monotonicity of top self-intersection and mixed intersection on `S.nefCone`. -/
theorem selfIntersection_and_mixedIntersection_mono_nef (S : ArakelovIntersectionPairing d P PK)
    {L₁ L₂ M₁ M₂ : P} (hL₁ : L₁ ∈ S.nefCone) (hL : L₂ - L₁ ∈ S.nefCone)
    (hM₁ : M₁ ∈ S.nefCone) (hM : M₂ - M₁ ∈ S.nefCone) :
    S.selfIntersection L₁ ≤ S.selfIntersection L₂ ∧
      S.mixedIntersection L₁ M₁ ≤ S.mixedIntersection L₂ M₂ :=
  ⟨evalDiag_le_of_sub_mem S.isNefCone hL₁ hL,
    pairing_mono_of_sub_mem S.isNefCone
      (fun i ↦ Fin.cases hM₁ (fun _ ↦ hL₁) i) (fun i ↦ Fin.cases hM (fun _ ↦ hL) i)⟩
/-- **Binomial Expansions** of $(\overline{L}+\overline{M})^{d+1}$ and
$(\overline{L}+\varepsilon\overline{A})^{d+1}$. -/
theorem selfIntersection_add_and_amplePerturb_binomial (S : ArakelovIntersectionPairing d P PK)
    (L M A : P) (ε : ℝ) :
    S.selfIntersection (L + M) =
        ∑ k ∈ Finset.range (d + 2), (Nat.choose (d + 1) k : ℝ) * S.mixedPair L M k ∧
      S.selfIntersection (amplePerturb L A ε) = ∑ k ∈ Finset.range (d + 2),
        (Nat.choose (d + 1) k : ℝ) * ε ^ k * S.mixedPair A L k :=
  ⟨evalDiag_add_eq_sum_mixedIntersectionSeq S.isPairing.isSymmetric L M,
    evalDiag_add_smul_eq_sum S.isPairing.isSymmetric L A ε⟩
/-- **Telescoping Arithmetic Intersection Difference Formula**. -/
theorem selfIntersection_sub_selfIntersection_telescope (S : ArakelovIntersectionPairing d P PK)
    (X Y : P) : S.selfIntersection X - S.selfIntersection Y = ∑ k ∈ Finset.range (d + 1),
      S.B (Fin.cons (X - Y) (fun i : Fin d ↦ if (i : ℕ) < k then X else Y)) := by
  have htel := Finset.sum_range_sub (fun k ↦ S.mixedPair X Y k) (d + 1)
  rw [(S.nefCone_pairing_and_mixedPair X Y).2.2.1,
    (S.nefCone_pairing_and_mixedPair X Y).2.1] at htel
  rw [← htel]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  let idx : Fin (d + 1) := ⟨k, Finset.mem_range.mp hk⟩
  let f : Fin (d + 1) → P := fun i ↦ if (i : ℕ) < k then X else Y
  have hsucc : (fun i : Fin (d + 1) ↦ if (i : ℕ) < k + 1 then X else Y) =
      Function.update f idx X := funext fun i ↦ by
    by_cases hi : i = idx
    · subst hi; simp [idx]
    · have : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
      simp only [Function.update, hi, ↓reduceDIte, f]; split_ifs <;> first | rfl | omega
  have hbase : f = Function.update f idx Y := funext fun i ↦ by
    by_cases hi : i = idx <;> simp [Function.update, hi, f, idx]
  have hsub : S.mixedPair X Y (k + 1) - S.mixedPair X Y k =
      S.B (Function.update f idx (X - Y)) := by
    rw [mixedPair, mixedPair, mixedIntersectionSeq_def, mixedIntersectionSeq_def, hsucc]
    conv_lhs => rhs; rw [show (fun i : Fin (d + 1) ↦ if (i : ℕ) < k then X else Y) =
      Function.update f idx Y from hbase]
    rw [← S.B.map_update_sub]
  rw [hsub, apply_update_eq_cons_of_isSymmetric S.isPairing.isSymmetric f idx (X - Y)]
  congr 1; ext i; refine Fin.cases rfl (fun j ↦ ?_) i; simp only [Fin.cons_succ, f, idx]
  by_cases hj : (j : ℕ) < k
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]; simp [hj]
  · rw [Fin.succAbove_of_le_castSucc _ _ (show k ≤ (j : ℕ) by omega)]
    simp [hj, show ¬ ((j : ℕ) + 1 < k) by omega]
/-- **Two-Sided Nef Telescoping Sandwich under Ample Perturbation** for `L, A ∈ S.nefCone`. -/
theorem selfIntersection_amplePerturb_sandwich_nef (S : ArakelovIntersectionPairing d P PK)
    {L A : P} (hL : L ∈ S.nefCone) (hA : A ∈ S.nefCone) {ε : ℝ} (hε : 0 ≤ ε) :
    ((d + 1 : ℕ) : ℝ) * ε * S.mixedIntersection L A ≤
        S.selfIntersection (amplePerturb L A ε) - S.selfIntersection L ∧
      S.selfIntersection (amplePerturb L A ε) - S.selfIntersection L ≤
        ((d + 1 : ℕ) : ℝ) * ε * S.mixedIntersection (amplePerturb L A ε) A := by
  set X := amplePerturb L A ε; have hsub : X - L = ε • A := by simp [X, amplePerturb]
  have hX : X ∈ S.nefCone := (S.amplePerturb_basic L L A ε).2.2 hL hA hε
  have hεA : ε • A ∈ S.nefCone := S.smul_mem_nefCone_of_nonneg hA hε
  have h0_mem : (0 : P) ∈ S.nefCone := zero_mem_of_isArithNefCone S.isNefCone
  rw [S.selfIntersection_sub_selfIntersection_telescope X L, hsub]; refine ⟨?_, ?_⟩
  · rw [show ((d + 1 : ℕ) : ℝ) * ε * S.mixedIntersection L A =
      ∑ _k ∈ Finset.range (d + 1), S.B (Fin.cons (ε • A) (fun _ : Fin d ↦ L)) by
      simp [S.map_cons_smul, S.mixedIntersection_eq, mul_assoc]]
    exact Finset.sum_le_sum fun _ _ ↦ pairing_mono_of_sub_mem S.isNefCone
      (fun i ↦ Fin.cases hεA (fun _ ↦ hL) i) (fun i ↦ Fin.cases (by simpa using h0_mem) (fun _ ↦ by
        simp only [Fin.cons_succ]; split_ifs <;> first | rwa [hsub] | simpa using h0_mem) i)
  · rw [show ((d + 1 : ℕ) : ℝ) * ε * S.mixedIntersection X A =
      ∑ _k ∈ Finset.range (d + 1), S.B (Fin.cons (ε • A) (fun _ : Fin d ↦ X)) by
      simp [S.map_cons_smul, S.mixedIntersection_eq, mul_assoc]]
    exact Finset.sum_le_sum fun _ _ ↦ pairing_mono_of_sub_mem S.isNefCone
      (fun i ↦ Fin.cases hεA (fun _ ↦ by simp only [Fin.cons_succ]; split_ifs <;> assumption) i)
      (fun i ↦ Fin.cases (by simpa using h0_mem) (fun _ ↦ by
        simp only [Fin.cons_succ]; split_ifs <;> first | simpa using h0_mem | rwa [hsub]) i)
/-- **Superadditivity of Top Self-Intersection on the Nef Cone** and **Ray Continuity**. -/
theorem selfIntersection_superadd_and_tendsto_amplePerturb (S : ArakelovIntersectionPairing d P PK)
    (L M A : P) : (L ∈ S.nefCone → M ∈ S.nefCone →
        S.selfIntersection L + S.selfIntersection M ≤ S.selfIntersection (L + M)) ∧
      Tendsto (fun ε : ℝ ↦ S.selfIntersection (amplePerturb L A ε)) (𝓝 0)
        (𝓝 (S.selfIntersection L)) := by
  refine ⟨fun hL hM ↦ ?_, ?_⟩
  · rw [(S.selfIntersection_add_and_amplePerturb_binomial L M A 0).1]
    have hpair : ({0, d + 1} : Finset ℕ) ⊆ Finset.range (d + 2) := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_range.mpr (by omega),
        Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))⟩
    simpa [Finset.sum_pair (Nat.succ_ne_zero d).symm, (S.nefCone_pairing_and_mixedPair L M).2.1,
      (S.nefCone_pairing_and_mixedPair L M).2.2.1, add_comm] using
      Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k ↦ (Nat.choose (d + 1) k : ℝ) * S.mixedPair L M k) hpair
        fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
          ((S.nefCone_pairing_and_mixedPair L M).2.2.2.2.2 hL hM k)
  · simp_rw [fun ε ↦ (S.selfIntersection_add_and_amplePerturb_binomial L M A ε).2]
    have hval : (∑ k ∈ Finset.range (d + 2),
        (Nat.choose (d + 1) k : ℝ) * (0 : ℝ) ^ k * S.mixedPair A L k) = S.selfIntersection L :=
      (Finset.sum_eq_single 0 (fun k _ hk0 ↦ by rw [zero_pow hk0, mul_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)).trans
        (by simp [(S.nefCone_pairing_and_mixedPair A L).2.1])
    simpa [hval] using (by fun_prop : Continuous fun ε : ℝ ↦ ∑ k ∈ Finset.range (d + 2),
      (Nat.choose (d + 1) k : ℝ) * ε ^ k * S.mixedPair A L k).tendsto 0
end ArakelovIntersectionPairing
end IntersectionPairingAndNefCone

/-! ### Section 2: Arithmetic Hilbert–Samuel Asymptotic Formula and Arithmetic Volume -/
section HilbertSamuelAndVolume
/-- Normalized degree-`(d + 1)` arithmetic volume sequence $h(n) / (n^{d + 1} / (d + 1)!)$. -/
@[expose] noncomputable def volNormSeq (d : ℕ) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  h n / ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ))
/-- Real-valued arithmetic volume functional $\limsup_{n \to \infty} h(n)/(n^{d+1}/(d+1)!)$. -/
@[expose] noncomputable def arithVolFunctional (d : ℕ) (h : ℕ → ℝ) : ℝ :=
  Filter.limsup (volNormSeq d h) Filter.atTop
/-- Extended-real arithmetic volume functional in `EReal`. -/
@[expose] noncomputable def arithVolFunctionalEReal (d : ℕ) (h : ℕ → ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦ (volNormSeq d h n : EReal)) Filter.atTop
/-- Compatibility of `volNormSeq`/`arithVolFunctional`/`arithVolFunctionalEReal` with Arakelov. -/
theorem arithVolFunctional_compat_identities (d : ℕ) (h : ℕ → ℝ) :
    volNormSeq d h = arithVolumeSeq d h ∧ volNormSeq d h = GradedSectionLattice.rescaledH0Seq d h ∧
      arithVolFunctional d h = arithVolume d h ∧
      arithVolFunctional d h = GradedSectionLattice.arithSectionVol d h ∧
      arithVolFunctionalEReal d h = GradedSectionLattice.arithSectionVolEReal d h := by
  have h1 : volNormSeq d h = arithVolumeSeq d h := funext fun _ ↦ by
    rw [volNormSeq, arithVolumeSeq_def, div_div_eq_mul_div, mul_comm]
  have h2 : volNormSeq d h = GradedSectionLattice.rescaledH0Seq d h := funext fun _ ↦ by
    rw [volNormSeq, GradedSectionLattice.rescaledH0Seq_eq_div, div_div_eq_mul_div,
      div_mul_eq_mul_div, mul_comm]
  exact ⟨h1, h2, by rw [arithVolFunctional, arithVolume_def, h1],
    by rw [arithVolFunctional, GradedSectionLattice.arithSectionVol_def, h2],
    by rw [arithVolFunctionalEReal, GradedSectionLattice.arithSectionVolEReal_def]; simp_rw [h2]⟩
private theorem arithVolFunctionalEReal_eq_coe {d : ℕ} {h : ℕ → ℝ}
    (hub : atTop.IsBoundedUnder (· ≤ ·) (volNormSeq d h))
    (hlb : atTop.IsBoundedUnder (· ≥ ·) (volNormSeq d h)) :
    arithVolFunctionalEReal d h = (arithVolFunctional d h : EReal) := by
  rw [(arithVolFunctional_compat_identities d h).2.2.2.2,
    (arithVolFunctional_compat_identities d h).2.2.2.1]
  exact GradedSectionLattice.arithSectionVolEReal_eq_coe_of_isBoundedUnder d
    ((arithVolFunctional_compat_identities d h).2.1 ▸ hub)
    ((arithVolFunctional_compat_identities d h).2.1 ▸ hlb)
private theorem ereal_limsup_mul_const_left {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    Filter.limsup (fun n : ℕ ↦ ((c * u n : ℝ) : EReal)) Filter.atTop =
      (c : EReal) * Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop := by
  have hc0 : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.mpr hc.le
  have hci0 : (0 : EReal) ≤ ((c⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le)
  have h1 : ∀ a b : EReal, (c : EReal) * a ≤ b ↔ a ≤ ((c⁻¹ : ℝ) : EReal) * b := fun _ _ ↦
    ⟨fun h ↦ by simpa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne'] using
      mul_le_mul_of_nonneg_left h hci0,
     fun h ↦ by simpa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne'] using
      mul_le_mul_of_nonneg_left h hc0⟩
  have h2 : ∀ a b : EReal, a ≤ (c : EReal) * b ↔ ((c⁻¹ : ℝ) : EReal) * a ≤ b := fun _ _ ↦
    ⟨fun h ↦ by simpa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne'] using
      mul_le_mul_of_nonneg_left h hci0,
     fun h ↦ by simpa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne'] using
      mul_le_mul_of_nonneg_left h hc0⟩
  rw [show (fun n : ℕ ↦ ((c * u n : ℝ) : EReal)) = fun n ↦ (c : EReal) * (u n : EReal) from
    funext fun n ↦ EReal.coe_mul c (u n)]; refine le_antisymm ?_ ?_
  · rw [h2, Filter.limsup_eq]; exact le_sInf fun _ ha ↦ (h2 _ _).mp (Filter.limsup_le_of_le
      (by isBoundedDefault) (ha.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn hc0))
  · rw [Filter.limsup_eq]; exact le_sInf fun _ hb ↦ (h1 _ _).mpr (Filter.limsup_le_of_le
      (by isBoundedDefault) (hb.mono fun _ hn ↦ (h1 _ _).mp hn))
/-- **Exact Degree-`(d + 1)` Positive Homogeneity of `arithVolFunctional`** for monotone `h`. -/
theorem arithVolFunctional_homog_of_monotone {d k : ℕ} (hk : 1 ≤ k) {h : ℕ → ℝ}
    (hmono : Monotone h) (hnn : ∀ n, 0 ≤ h n) :
    arithVolFunctionalEReal d (fun n ↦ h (k * n)) =
        (((k : ℝ) ^ (d + 1) : ℝ) : EReal) * arithVolFunctionalEReal d h ∧
      (atTop.IsBoundedUnder (· ≤ ·) (volNormSeq d h) →
        arithVolFunctional d (fun n ↦ h (k * n)) = (k : ℝ) ^ (d + 1) * arithVolFunctional d h) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ (d + 1) := pow_pos hk_pos (d + 1)
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmul_top : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by nlinarith⟩
  let kh : ℕ → ℝ := fun m ↦ h (k * m)
  let rseq : ℕ → ℝ := fun n ↦ ((n / k + 1 : ℕ) : ℝ) / ((n : ℝ) / (k : ℝ))
  have hsub_eq : ∀ n ≥ 1, volNormSeq d kh n = (k : ℝ) ^ (d + 1) * volNormSeq d h (k * n) :=
    fun n hn ↦ by
      dsimp only [kh]; rw [volNormSeq, volNormSeq, Nat.cast_mul, mul_pow]
      field_simp [(show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn).ne', hk_pos.ne', hfac_pos.ne']
  have h_le : arithVolFunctionalEReal d kh ≤
      (((k : ℝ) ^ (d + 1) : ℝ) : EReal) * arithVolFunctionalEReal d h := by
    rw [arithVolFunctionalEReal, arithVolFunctionalEReal, ← ereal_limsup_mul_const_left hkpow_pos,
      Filter.limsup_congr ((eventually_ge_atTop 1).mono fun n hn ↦ by rw [hsub_eq n hn]),
      Filter.limsup_eq (u := fun m : ℕ ↦ (((k : ℝ) ^ (d + 1) * volNormSeq d h m : ℝ) : EReal))]
    exact le_sInf fun _ hb ↦ Filter.limsup_le_of_le (by isBoundedDefault) (hmul_top.eventually hb)
  have h_ge : (((k : ℝ) ^ (d + 1) : ℝ) : EReal) * arithVolFunctionalEReal d h ≤
      arithVolFunctionalEReal d kh := by
    rw [arithVolFunctionalEReal, arithVolFunctionalEReal, ← ereal_limsup_mul_const_left hkpow_pos]
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    induction y using EReal.rec with
    | bot => exact bot_le | top => exact absurd hy not_top_lt
    | coe r =>
      by_cases hr0 : r ≤ 0
      · exact (EReal.coe_le_coe_iff.mpr hr0).trans (by
          rw [← arithVolFunctionalEReal, (arithVolFunctional_compat_identities d _).2.2.2.2]
          exact GradedSectionLattice.arithSectionVolEReal_nonneg d
            (Eventually.of_forall fun n ↦ hnn (k * n)))
      · refine Filter.le_limsup_of_le (by isBoundedDefault) fun b hb ↦ ?_
        cases b using EReal.rec with
        | top => exact le_top
        | bot => obtain ⟨_, hn⟩ := hb.exists; exact absurd hn (not_le_of_gt (EReal.bot_lt_coe _))
        | coe B =>
          by_contra hBr; push Not at hBr; have hBr' : B < r := EReal.coe_lt_coe_iff.mp hBr
          have hbase : Tendsto rseq atTop (𝓝 1) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (show Tendsto (fun n : ℕ ↦ (1 : ℝ) + (k : ℝ) / (n : ℝ)) atTop (𝓝 1) by
                simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
                  (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)))
              ((eventually_ge_atTop k).mono fun n hn ↦ by
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hn)
                rw [one_le_div (div_pos hn_pos hk_pos), div_le_iff₀ hk_pos]
                exact_mod_cast (by have := Nat.div_add_mod n k; have := Nat.mod_lt n hk; nlinarith :
                  n ≤ (n / k + 1) * k))
              ((eventually_ge_atTop k).mono fun n hn ↦ by
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hn)
                have hle : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr
                  (by exact_mod_cast (by linarith [Nat.mul_div_le n k] : (n / k) * k ≤ n))
                rw [div_le_iff₀ (div_pos hn_pos hk_pos),
                  show (1 + (k : ℝ) / (n : ℝ)) * ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (k : ℝ) + 1 by
                    field_simp [hn_pos.ne', hk_pos.ne']]; push_cast; linarith)
          have hq_top : Tendsto (fun n : ℕ ↦ n / k + 1) atTop atTop := tendsto_atTop_atTop.mpr
            fun N ↦ ⟨k * N, fun n hn ↦ by
              have : N ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by linarith); omega⟩
          refine not_le_of_gt ((EReal.coe_lt_coe_iff.mpr (by linarith : (r + B) / 2 < r)).trans hy)
            (Filter.limsup_le_of_le (by isBoundedDefault) <| ((hq_top.eventually hb).and
              (((show Tendsto (fun n : ℕ ↦ rseq n ^ (d + 1) * B) atTop (𝓝 B) by
                simpa using (hbase.pow (d + 1)).mul_const B).eventually
                (gt_mem_nhds (by linarith : B < (r + B) / 2))).and (eventually_ge_atTop k))).mono
                fun n ⟨hqb, _hfac, hn_k⟩ ↦ ?_)
          rw [EReal.coe_le_coe_iff]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hn_k)
          have hq_pos : (0 : ℝ) < ((n / k + 1 : ℕ) : ℝ) := by positivity
          have hstep : (k : ℝ) ^ (d + 1) * volNormSeq d h n ≤
              rseq n ^ (d + 1) * volNormSeq d kh (n / k + 1) := by
            rw [volNormSeq, volNormSeq, show rseq n ^ (d + 1) * (kh (n / k + 1) /
                (((n / k + 1 : ℕ) : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ))) = (k : ℝ) ^ (d + 1) *
                (kh (n / k + 1) / ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ))) by
              dsimp only [rseq]; rw [div_pow, div_pow]
              field_simp [hn_pos.ne', hk_pos.ne', hq_pos.ne', hfac_pos.ne']]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hmono (by
              have := Nat.div_add_mod n k; have := Nat.mod_lt n hk; nlinarith)) (by positivity))
              hkpow_pos.le
          have hB : rseq n ^ (d + 1) * volNormSeq d kh (n / k + 1) ≤ rseq n ^ (d + 1) * B :=
            mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hqb)
              (pow_nonneg (div_nonneg hq_pos.le (div_nonneg hn_pos.le hk_pos.le)) (d + 1))
          linarith
  have hereal := le_antisymm h_le h_ge; refine ⟨hereal, fun ⟨M, hM⟩ ↦ ?_⟩
  have hlb : ∀ g : ℕ → ℝ, (∀ n, 0 ≤ g n) → atTop.IsBoundedUnder (· ≥ ·) (volNormSeq d g) :=
    fun g hg ↦ ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
      div_nonneg (hg n) (by positivity))⟩
  rw [arithVolFunctionalEReal_eq_coe ⟨M, hM⟩ (hlb h hnn),
    arithVolFunctionalEReal_eq_coe ⟨(k : ℝ) ^ (d + 1) * M, eventually_map.mpr <|
      ((eventually_ge_atTop 1).and (hmul_top.eventually (eventually_map.mp hM))).mono
        fun n ⟨hn, hMn⟩ ↦ by rw [hsub_eq n hn]; exact mul_le_mul_of_nonneg_left hMn hkpow_pos.le⟩
      (hlb kh fun n ↦ hnn (k * n)), ← EReal.coe_mul] at hereal
  exact EReal.coe_eq_coe_iff.mp hereal
/-- **Superadditivity of the Arithmetic Volume Functional**: if `volNormSeq d h₁ → v₁` and
`h₁ n + h₂ n ≤ h₃ n` eventually with `0 ≤ h₂ n`, then `v₁ + vol(h₂) ≤ vol(h₃)`. -/
theorem arithVolFunctional_superadd {d : ℕ} {h₁ h₂ h₃ : ℕ → ℝ} {v₁ : ℝ}
    (h1 : Tendsto (volNormSeq d h₁) atTop (𝓝 v₁))
    (hsum : ∀ᶠ n : ℕ in atTop, h₁ n + h₂ n ≤ h₃ n) (h2_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ h₂ n) :
    (v₁ : EReal) + arithVolFunctionalEReal d h₂ ≤ arithVolFunctionalEReal d h₃ ∧
      (atTop.IsBoundedUnder (· ≤ ·) (volNormSeq d h₃) →
        arithVolFunctional d h₁ + arithVolFunctional d h₂ ≤ arithVolFunctional d h₃) := by
  have hvol_add : ∀ᶠ n : ℕ in atTop, volNormSeq d h₁ n + volNormSeq d h₂ n ≤ volNormSeq d h₃ n :=
    hsum.mono fun n hn ↦ by
      rw [volNormSeq, volNormSeq, volNormSeq, ← add_div]
      exact div_le_div_of_nonneg_right hn (by positivity)
  have hereal : (v₁ : EReal) + arithVolFunctionalEReal d h₂ ≤ arithVolFunctionalEReal d h₃ := by
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    induction y using EReal.rec with
    | bot => exact bot_le | top => exact absurd hy not_top_lt
    | coe r =>
      have hr_lt : ((r - v₁ : ℝ) : EReal) < arithVolFunctionalEReal d h₂ := by
        cases hV2 : arithVolFunctionalEReal d h₂ using EReal.rec with
        | bot => rw [hV2, EReal.add_bot] at hy; exact absurd hy (not_lt_of_ge bot_le)
        | top => exact EReal.coe_lt_top _
        | coe v2 =>
          rw [hV2, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
      obtain ⟨z, hz1, hz2⟩ := exists_between hr_lt
      cases z using EReal.rec with
      | bot => exact absurd hz1 (not_lt_of_ge bot_le) | top => exact absurd hz2 not_top_lt
      | coe c =>
        have hc_gt : r - v₁ < c := EReal.coe_lt_coe_iff.mp hz1
        have hfreq2 : ∃ᶠ n : ℕ in atTop, c < volNormSeq d h₂ n :=
          (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hz2).mono fun _ hn ↦
            EReal.coe_lt_coe_iff.mp hn
        exact Filter.le_limsup_of_frequently_le ((hfreq2.and_eventually
          ((h1.eventually (lt_mem_nhds (by linarith : v₁ - (c - (r - v₁)) / 2 < v₁))).and
            hvol_add)).mono fun _ ⟨_, _, _⟩ ↦ EReal.coe_le_coe_iff.mpr (by linarith))
          (by isBoundedDefault)
  refine ⟨hereal, fun ⟨M₃, hM₃⟩ ↦ ?_⟩
  have h1_ev := h1.eventually (lt_mem_nhds (by linarith : v₁ - 1 < v₁))
  rw [arithVolFunctionalEReal_eq_coe ⟨M₃ - (v₁ - 1), eventually_map.mpr <|
      (h1_ev.and ((eventually_map.mp hM₃).and hvol_add)).mono fun _ ⟨_, _, _⟩ ↦ by linarith⟩
    ⟨0, eventually_map.mpr <| h2_nn.mono fun _ hn ↦ div_nonneg hn (by positivity)⟩,
    arithVolFunctionalEReal_eq_coe ⟨M₃, hM₃⟩ ⟨v₁ - 1, eventually_map.mpr <|
      (h1_ev.and (h2_nn.and hvol_add)).mono fun _ ⟨_, h2n, _⟩ ↦
        by linarith [show 0 ≤ volNormSeq d h₂ _ from div_nonneg h2n (by positivity)]⟩,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hereal
  rwa [show arithVolFunctional d h₁ = v₁ from h1.limsup_eq]
/-- **Continuity under Ample Perturbation** (Moriwaki 2009): any nef-monotone, degree-`(d + 1)`
positively homogeneous `V : P → ℝ` is continuous along `ε ↦ L + ε • A` at `ε = 0`. -/
theorem tendsto_amplePerturb_of_monotone_homog {d : ℕ} {P PK : Type*}
    [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
    (S : ArakelovIntersectionPairing d P PK) (V : P → ℝ)
    (hmono : ∀ {X Y : P}, Y - X ∈ S.nefCone → V X ≤ V Y)
    (hhom : ∀ {t : ℝ} {X : P}, 0 < t → V (t • X) = t ^ (d + 1) * V X)
    {L A : P} {c : ℝ} (hc : 0 < c) (hA : A ∈ S.nefCone) (hdom : c • L - A ∈ S.nefCone) :
    Tendsto (fun ε : ℝ ↦ V (amplePerturb L A ε)) (𝓝 0) (𝓝 (V L)) := by
  have hnhds : Set.Ioo (-(1 / (2 * c))) (1 / (2 * c)) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr (by positivity)) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (by fun_prop : Continuous fun ε : ℝ ↦ (1 - c * |ε|) ^ (d + 1) * V L).tendsto 0)
    (by simpa using (by fun_prop : Continuous fun ε : ℝ ↦ (1 + c * |ε|) ^ (d + 1) * V L).tendsto 0)
    ?_ ?_
  · filter_upwards [hnhds] with ε hε
    have ht : 0 < 1 - c * |ε| := by
      have h1 := mul_lt_mul_of_pos_left (abs_lt.mpr hε) hc
      rw [mul_one_div, show c / (2 * c) = 1 / 2 by field_simp [hc.ne']] at h1; linarith
    rw [← hhom ht]; refine hmono ?_
    rw [show amplePerturb L A ε - (1 - c * |ε|) • L = |ε| • (c • L - A) + (ε + |ε|) • A by
      rw [amplePerturb]; module]
    exact S.nefCone.add_mem (S.smul_mem_nefCone_of_nonneg hdom (abs_nonneg ε))
      (S.smul_mem_nefCone_of_nonneg hA (by linarith [neg_abs_le ε]))
  · filter_upwards [hnhds] with ε _
    rw [← hhom (by positivity : 0 < 1 + c * |ε|)]; refine hmono ?_
    rw [show (1 + c * |ε|) • L - amplePerturb L A ε = |ε| • (c • L - A) + (|ε| - ε) • A by
      rw [amplePerturb]; module]
    exact S.nefCone.add_mem (S.smul_mem_nefCone_of_nonneg hdom (abs_nonneg ε))
      (S.smul_mem_nefCone_of_nonneg hA (sub_nonneg.mpr (le_abs_self ε)))
/-- Graded arithmetic Hilbert–Samuel ring coupling an `ArakelovIntersectionPairing d P PK`
at `bundle : P` with a `GradedHermitianSectionRing K d V` over `K`. -/
structure ArithHilbertSamuelRing (K : Type*) [Field K] [NumberField K] (d : ℕ)
    (P PK : Type*) [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)] where
  /-- Ambient arithmetic intersection pairing and nef cone. -/
  pairing : ArakelovIntersectionPairing d P PK
  /-- Graded adelic Hermitian section ring realizing $H^0(\mathcal{X}, n\overline{L})$. -/
  ring : GradedHermitianSectionRing K d V
  /-- Hermitian line-bundle class $\overline{L} \in P$. -/
  bundle : P
  /-- Subexponential $L^2$-to-sup distortion $\log C_n / n \to 0$. -/
  distort_subexp : Tendsto (fun n : ℕ ↦ Real.log (ring.distort n) / (n : ℝ)) atTop (𝓝 0)
  /-- Compatibility of leading section-space rank coefficient with generic-fiber degree. -/
  leadRank_eq : ring.leadRankCoeff = pairing.genericDeg bundle
  /-- Arithmetic Hilbert–Samuel asymptotic formula for $\widehat{\chi}(H^0_n)$. -/
  chiHat_asymp : Tendsto (volNormSeq d (fun n ↦ (ring.H0 n).chiHat)) atTop
    (𝓝 (pairing.selfIntersection bundle))
namespace ArithHilbertSamuelRing
variable {K : Type*} [Field K] [NumberField K] {d : ℕ} {P PK : Type*}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
variable {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
variable [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
/-- **Arithmetic Hilbert–Samuel Compatibility** with `arakelovDeg`, Riemann–Roch, and volume. -/
theorem arakelovDeg_riemannRoch_and_h0Hat_asymp (H : ArithHilbertSamuelRing K d P PK V) :
    Tendsto (volNormSeq d (fun n ↦ (H.ring.H0 n).arakelovDeg)) atTop
        (𝓝 (H.pairing.selfIntersection H.bundle)) ∧
      Tendsto (volNormSeq d (fun n ↦ (H.ring.H0 n).h0Hat - (H.ring.H0 n).h1Hat)) atTop
        (𝓝 (H.pairing.selfIntersection H.bundle)) ∧
      (H.pairing.selfIntersection H.bundle : EReal) ≤
        Filter.liminf (fun n : ℕ ↦ (H.ring.arithVolSeq n : EReal)) atTop ∧
      (H.pairing.selfIntersection H.bundle : EReal) ≤ H.ring.arithVolEReal ∧
      (Tendsto (volNormSeq d (fun n ↦ (H.ring.H0 n).h1Hat)) atTop (𝓝 0) →
        Tendsto (volNormSeq d (fun n ↦ (H.ring.H0 n).h0Hat)) atTop
            (𝓝 (H.pairing.selfIntersection H.bundle)) ∧
          arithVolFunctional d (fun n ↦ (H.ring.H0 n).h0Hat) =
            H.pairing.selfIntersection H.bundle) := by
  let A : ℝ := H.ring.leadRankCoeff / (d.factorial : ℝ) + H.ring.rankErrConst
  let cD : ℝ := (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiff : Tendsto (fun n : ℕ ↦ volNormSeq d (fun k ↦ (H.ring.H0 k).arakelovDeg) n -
      volNormSeq d (fun k ↦ (H.ring.H0 k).chiHat) n) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, volNormSeq, volNormSeq, ← sub_div, (H.ring.H0 n).arakelovDeg_def,
        add_sub_cancel_left, div_div_eq_mul_div, abs_div, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hfac_pos, abs_of_pos (pow_pos hn_pos _)]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (H.ring.rank_le_linear_pow hn) (abs_nonneg _)) hfac_pos.le)
        (pow_pos hn_pos _).le).trans_eq ?_
      dsimp only [A, cD]; rw [pow_succ]
      field_simp [hn_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos d)).ne'])
      (tendsto_const_div_atTop_nhds_zero_nat (((d + 1).factorial : ℝ) * A * |cD|))
  have hdeg : Tendsto (volNormSeq d (fun n ↦ (H.ring.H0 n).arakelovDeg)) atTop
      (𝓝 (H.pairing.selfIntersection H.bundle)) := by simpa using hdiff.add H.chiHat_asymp
  have hrr : Tendsto (volNormSeq d (fun n ↦ (H.ring.H0 n).h0Hat - (H.ring.H0 n).h1Hat)) atTop
      (𝓝 (H.pairing.selfIntersection H.bundle)) := H.chiHat_asymp.congr fun n ↦ by
    rw [volNormSeq, volNormSeq, (H.ring.H0 n).h0Hat_sub_h1Hat_eq_chiHat]
  have hliminf : (H.pairing.selfIntersection H.bundle : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (H.ring.arithVolSeq n : EReal)) atTop := by
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    induction y using EReal.rec with
    | bot => exact bot_le | top => exact absurd hy not_top_lt
    | coe r =>
      exact H.ring.liminf_arithVolSeq_ge_of_arakelovDeg_lower H.distort_subexp <|
        ((hdeg.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mp hy))).and
          (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            rw [volNormSeq, lt_div_iff₀ (by positivity)] at hn; rw [zero_mul, zero_mul, sub_zero]
            linarith [show r * ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)) =
              r / ((d + 1).factorial : ℝ) * (n : ℝ) ^ (d + 1) by ring]
  refine ⟨hdeg, hrr, hliminf, hliminf.trans Filter.liminf_le_limsup, fun hh1 ↦ ?_⟩
  have hlim : Tendsto (volNormSeq d (fun n ↦ (H.ring.H0 n).h0Hat)) atTop
      (𝓝 (H.pairing.selfIntersection H.bundle)) :=
    (by simpa using hrr.add hh1 : Tendsto (fun n ↦ volNormSeq d (fun k ↦ (H.ring.H0 k).h0Hat -
      (H.ring.H0 k).h1Hat) n + volNormSeq d (fun k ↦ (H.ring.H0 k).h1Hat) n) atTop
      (𝓝 (H.pairing.selfIntersection H.bundle))).congr fun n ↦ by
        rw [volNormSeq, volNormSeq, volNormSeq, ← add_div, sub_add_cancel]
  exact ⟨hlim, hlim.limsup_eq⟩
end ArithHilbertSamuelRing
end HilbertSamuelAndVolume

/-! ### Section 3: Yuan's Arithmetic Siu Inequality and Yuan–Zhang Perturbation Corollaries -/
section YuanSiuAndPerturbations
variable {K : Type*} [Field K] [NumberField K] {d : ℕ} {P PK : Type*}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
variable {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
variable [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
private theorem multilinear_add_smul_tendsto (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ)
    (u v : Fin (d + 1) → P) : Tendsto (fun ε : ℝ ↦ B (fun i ↦ u i + ε • v i)) (𝓝 0) (𝓝 (B u)) := by
  have hexp : ∀ ε : ℝ, B (fun i ↦ u i + ε • v i) =
      ∑ s : Finset (Fin (d + 1)), ε ^ s.card * B (fun i ↦ if i ∈ s then v i else u i) := fun ε ↦ by
    rw [show (fun i ↦ u i + ε • v i) = fun i ↦ ε • v i + u i by ext i; rw [add_comm],
      pairing_add_eq_sum_finset]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show (fun i ↦ if i ∈ s then ε • v i else u i) =
      fun i ↦ (if i ∈ s then ε else 1) • (if i ∈ s then v i else u i) by ext i; split_ifs <;> simp,
      B.map_smul_univ, smul_eq_mul]; simp
  simp_rw [hexp]; have hval : (∑ s : Finset (Fin (d + 1)),
      (0 : ℝ) ^ s.card * B (fun i ↦ if i ∈ s then v i else u i)) = B u :=
    (Finset.sum_eq_single ∅ (fun s _ hs ↦ by
      rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ ∅) h)).trans (by simp)
  simpa [hval] using (by fun_prop : Continuous fun ε : ℝ ↦
    ∑ s : Finset (Fin (d + 1)), ε ^ s.card * B (fun i ↦ if i ∈ s then v i else u i)).tendsto 0
/-- Continuity of Yuan's Siu difference under diagonal ample perturbation `ε ↦ (L+εA, M+εA)`. -/
theorem ArakelovIntersectionPairing.tendsto_siuDiff_amplePerturb
    (S : ArakelovIntersectionPairing d P PK) (L M A : P) :
    Tendsto (fun ε : ℝ ↦ S.siuDiff (amplePerturb L A ε) (amplePerturb M A ε))
      (𝓝 0) (𝓝 (S.siuDiff L M)) := by
  have hmix : Tendsto (fun ε : ℝ ↦ S.mixedIntersection (amplePerturb L A ε) (amplePerturb M A ε))
      (𝓝 0) (𝓝 (S.mixedIntersection L M)) :=
    (multilinear_add_smul_tendsto S.B (Fin.cons M (fun _ : Fin d ↦ L)) (fun _ ↦ A)).congr fun ε ↦ by
      rw [S.mixedIntersection_eq, amplePerturb, amplePerturb]
      congr 1; ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  exact ((S.selfIntersection_superadd_and_tendsto_amplePerturb L M A).2).sub
    (hmix.const_mul ((d + 1 : ℕ) : ℝ))
/-- **Genuine Ample Arithmetic Siu Inequality from Hilbert–Samuel + Divisor Filtration**
(Yuan 2008, Theorem 2.2, ample stage — ZERO assumed Siu conclusion). -/
theorem yuan_siu_of_hilbertSamuel_and_filtration (H : ArithHilbertSamuelRing K d P PK V)
    {G_grp Q_grp : ℕ → ℕ → Type*} [∀ m j, AddCommGroup (G_grp m j)]
    [∀ m j, AddCommGroup (Q_grp m j)]
    (F : ArithmeticSiuBigness.AmpleDivisorFiltration d G_grp Q_grp) (M : P)
    (hdom : ∀ᶠ m : ℕ in atTop, H.ring.logSupSmallSectionCount m ≤ F.ambientH0Seq m)
    (hquot : Tendsto F.rescaledQuotBound atTop (𝓝 (H.pairing.mixedIntersection H.bundle M))) :
    (H.pairing.siuDiff H.bundle M : EReal) ≤ arithVolFunctionalEReal d F.diffH0Seq ∧
      (atTop.IsBoundedUnder (· ≤ ·) (volNormSeq d F.diffH0Seq) →
        H.pairing.siuDiff H.bundle M ≤ arithVolFunctional d F.diffH0Seq) ∧
      (0 < H.pairing.siuDiff H.bundle M → GradedSectionLattice.IsArithBig d F.diffH0Seq ∧
        ∃ α > 0, ∃ᶠ m : ℕ in atTop,
          Real.exp (α * (m : ℝ) ^ (d + 1)) ≤ ((F.smallSec m m).card : ℝ)) := by
  have hamb : (H.pairing.selfIntersection H.bundle : EReal) ≤ Filter.liminf
      (fun m : ℕ ↦ ((FiltrationPigeonhole.volScale d m * F.ambientH0Seq m : ℝ) : EReal)) atTop :=
    H.arakelovDeg_riemannRoch_and_h0Hat_asymp.2.2.1.trans (Filter.liminf_le_liminf <|
      hdom.mono fun m hm ↦ by
        have hseq : H.ring.arithVolSeq m =
            H.ring.logSupSmallSectionCount m / ((m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)) := rfl
        rw [EReal.coe_le_coe_iff, hseq, FiltrationPigeonhole.volScale_def, div_div_eq_mul_div,
          div_mul_eq_mul_div, mul_comm]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) (by positivity))
  have hstep : ∀ᶠ m in atTop, F.ambientH0Seq m -
      ∑ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) - 0 ≤ F.diffH0Seq m :=
    Eventually.of_forall fun m ↦ by
      rw [sub_zero]; exact FiltrationPigeonhole.log_card_filtration_ge_sub_sum (F.incl m)
        (F.incl_injective m) (F.restrict m) (F.exact m) (F.smallSec m) (F.quotSec m)
        (F.maps_to_quot m) (F.fiber_diff_mem m) (F.smallSec_zero_pos m) (F.quotSec_pos m)
  have hsiu_ereal : (H.pairing.siuDiff H.bundle M : EReal) ≤
      arithVolFunctionalEReal d F.diffH0Seq := by
    have hraw := FiltrationPigeonhole.ereal_siu_limsup_ge d hamb
      ((funext F.rescaledQuotBound_apply) ▸ hquot)
      (by simp only [zero_div, tendsto_const_nhds] :
        Tendsto (fun m : ℕ ↦ (0 : ℝ) / (m : ℝ) ^ (d + 1)) atTop (𝓝 0))
      (Eventually.of_forall fun m j hj ↦ F.log_quotSec_le m j (Finset.mem_range.mp hj)) hstep
    rw [(arithVolFunctional_compat_identities d F.diffH0Seq).2.2.2.2,
      GradedSectionLattice.arithSectionVolEReal_def]
    simpa only [H.pairing.siuDiff_eq, GradedSectionLattice.rescaledH0Seq_apply,
      Nat.cast_add, Nat.cast_one] using hraw
  refine ⟨hsiu_ereal, fun hub ↦ ?_, fun hpos ↦ ?_⟩
  · have hlb : atTop.IsBoundedUnder (· ≥ ·) (volNormSeq d F.diffH0Seq) := ⟨0, eventually_map.mpr
      (Eventually.of_forall fun m ↦ div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
        (F.diffSec_card_pos m))) (by positivity))⟩
    rwa [arithVolFunctionalEReal_eq_coe hub hlb, EReal.coe_le_coe_iff] at hsiu_ereal
  · have hbig : GradedSectionLattice.IsArithBig d F.diffH0Seq := by
      rw [GradedSectionLattice.isArithBig_iff, ← (arithVolFunctional_compat_identities d _).2.2.2.2]
      exact (EReal.coe_pos.mpr hpos).trans_le hsiu_ereal
    obtain ⟨α, hα, hfreq⟩ :=
      (GradedSectionLattice.isArithBig_iff_exists_pos_frequently_ge d F.diffH0Seq).mp hbig
    refine ⟨hbig, α, hα, hfreq.mono fun m hlog ↦ ?_⟩
    simpa [ArithmeticSiuBigness.AmpleDivisorFiltration.diffH0Seq_apply,
      Real.exp_log (Nat.cast_pos.mpr (F.diffSec_card_pos m))] using Real.exp_le_exp.mpr hlog
/-- **Yuan's General Nef Arithmetic Siu Inequality via Ample Perturbation** (Yuan 2008, Thm 2.2). -/
theorem yuan_nef_siu_of_ample_filtrations (S : ArakelovIntersectionPairing d P PK)
    (h_diff : P → ℕ → ℝ) (A : P) {L M : P}
    (V_eps : ∀ ε : ℝ, 0 < ε → ℕ → Type*) [∀ ε hε n, AddCommGroup (V_eps ε hε n)]
    [∀ ε hε n, Module K (V_eps ε hε n)] [∀ ε hε n, Module (𝓞 K) (V_eps ε hε n)]
    [∀ ε hε n, IsScalarTower (𝓞 K) K (V_eps ε hε n)]
    (H_eps : ∀ ε (hε : 0 < ε), ArithHilbertSamuelRing K d P PK (V_eps ε hε))
    (G_eps Q_eps : ∀ ε : ℝ, 0 < ε → ℕ → ℕ → Type*) [∀ ε hε m j, AddCommGroup (G_eps ε hε m j)]
    [∀ ε hε m j, AddCommGroup (Q_eps ε hε m j)]
    (F_eps : ∀ ε (hε : 0 < ε),
      ArithmeticSiuBigness.AmpleDivisorFiltration d (G_eps ε hε) (Q_eps ε hε))
    (hpair : ∀ ε (hε : 0 < ε), (H_eps ε hε).pairing = S)
    (hbundle : ∀ ε (hε : 0 < ε), (H_eps ε hε).bundle = amplePerturb L A ε)
    (hdom : ∀ ε (hε : 0 < ε), ∀ᶠ m : ℕ in atTop,
      (H_eps ε hε).ring.logSupSmallSectionCount m ≤ (F_eps ε hε).ambientH0Seq m)
    (hquot : ∀ ε (hε : 0 < ε), Tendsto (F_eps ε hε).rescaledQuotBound atTop
      (𝓝 (S.mixedIntersection (amplePerturb L A ε) (amplePerturb M A ε))))
    (hdiff_dom : ∀ ε (hε : 0 < ε), ∀ᶠ m : ℕ in atTop, (F_eps ε hε).diffH0Seq m ≤ h_diff (L - M) m) :
    (S.siuDiff L M : EReal) ≤ arithVolFunctionalEReal d (h_diff (L - M)) ∧
      (0 < S.siuDiff L M → GradedSectionLattice.IsArithBig d (h_diff (L - M)) ∧
        ∃ α > 0, ∃ᶠ m : ℕ in atTop, α * (m : ℝ) ^ (d + 1) ≤ h_diff (L - M) m) := by
  have htend : Tendsto (fun n : ℕ ↦ ((S.siuDiff (amplePerturb L A (1 / ((n : ℝ) + 1)))
      (amplePerturb M A (1 / ((n : ℝ) + 1))) : ℝ) : EReal)) atTop (𝓝 (S.siuDiff L M : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
      ((S.tendsto_siuDiff_amplePerturb L M A).comp
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hsiu_nef : (S.siuDiff L M : EReal) ≤ arithVolFunctionalEReal d (h_diff (L - M)) :=
    le_of_tendsto htend (Eventually.of_forall fun n ↦ by
      let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
      have hsiu := (yuan_siu_of_hilbertSamuel_and_filtration (H_eps ε hε) (F_eps ε hε)
        (amplePerturb M A ε) (hdom ε hε) (by rw [hpair ε hε, hbundle ε hε]; exact hquot ε hε)).1
      rw [hpair ε hε, hbundle ε hε] at hsiu; refine hsiu.trans ?_
      rw [(arithVolFunctional_compat_identities d _).2.2.2.2,
        (arithVolFunctional_compat_identities d _).2.2.2.2]
      exact GradedSectionLattice.arithSectionVolEReal_mono d (hdiff_dom ε hε))
  refine ⟨hsiu_nef, fun hpos ↦ ?_⟩
  have hbig : GradedSectionLattice.IsArithBig d (h_diff (L - M)) := by
    rw [GradedSectionLattice.isArithBig_iff, ← (arithVolFunctional_compat_identities d _).2.2.2.2]
    exact (EReal.coe_pos.mpr hpos).trans_le hsiu_nef
  exact ⟨hbig, (GradedSectionLattice.isArithBig_iff_exists_pos_frequently_ge d _).mp hbig⟩
namespace ArakelovIntersectionPairing
/-- Exact constant-metric twist formula on the right slot of Yuan's Siu difference. -/
theorem siuDiff_twist_right (S : ArakelovIntersectionPairing d P PK) (L M : P) (c : ℝ) :
    S.siuDiff L (S.twist M c) = S.siuDiff L M - ((d + 1 : ℕ) : ℝ) * c * S.genericDeg L := by
  let g : Fin (d + 1) → P := Fin.cons M (fun _ : Fin d ↦ L)
  have hmix : S.mixedIntersection L (S.twist M c) =
      S.mixedIntersection L M + c * S.genericDeg L := by
    rw [S.mixedIntersection_eq, show Fin.cons (S.twist M c) (fun _ : Fin d ↦ L) =
      Function.update g 0 (g 0 + S.constTwist c) from funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
      pairing_update_add_constTwist S.isPairing, S.mixedIntersection_eq, S.genericDeg_eq,
      MultilinearMap.evalDiag_apply]; rfl
  rw [S.siuDiff_eq, S.siuDiff_eq, hmix]; ring
/-- **Yuan–Zhang Small-Perturbation & Moriwaki Twist-Threshold Bigness Corollaries**. -/
theorem yuan_zhang_small_perturbation_and_twist_big (S : ArakelovIntersectionPairing d P PK)
    {L M : P} (hL : L ∈ S.nefCone) (hM : M ∈ S.nefCone) (hbig : 0 < S.selfIntersection L) :
    (∀ {t : ℝ}, ((d + 1 : ℕ) : ℝ) * t * S.mixedIntersection L M < S.selfIntersection L →
        0 < S.siuDiff L (t • M)) ∧
      (∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, 0 < S.siuDiff L (t • M)) ∧
      (∀ {c : ℝ}, ((d + 1 : ℕ) : ℝ) * S.mixedIntersection L M - S.selfIntersection L <
          ((d + 1 : ℕ) : ℝ) * c * S.genericDeg L → 0 < S.siuDiff L (S.twist M (-c))) := by
  have h1 : ∀ {t : ℝ}, ((d + 1 : ℕ) : ℝ) * t * S.mixedIntersection L M < S.selfIntersection L →
      0 < S.siuDiff L (t • M) := fun ht ↦ by
    rw [S.siuDiff_eq, S.mixedIntersection_eq, S.map_cons_smul]
    rw [S.mixedIntersection_eq] at ht; linarith
  refine ⟨h1, ?_, fun {c} hc ↦ by rw [S.siuDiff_twist_right L M (-c), S.siuDiff_eq]; linarith⟩
  have hmix_nn : 0 ≤ S.mixedIntersection L M :=
    (S.nefCone_pairing_and_mixedPair L M).2.2.2.2.1 ▸
      (S.nefCone_pairing_and_mixedPair L M).2.2.2.2.2 hL hM d
  let δ : ℝ := S.selfIntersection L / (2 * ((d + 1 : ℕ) : ℝ) * (S.mixedIntersection L M + 1))
  have hden : 0 < 2 * ((d + 1 : ℕ) : ℝ) * (S.mixedIntersection L M + 1) := by positivity
  refine ⟨δ, div_pos hbig hden, fun t ht ↦ h1 ?_⟩
  have hmul : ((d + 1 : ℕ) : ℝ) * t * S.mixedIntersection L M ≤
      ((d + 1 : ℕ) : ℝ) * δ * (S.mixedIntersection L M + 1) := by
    nlinarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) (d + 1)]
  linarith [show ((d + 1 : ℕ) : ℝ) * δ * (S.mixedIntersection L M + 1) =
    S.selfIntersection L / 2 by dsimp only [δ]; field_simp [hden.ne']]
/-- **Pure-Algebraic Arithmetic Surface (`d = 1`) Siu Volume Lower Bound**. -/
theorem surface_siu_vol_ge (S : ArakelovIntersectionPairing 1 P PK) {L M : P} (hM : M ∈ S.nefCone)
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt 1 S.B (L - M) r Λ K) :
    S.siuDiff L M ≤ arithVolFunctional 1 (fun m ↦ h0Hat (Λ m) (K m)) ∧
      (0 < S.siuDiff L M → ∀ᶠ m in atTop,
        ∃ s : EuclideanSpace ℝ (Fin (r m)), s ∈ smallSectionSet (Λ m) (K m) ∧ s ≠ 0) := by
  have hM_nn : 0 ≤ S.selfIntersection M := evalDiag_nonneg_of_mem_arithNefCone S.isNefCone hM
  have hdiff : S.selfIntersection (L - M) = S.siuDiff L M + S.selfIntersection M := by
    have heq := surface_sub_evalDiag_eq S.isPairing.isSymmetric L M
    rw [show S.B ![L, M] = S.mixedIntersection L M by
      rw [show ![L, M] = Fin.cons M (fun _ : Fin 1 ↦ L) ∘ Equiv.swap (0 : Fin 2) 1 by
        ext i; fin_cases i <;> rfl, S.isPairing.apply_comp, S.mixedIntersection_eq]] at heq
    rw [S.selfIntersection_eq, S.siuDiff_eq, S.selfIntersection_eq, S.selfIntersection_eq]
    push_cast; linarith
  have hvol : arithVolFunctional 1 (fun m ↦ h0Hat (Λ m) (K m)) = S.selfIntersection (L - M) := by
    rw [(arithVolFunctional_compat_identities 1 _).2.2.1,
      arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHS, S.selfIntersection_eq]
  exact ⟨by linarith, fun hpos ↦ eventually_exists_nonzero_smallSection_of_evalDiag_pos hHS
    (by rw [← S.selfIntersection_eq]; linarith)⟩
end ArakelovIntersectionPairing
end YuanSiuAndPerturbations

/-! ### Section 4: Asymptotic Dual-Lattice Slope Comparison with Integrable Cusp Error -/
section DualLatticeSlopeComparison
variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
/-- **Exact Dual and Serre-Dual Euler Characteristic Identities** via `HermitianDuality`. -/
theorem chiHat_serreDual_and_dual (E : HermitianLattice K V) :
    E.serreDual.chiHat = -E.chiHat ∧
      E.dual.chiHat = -E.chiHat - (E.rank : ℝ) * Real.log |(NumberField.discr K : ℝ)| ∧
      (0 < E.rank → E.dual.chiHat / (E.rank : ℝ) =
        -E.muHat - (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  have hdual : E.dual.chiHat = -E.chiHat - (E.rank : ℝ) * Real.log |(NumberField.discr K : ℝ)| := by
    rw [HermitianLattice.chiHat_def, HermitianLattice.chiHat_def, E.covolume_dual,
      Real.log_div (pow_pos hΔ _).ne' E.covolume_pos.ne', Real.log_pow]; ring
  refine ⟨by rw [HermitianLattice.chiHat_def, HermitianLattice.chiHat_def, E.covolume_serreDual,
      Real.log_inv, neg_neg], hdual, fun hrk ↦ ?_⟩
  rw [hdual, HermitianLattice.muHat_def, HermitianLattice.arakelovDeg_def]
  field_simp [Nat.cast_ne_zero.mpr hrk.ne']; ring
/-- Explicit finite-$n$ error envelope for dual-lattice slope comparison. -/
@[expose] noncomputable def dualSlopeErrBound (d : ℕ) (c₀ v₀ C_rk C_chi eps : ℝ) (n : ℕ) : ℝ :=
  (2 / c₀) * (((d.factorial : ℝ) * C_chi) * (Real.log ((n : ℝ) + 2) / (n : ℝ)) +
    eps / ((d + 1 : ℕ) : ℝ) +
    (|v₀| / (((d + 1 : ℕ) : ℝ) * c₀)) * ((d.factorial : ℝ) * C_rk / (n : ℝ)))
/-- **Non-Asymptotic Finite-$n$ Dual-Lattice Slope Comparison with Explicit Cusp Error**. -/
theorem finite_n_dual_chiHat_slope_error {d : ℕ} (hd : 1 ≤ d)
    {c₀ v₀ C_rk C_chi eps_cusp : ℝ} (hc₀ : 0 < c₀) {n : ℕ} (hn : 1 ≤ n)
    (hmargin : (d.factorial : ℝ) * C_rk / (n : ℝ) ≤ c₀ / 2) (E : HermitianLattice K V)
    (hrk_err : |(E.rank : ℝ) - (c₀ / (d.factorial : ℝ)) * (n : ℝ) ^ d| ≤ C_rk * (n : ℝ) ^ (d - 1))
    (hchi_err : |E.chiHat - (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1)| ≤
      C_chi * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) +
        eps_cusp * ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ))) :
    0 < E.rank ∧
      |E.serreDual.chiHat / ((n : ℝ) * (E.rank : ℝ)) - (-(v₀ / (((d + 1 : ℕ) : ℝ) * c₀)))| ≤
        dualSlopeErrBound d c₀ v₀ C_rk C_chi eps_cusp n ∧
      |E.dual.chiHat / ((n : ℝ) * (E.rank : ℝ)) - (-(v₀ / (((d + 1 : ℕ) : ℝ) * c₀)))| ≤
        dualSlopeErrBound d c₀ v₀ C_rk C_chi eps_cusp n +
          |Real.log (|(NumberField.discr K : ℝ)|)| / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hpowd_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
  let R : ℝ := (d.factorial : ℝ) * (E.rank : ℝ) / (n : ℝ) ^ d
  have hR_err : |R - c₀| ≤ (d.factorial : ℝ) * C_rk / (n : ℝ) := by
    rw [show R - c₀ = (d.factorial : ℝ) * ((E.rank : ℝ) - (c₀ / (d.factorial : ℝ)) * (n : ℝ) ^ d) /
        (n : ℝ) ^ d by dsimp only [R]; field_simp [hfac_pos.ne', hpowd_pos.ne'],
      abs_div, abs_mul, abs_of_pos hfac_pos, abs_of_pos hpowd_pos]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrk_err hfac_pos.le) hpowd_pos.le).trans_eq ?_
    rw [show (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hd]]
    field_simp [hn_pos.ne', (pow_pos hn_pos (d - 1)).ne']
  have hR_ge : c₀ / 2 ≤ R := by linarith [(abs_le.mp hR_err).1]
  have hR_pos : 0 < R := lt_of_lt_of_le (half_pos hc₀) hR_ge
  have hrk_r : 0 < (E.rank : ℝ) :=
    (mul_pos_iff_of_pos_left hfac_pos).mp ((div_pos_iff_of_pos_right hpowd_pos).mp hR_pos)
  let Q : ℝ := (d.factorial : ℝ) * E.chiHat / (n : ℝ) ^ (d + 1)
  have hQ_err : |Q - v₀ / ((d + 1 : ℕ) : ℝ)| ≤ ((d.factorial : ℝ) * C_chi) *
      (Real.log ((n : ℝ) + 2) / (n : ℝ)) + eps_cusp / ((d + 1 : ℕ) : ℝ) := by
    have hfac1 : (((d + 1).factorial : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [show Q - v₀ / ((d + 1 : ℕ) : ℝ) = (d.factorial : ℝ) *
        (E.chiHat - (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1)) / (n : ℝ) ^ (d + 1) by
        dsimp only [Q]; rw [hfac1]; field_simp [hfac_pos.ne', hd1_pos.ne', (pow_pos hn_pos _).ne'],
      abs_div, abs_mul, abs_of_pos hfac_pos, abs_of_pos (pow_pos hn_pos (d + 1))]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hchi_err hfac_pos.le)
      (pow_pos hn_pos (d + 1)).le).trans_eq ?_
    rw [hfac1, pow_succ]; field_simp [hfac_pos.ne', hd1_pos.ne', hn_pos.ne', hpowd_pos.ne']
  have hcore : |E.chiHat / ((n : ℝ) * (E.rank : ℝ)) - v₀ / (((d + 1 : ℕ) : ℝ) * c₀)| ≤
      dualSlopeErrBound d c₀ v₀ C_rk C_chi eps_cusp n := by
    rw [dualSlopeErrBound, show E.chiHat / ((n : ℝ) * (E.rank : ℝ)) -
        v₀ / (((d + 1 : ℕ) : ℝ) * c₀) =
        ((Q - v₀ / ((d + 1 : ℕ) : ℝ)) - (v₀ / (((d + 1 : ℕ) : ℝ) * c₀)) * (R - c₀)) / R by
      dsimp only [Q, R]; rw [pow_succ]
      field_simp [hn_pos.ne', hrk_r.ne', hfac_pos.ne', hpowd_pos.ne', hd1_pos.ne', hc₀.ne']; ring,
      abs_div, abs_of_pos hR_pos, div_eq_inv_mul]
    exact mul_le_mul ((inv_anti₀ (half_pos hc₀) hR_ge).trans_eq (by field_simp [hc₀.ne']))
      ((abs_sub _ _).trans <| by
        rw [abs_mul, abs_div, abs_of_pos (mul_pos hd1_pos hc₀)]
        exact add_le_add hQ_err (mul_le_mul_of_nonneg_left hR_err (by positivity)))
      (abs_nonneg _) (by positivity)
  obtain ⟨hserre_eq, hdual_eq, _⟩ := chiHat_serreDual_and_dual E
  refine ⟨by exact_mod_cast hrk_r, by rwa [hserre_eq, neg_div,
    show -(E.chiHat / ((n : ℝ) * (E.rank : ℝ))) - (-(v₀ / (((d + 1 : ℕ) : ℝ) * c₀))) =
      -(E.chiHat / ((n : ℝ) * (E.rank : ℝ)) - v₀ / (((d + 1 : ℕ) : ℝ) * c₀)) by ring, abs_neg],
    ?_⟩
  rw [show E.dual.chiHat / ((n : ℝ) * (E.rank : ℝ)) - (-(v₀ / (((d + 1 : ℕ) : ℝ) * c₀))) =
    -(E.chiHat / ((n : ℝ) * (E.rank : ℝ)) - v₀ / (((d + 1 : ℕ) : ℝ) * c₀)) -
      Real.log (|(NumberField.discr K : ℝ)|) / (n : ℝ) by
    rw [hdual_eq]; field_simp [hn_pos.ne', hrk_r.ne']; ring]
  exact (abs_sub _ _).trans <| by
    rw [abs_neg, abs_div, abs_of_pos hn_pos]; exact add_le_add hcore le_rfl
/-- **Asymptotic Dual-Lattice Slope Limit under Vanishing Cusp Error** ($\varepsilon \to 0$). -/
theorem tendsto_dual_chiHat_slope_of_cusp_error {d : ℕ}
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
    (G : GradedHermitianSectionRing K d V) (hd : 1 ≤ d) (hc₀ : 0 < G.leadRankCoeff)
    {v₀ C_chi : ℝ} {eps_cusp : ℕ → ℝ} (heps_zero : Tendsto eps_cusp atTop (𝓝 0))
    (hchi : ∀ᶠ n : ℕ in atTop,
      |(G.H0 n).chiHat - (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1)| ≤
        C_chi * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) +
          eps_cusp n * ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ))) :
    Tendsto (fun n : ℕ ↦ (G.H0 n).dual.chiHat / ((n : ℝ) * ((G.H0 n).rank : ℝ)))
        atTop (𝓝 (-(v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff)))) ∧
      Tendsto (fun n : ℕ ↦ (G.H0 n).serreDual.chiHat / ((n : ℝ) * ((G.H0 n).rank : ℝ)))
        atTop (𝓝 (-(v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff)))) ∧
      Tendsto (fun n : ℕ ↦ (G.H0 n).dual.muHat / (n : ℝ))
        atTop (𝓝 (-(v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff)))) := by
  let c₀ : ℝ := G.leadRankCoeff; let L : ℝ := -(v₀ / (((d + 1 : ℕ) : ℝ) * c₀))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ 3 * (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have h1 := (show Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      ).comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa only [Function.comp_apply, mul_zero] using h1.const_mul (3 : ℝ)
    exact squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Real.log_nonneg (by linarith))
      (Nat.cast_nonneg n)) ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ (by linarith), show 3 * (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) * (n : ℝ) =
        Real.log ((n : ℝ) + 2) * (3 * (n : ℝ) / ((n : ℝ) + 2)) by ring]
      exact le_mul_of_one_le_right (Real.log_nonneg (by linarith))
        ((one_le_div (by linarith)).mpr (by linarith))) htop
  have herrS : Tendsto (fun n : ℕ ↦ dualSlopeErrBound d c₀ v₀ G.rankErrConst C_chi (eps_cusp n) n)
      atTop (𝓝 0) := by
    simpa only [dualSlopeErrBound, mul_zero, add_zero, zero_div] using
      (((hlog.const_mul ((d.factorial : ℝ) * C_chi)).add
        (heps_zero.div_const ((d + 1 : ℕ) : ℝ))).add
        ((tendsto_const_div_atTop_nhds_zero_nat ((d.factorial : ℝ) * G.rankErrConst)).const_mul
          (|v₀| / (((d + 1 : ℕ) : ℝ) * c₀)))).const_mul (2 / c₀)
  have hev := hchi.and ((((tendsto_const_div_atTop_nhds_zero_nat
      ((d.factorial : ℝ) * G.rankErrConst)).eventually (gt_mem_nhds (half_pos hc₀))).mono
      fun _ h ↦ h.le).and (eventually_ge_atTop 1))
  have herrD : Tendsto (fun n : ℕ ↦ dualSlopeErrBound d c₀ v₀ G.rankErrConst C_chi (eps_cusp n) n +
      |Real.log (|(NumberField.discr K : ℝ)|)| / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using herrS.add
      (tendsto_const_div_atTop_nhds_zero_nat |Real.log (|(NumberField.discr K : ℝ)|)|)
  have hdual : Tendsto (fun n : ℕ ↦ (G.H0 n).dual.chiHat /
      ((n : ℝ) * ((G.H0 n).rank : ℝ))) atTop (𝓝 L) := by
    simpa only [zero_add] using ((squeeze_zero_norm' (hev.mono fun n ⟨h1, h2, h3⟩ ↦ by
      rw [Real.norm_eq_abs]; exact (finite_n_dual_chiHat_slope_error hd hc₀ h3 h2 (G.H0 n)
        (G.rank_growth n h3) h1).2.2) herrD).add_const L).congr (fun _ ↦ sub_add_cancel _ _)
  refine ⟨hdual, by
      simpa only [zero_add] using ((squeeze_zero_norm' (hev.mono fun n ⟨h1, h2, h3⟩ ↦ by
        rw [Real.norm_eq_abs]; exact (finite_n_dual_chiHat_slope_error hd hc₀ h3 h2 (G.H0 n)
          (G.rank_growth n h3) h1).2.1) herrS).add_const L).congr (fun _ ↦ sub_add_cancel _ _),
    ?_⟩
  exact (show Tendsto (fun n : ℕ ↦ (G.H0 n).dual.chiHat / ((n : ℝ) * ((G.H0 n).rank : ℝ)) +
        ((1 / 2 : ℝ) * Real.log (|(NumberField.discr K : ℝ)|)) / (n : ℝ)) atTop (𝓝 L) by
      simpa only [add_zero] using hdual.add (tendsto_const_div_atTop_nhds_zero_nat
        ((1 / 2 : ℝ) * Real.log (|(NumberField.discr K : ℝ)|)))).congr'
    (hev.mono fun n ⟨h1, h2, h3⟩ ↦ by
      dsimp only; have hrk := (finite_n_dual_chiHat_slope_error hd hc₀ h3 h2 (G.H0 n)
        (G.rank_growth n h3) h1).1
      rw [HermitianLattice.muHat_dual, show (G.H0 n).dual.chiHat / ((n : ℝ) * ((G.H0 n).rank : ℝ)) =
        ((G.H0 n).dual.chiHat / ((G.H0 n).rank : ℝ)) / (n : ℝ) by rw [div_div, mul_comm],
        (chiHat_serreDual_and_dual (G.H0 n)).2.2 hrk]
      field_simp [(show (0 : ℝ) < (n : ℝ) by exact_mod_cast h3).ne']; ring)
/-- **Dual-Lattice Slope Limit for Any `ArithHilbertSamuelRing`**. -/
theorem ArithHilbertSamuelRing.tendsto_dual_chiHat_and_muHat_slope {d : ℕ} {P PK : Type*}
    [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
    (H : ArithHilbertSamuelRing K d P PK V) (hd : 1 ≤ d)
    (hdeg : 0 < H.pairing.genericDeg H.bundle) :
    Tendsto (fun n : ℕ ↦ (H.ring.H0 n).dual.chiHat / ((n : ℝ) * ((H.ring.H0 n).rank : ℝ)))
        atTop (𝓝 (-(H.pairing.selfIntersection H.bundle /
          (((d + 1 : ℕ) : ℝ) * H.pairing.genericDeg H.bundle)))) ∧
      Tendsto (fun n : ℕ ↦ (H.ring.H0 n).dual.muHat / (n : ℝ))
        atTop (𝓝 (-(H.pairing.selfIntersection H.bundle /
          (((d + 1 : ℕ) : ℝ) * H.pairing.genericDeg H.bundle)))) := by
  let v₀ : ℝ := H.pairing.selfIntersection H.bundle
  let eps : ℕ → ℝ := fun n ↦ |volNormSeq d (fun k ↦ (H.ring.H0 k).chiHat) n - v₀|
  have hres := tendsto_dual_chiHat_slope_of_cusp_error H.ring hd (H.leadRank_eq ▸ hdeg)
    (by simpa [eps, v₀] using (H.chiHat_asymp.sub (tendsto_const_nhds (x := v₀))).abs)
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      let D : ℝ := (n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)
      have hD : 0 < D := by dsimp only [D]; positivity
      rw [zero_mul, zero_mul, zero_add]; exact le_of_eq <| (show |(H.ring.H0 n).chiHat -
          (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1)| =
          |((H.ring.H0 n).chiHat / D - v₀) * D| by
        congr 1; dsimp only [D]; field_simp [hn_pos.ne', hfac_pos.ne']).trans
        (by rw [abs_mul, abs_of_pos hD]; rfl))
  rw [H.leadRank_eq] at hres; exact ⟨hres.1, hres.2.2⟩
/-- **Dual-Lattice Slope Comparison with Integrable Logarithmic Cusp-Singularity Potential**. -/
theorem dual_chiHat_slope_with_integrable_log_cusp_perturbation {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {lambda₁ : Z → ℝ}
    (hmeas : Measurable lambda₁) (hpos : ∀ᵐ z ∂μ, 0 < lambda₁ z)
    {r α C_pack : ℝ} (hr : 0 < r) (hα : 0 < α) (hC : 1 ≤ C_pack)
    (htail : ∀ t ∈ Set.Ioc 0 r, μ {z : Z | lambda₁ z ≤ t} ≤ ENNReal.ofReal (C_pack * (t / r) ^ α))
    {d : ℕ} {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
    (G : GradedHermitianSectionRing K d V) (hd : 1 ≤ d) (hc₀ : 0 < G.leadRankCoeff)
    {v₀ C_chi : ℝ} {phi : ℕ → Z → ℝ} {A_cusp B_cusp : ℕ → ℝ}
    (hphi_meas : ∀ n, AEStronglyMeasurable (phi n) μ)
    (hA_nn : ∀ n, 0 ≤ A_cusp n) (hB_nn : ∀ n, 0 ≤ B_cusp n)
    (hdom : ∀ n, ∀ᵐ z ∂μ, |phi n z| ≤ A_cusp n + B_cusp n * max 0 (Real.log (r / lambda₁ z)))
    (hchi : ∀ᶠ n : ℕ in atTop,
      |(G.H0 n).chiHat - (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1)| ≤
        C_chi * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) +
          |∫ z, phi n z ∂μ| * ((n : ℝ) ^ d / ((d + 1).factorial : ℝ)))
    (hAB_zero : Tendsto (fun n : ℕ ↦ (A_cusp n + B_cusp n) / (n : ℝ)) atTop (𝓝 0)) :
    (∀ n, Integrable (phi n) μ) ∧
      (∀ n, |∫ z, phi n z ∂μ| ≤ A_cusp n + B_cusp n * ((1 + Real.log C_pack) / α)) ∧
      Tendsto (fun n : ℕ ↦ (G.H0 n).dual.chiHat / ((n : ℝ) * ((G.H0 n).rank : ℝ)))
        atTop (𝓝 (-(v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff)))) := by
  have hpot : ∀ n, Integrable (phi n) μ ∧
      |∫ z, phi n z ∂μ| ≤ A_cusp n + B_cusp n * ((1 + Real.log C_pack) / α) := fun n ↦
    let hp := hodgePetersson_potential_integrable_and_l1_bound μ hmeas hpos (hphi_meas n)
      hr hα hC (hB_nn n) htail (hdom n)
    ⟨hp.1, hp.2.2.1⟩
  let K_c : ℝ := (1 + Real.log C_pack) / α
  let eps_c : ℕ → ℝ := fun n ↦ (A_cusp n + B_cusp n * K_c) / (n : ℝ)
  have hmaj : Tendsto (fun n : ℕ ↦ max 1 K_c * ((A_cusp n + B_cusp n) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hAB_zero.const_mul (max 1 K_c)
  have heps_zero : Tendsto eps_c atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (add_nonneg (hA_nn n) (mul_nonneg (hB_nn n)
      (div_nonneg (by linarith [Real.log_nonneg hC]) hα.le))) (Nat.cast_nonneg n)) (fun n ↦ by
      dsimp only [eps_c]; rw [← mul_div_assoc (max 1 K_c)]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) n)
      linarith [le_mul_of_one_le_left (hA_nn n) (le_max_left 1 K_c),
        mul_le_mul_of_nonneg_right (le_max_right 1 K_c) (hB_nn n)]) hmaj
  exact ⟨fun n ↦ (hpot n).1, fun n ↦ (hpot n).2,
    (tendsto_dual_chiHat_slope_of_cusp_error G hd hc₀ heps_zero
      ((hchi.and (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [show eps_c n * ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)) =
          (A_cusp n + B_cusp n * K_c) * ((n : ℝ) ^ d / ((d + 1).factorial : ℝ)) by
          dsimp only [eps_c]; rw [pow_succ]; field_simp [hn_pos.ne', hfac_pos.ne']]
        exact hn.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (hpot n).2 (by positivity))))).1⟩
end DualLatticeSlopeComparison

/-! ### Section 5: Concrete Ground Realizations and Drop-One Sharpness Counterexamples -/
section ConcreteRealizationsAndSharpness
/-- Arithmetic Picard space $\mathbb{R}\overline{H}_1 \oplus \mathbb{R}\overline{H}_2 \oplus
\mathbb{R}\overline{\mathcal{O}}(1)$ on $\mathbb{P}^1 \times \mathbb{P}^1$. -/
abbrev P1ProdP1Pic : Type := ℝ × ℝ × ℝ
/-- Generic-fiber Picard space on $\mathbb{P}^1_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}}$. -/
abbrev P1ProdP1GenericPic : Type := ℝ × ℝ
/-- Concrete `ArakelovIntersectionPairing 2` on $\mathbb{P}^1 \times \mathbb{P}^1$. -/
@[expose] def p1ProdP1IntersectionPairing (h : ℝ) (hh : 0 ≤ h) :
    ArakelovIntersectionPairing 2 P1ProdP1Pic P1ProdP1GenericPic where
  B := let h01 : (0 : Fin 3) ≠ 1 := Fin.zero_ne_one
    let h02 : (0 : Fin 3) ≠ 2 := fun h0 ↦ Nat.zero_ne_add_one 1 (congrArg Fin.val h0)
    let h12 : (1 : Fin 3) ≠ 2 := fun h0 ↦ Nat.zero_ne_add_one 0 (Nat.succ.inj (congrArg Fin.val h0))
    let h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun ⟨k, hk⟩ ↦ by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    { toFun := fun x ↦ h * ((x 0).1 * (x 1).1 * (x 2).2.1 + (x 0).1 * (x 1).2.1 * (x 2).1 +
        (x 0).2.1 * (x 1).1 * (x 2).1 + (x 0).2.1 * (x 1).2.1 * (x 2).1 +
        (x 0).2.1 * (x 1).1 * (x 2).2.1 + (x 0).1 * (x 1).2.1 * (x 2).2.1) +
        (x 0).2.2 * ((x 1).1 * (x 2).2.1 + (x 1).2.1 * (x 2).1) +
        (x 1).2.2 * ((x 0).1 * (x 2).2.1 + (x 0).2.1 * (x 2).1) +
        (x 2).2.2 * ((x 0).1 * (x 1).2.1 + (x 0).2.1 * (x 1).1)
      map_update_add' := fun _ i _ _ ↦ by
        rcases h3 i with rfl | rfl | rfl <;> simp only [Function.update_self,
          Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h12,
          Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
          Function.update_of_ne h12.symm, Prod.fst_add, Prod.snd_add] <;> ring
      map_update_smul' := fun _ i _ _ ↦ by
        rcases h3 i with rfl | rfl | rfl <;> simp only [Function.update_self,
          Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h12,
          Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
          Function.update_of_ne h12.symm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply] <;> ring }
  BK := let h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
    let h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨k, hk⟩ ↦ by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
    { toFun := fun x ↦ (x 0).1 * (x 1).2 + (x 0).2 * (x 1).1
      map_update_add' := fun _ i _ _ ↦ by
        rcases h2 i with rfl | rfl <;> simp only [Function.update_self, Function.update_of_ne h01,
          Function.update_of_ne h01.symm, Prod.fst_add, Prod.snd_add] <;> ring
      map_update_smul' := fun _ i _ _ ↦ by
        rcases h2 i with rfl | rfl <;> simp only [Function.update_self, Function.update_of_ne h01,
          Function.update_of_ne h01.symm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply] <;> ring }
  res := { toFun := fun x ↦ (x.1, x.2.1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  constTwist :=
    { toFun := fun c ↦ (0, 0, c), map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  conjInv := LinearEquiv.refl ℝ P1ProdP1Pic
  nefCone := ⟨{x : P1ProdP1Pic | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2},
    fun _ ht _ hx ↦ ⟨mul_nonneg ht.le hx.1, mul_nonneg ht.le hx.2.1, mul_nonneg ht.le hx.2.2⟩,
    fun _ hx _ hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, add_nonneg hx.2.2 hy.2.2⟩⟩
  isPairing := by
    refine ⟨?_, ?_, fun _ ↦ rfl, fun c L ↦ ?_⟩
    · rw [MultilinearMap.isSymmetric_iff]; intro σ x
      change h * _ + _ + _ + _ = h * _ + _ + _ + _; dsimp only [Function.comp_apply]
      have h01 : σ 0 ≠ σ 1 := fun h0 ↦ by have := σ.injective h0; cases this
      have h02 : σ 0 ≠ σ 2 := fun h0 ↦ by have := σ.injective h0; cases this
      have h12 : σ 1 ≠ σ 2 := fun h0 ↦ by have := σ.injective h0; cases this
      have h2 : (⟨2, by omega⟩ : Fin (2 + 1)) = 2 := rfl
      generalize σ 0 = i0 at h01 h02 ⊢; generalize σ 1 = i1 at h01 h12 ⊢
      generalize σ 2 = i2 at h02 h12 ⊢; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
        first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 |
          exact rfl | (simp only [Fin.zero_eta, Fin.mk_one, h2]; ring)
    · rw [MultilinearMap.isSymmetric_iff]; intro σ x
      change (x (σ 0)).1 * (x (σ 1)).2 + (x (σ 0)).2 * (x (σ 1)).1 =
        (x 0).1 * (x 1).2 + (x 0).2 * (x 1).1
      have h01 : σ 0 ≠ σ 1 := fun h0 ↦ by have := σ.injective h0; cases this
      generalize σ 0 = i0 at h01 ⊢; generalize σ 1 = i1 at h01 ⊢; fin_cases i0 <;> fin_cases i1 <;>
        first | exact absurd rfl h01 | exact rfl | (simp only [Fin.zero_eta, Fin.mk_one]; ring)
    · change h * (0 * _ * _ + 0 * _ * _ + 0 * _ * _ + 0 * _ * _ + 0 * _ * _ + 0 * _ * _) +
        c * ((L 0).1 * (L 1).2.1 + (L 0).2.1 * (L 1).1) + (L 0).2.2 * (0 * _ + 0 * _) +
        (L 1).2.2 * (0 * _ + 0 * _) = c * ((L 0).1 * (L 1).2.1 + (L 0).2.1 * (L 1).1); ring
  isNefCone := ⟨fun _ hc ↦ ⟨le_rfl, le_rfl, hc⟩,
    fun _ hL ↦ add_nonneg (mul_nonneg (hL 0).1 (hL 1).2.1) (mul_nonneg (hL 0).2.1 (hL 1).1),
    fun _ hL ↦ by change 0 ≤ h * _ + _ + _ + _; have ⟨_, _, _⟩ := hL 0; have ⟨_, _, _⟩ := hL 1
                  have ⟨_, _, _⟩ := hL 2; positivity⟩
  conjInv_involutive := fun _ ↦ rfl
  B_conjInv := fun _ ↦ rfl
  conjInv_constTwist := fun _ ↦ rfl
  conjInv_mem_nefCone := fun hx ↦ hx
/-- Weil/toric (`h = 0`) arithmetic intersection pairing on $\mathbb{P}^1 \times \mathbb{P}^1$. -/
abbrev p1ProdP1Weil : ArakelovIntersectionPairing 2 P1ProdP1Pic P1ProdP1GenericPic :=
  p1ProdP1IntersectionPairing 0 le_rfl
/-- Exact self-intersection, mixed intersection, and generic degree on
$\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$. -/
theorem p1ProdP1_intersection_formulas (h : ℝ) (hh : 0 ≤ h) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    (p1ProdP1IntersectionPairing h hh).selfIntersection (a₁, b₁, c₁) =
        3 * a₁ * b₁ * (h * (a₁ + b₁) + 2 * c₁) ∧
      (p1ProdP1IntersectionPairing h hh).mixedIntersection (a₁, b₁, c₁) (a₂, b₂, c₂) =
        h * (a₁ ^ 2 * b₂ + 2 * a₁ * b₁ * a₂ + b₁ ^ 2 * a₂ + 2 * a₁ * b₁ * b₂) +
          2 * a₁ * b₁ * c₂ + 2 * c₁ * (a₁ * b₂ + b₁ * a₂) ∧
      (p1ProdP1IntersectionPairing h hh).genericDeg (a₁, b₁, c₁) = 2 * a₁ * b₁ := by
  have hc1 : Fin.cons (α := fun _ ↦ P1ProdP1Pic) (a₂, b₂, c₂)
    (fun _ : Fin 2 ↦ (a₁, b₁, c₁)) 1 = (a₁, b₁, c₁) := rfl
  have hc2 : Fin.cons (α := fun _ ↦ P1ProdP1Pic) (a₂, b₂, c₂)
    (fun _ : Fin 2 ↦ (a₁, b₁, c₁)) 2 = (a₁, b₁, c₁) := rfl
  refine ⟨by simp [p1ProdP1IntersectionPairing, ArakelovIntersectionPairing.selfIntersection_eq,
      MultilinearMap.evalDiag_apply]; ring,
    by simp [p1ProdP1IntersectionPairing, ArakelovIntersectionPairing.mixedIntersection_eq,
      Fin.cons_zero, hc1, hc2]; ring,
    by simp [p1ProdP1IntersectionPairing, ArakelovIntersectionPairing.genericDeg_eq,
      MultilinearMap.evalDiag_apply]; ring⟩
/-- Integral bihomogeneous small sections of bidegree `(n * a, n * b)` with Weil twist `c`. -/
@[expose] noncomputable def p1ProdP1SmallSectionSet (a b : ℤ) (c : ℝ) (n : ℕ) :
    Set (Fin (n * a.toNat + 1) × Fin (n * b.toNat + 1) → ℤ) :=
  if 0 ≤ a ∧ 0 ≤ b then {f | ∀ p, Real.exp (-(n : ℝ) * c) * |(f p : ℝ)| ≤ 1} else {0}
/-- Exact cardinality of `p1ProdP1SmallSectionSet a b c n`. -/
@[expose] noncomputable def p1ProdP1SmallSectionCount (a b : ℤ) (c : ℝ) (n : ℕ) : ℕ :=
  Set.ncard (p1ProdP1SmallSectionSet a b c n)
/-- Logarithmic small-section count on $\mathbb{P}^1 \times \mathbb{P}^1$. -/
noncomputable abbrev p1ProdP1LogSec (a b : ℤ) (c : ℝ) (n : ℕ) : ℝ :=
  Real.log (p1ProdP1SmallSectionCount a b c n : ℝ)
/-- Exact closed-form evaluation of `p1ProdP1SmallSectionCount a b c n`. -/
theorem p1ProdP1SmallSectionCount_eq (a b : ℤ) (c : ℝ) (n : ℕ) :
    p1ProdP1SmallSectionCount a b c n = if 0 ≤ a ∧ 0 ≤ b then
      (2 * Nat.floor (Real.exp ((n : ℝ) * c)) + 1) ^ ((n * a.toNat + 1) * (n * b.toNat + 1))
    else 1 := by
  rw [p1ProdP1SmallSectionCount, p1ProdP1SmallSectionSet]; split_ifs with hab
  · set R : ℝ := Real.exp ((n : ℝ) * c); have hR : 0 ≤ R := (Real.exp_pos _).le
    let S : Finset ℤ := Finset.Icc (-(Nat.floor R : ℤ)) (Nat.floor R : ℤ)
    have hmem : ∀ k : ℤ, Real.exp (-(n : ℝ) * c) * |(k : ℝ)| ≤ 1 ↔ k ∈ S := fun k ↦ by
      rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, div_le_one (Real.exp_pos _), Finset.mem_Icc,
        show |(k : ℝ)| = (k.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
        ← Nat.le_floor_iff hR]; constructor <;> intro hk <;> omega
    let I := Fin (n * a.toNat + 1) × Fin (n * b.toNat + 1)
    rw [show {f : I → ℤ | ∀ p, Real.exp (-(n : ℝ) * c) * |(f p : ℝ)| ≤ 1} =
        ((Fintype.piFinset (fun _ : I ↦ S) : Finset _) : Set _) by
        ext f; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, hmem],
      Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    congr 1; simp only [S, Int.card_Icc]; omega
  · rw [Set.ncard_singleton]
/-- **Exact Arithmetic Volume on $\mathbb{P}^1 \times \mathbb{P}^1$** ($6 a b c$ or $0$). -/
theorem tendsto_p1ProdP1_arithVol (a b : ℤ) (c : ℝ) :
    Tendsto (volNormSeq 2 (p1ProdP1LogSec a b c)) atTop
        (𝓝 (if 0 < a ∧ 0 < b ∧ 0 < c then 6 * (a : ℝ) * (b : ℝ) * c else 0)) ∧
      arithVolFunctional 2 (p1ProdP1LogSec a b c) =
        if 0 < a ∧ 0 < b ∧ 0 < c then 6 * (a : ℝ) * (b : ℝ) * c else 0 := by
  have hlim : Tendsto (volNormSeq 2 (p1ProdP1LogSec a b c)) atTop
      (𝓝 (if 0 < a ∧ 0 < b ∧ 0 < c then 6 * (a : ℝ) * (b : ℝ) * c else 0)) := by
    by_cases hab : 0 ≤ a ∧ 0 ≤ b
    · have ha_eq : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hab.1
      have hb_eq : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hab.2
      have hdeg_lim : Tendsto (fun n : ℕ ↦ (((n * a.toNat + 1) * (n * b.toNat + 1) : ℕ) : ℝ) /
          (n : ℝ) ^ 2) atTop (𝓝 ((a : ℝ) * (b : ℝ))) :=
        (show Tendsto (fun n : ℕ ↦ ((a : ℝ) + 1 / (n : ℝ)) * ((b : ℝ) + 1 / (n : ℝ))) atTop
            (𝓝 ((a : ℝ) * (b : ℝ))) by
          simpa using ((tendsto_const_nhds (x := (a : ℝ))).add
            (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).mul ((tendsto_const_nhds
              (x := (b : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)))).congr'
          ((eventually_ge_atTop 1).mono fun n hn ↦ by
            push_cast; rw [ha_eq, hb_eq]
            field_simp [(show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn).ne'])
      have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log ((2 * Nat.floor (Real.exp ((n : ℝ) * c)) + 1 :
          ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (max c 0)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (show Tendsto (fun n : ℕ ↦ max c 0 + Real.log 3 / (n : ℝ)) atTop (𝓝 (max c 0)) by
            simpa using (tendsto_const_nhds (x := max c 0)).add
              (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3)))
          ((eventually_ge_atTop 1).mono fun n hn ↦ by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [le_div_iff₀ hn_pos, max_mul_of_nonneg _ _ hn_pos.le, zero_mul, max_le_iff]
            refine ⟨?_, Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)⟩
            have hfl : Real.exp ((n : ℝ) * c) ≤ ((2 * Nat.floor (Real.exp ((n : ℝ) * c)) + 1 : ℕ) :
                ℝ) := by have := Nat.lt_floor_add_one (Real.exp ((n : ℝ) * c)); push_cast; linarith
            simpa [Real.log_exp, mul_comm] using Real.log_le_log (Real.exp_pos _) hfl)
          ((eventually_ge_atTop 1).mono fun n hn ↦ by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hl := Real.log_le_log (by positivity)
              (show ((2 * Nat.floor (Real.exp ((n : ℝ) * c)) + 1 : ℕ) : ℝ) ≤
                3 * Real.exp ((n : ℝ) * max c 0) by
                have h1 := Nat.floor_le (Real.exp_pos ((n : ℝ) * c)).le
                have h2 := Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left (le_max_left c 0) hn_pos.le)
                have h3 := Real.one_le_exp (mul_nonneg hn_pos.le (le_max_right c 0))
                push_cast; linarith)
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
            rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']; linarith)
      have hval : 6 * ((a : ℝ) * (b : ℝ)) * max c 0 =
          if 0 < a ∧ 0 < b ∧ 0 < c then 6 * (a : ℝ) * (b : ℝ) * c else 0 := by
        split_ifs with h
        · rw [max_eq_left h.2.2.le]; ring
        · by_cases hc : 0 < c
          · rcases (show a = 0 ∨ b = 0 by
              by_contra hne; push Not at hne
              exact h ⟨lt_of_le_of_ne hab.1 (Ne.symm hne.1),
                lt_of_le_of_ne hab.2 (Ne.symm hne.2), hc⟩) with rfl | rfl <;> simp
          · rw [max_eq_right (le_of_not_gt hc), mul_zero]
      refine (hval ▸ (hdeg_lim.const_mul 6).mul hlog_lim).congr'
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hc := p1ProdP1SmallSectionCount_eq a b c n; simp only [hab, and_self, ↓reduceIte] at hc
      rw [volNormSeq, p1ProdP1LogSec, hc, Nat.cast_pow, Real.log_pow,
        show ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 by norm_num]
      field_simp [(show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn).ne']; ring
    · simp only [show ¬ (0 < a ∧ 0 < b ∧ 0 < c) from fun h ↦ hab ⟨h.1.le, h.2.1.le⟩, ↓reduceIte]
      exact tendsto_const_nhds.congr fun n ↦ by
        have hc := p1ProdP1SmallSectionCount_eq a b c n; simp only [hab, ↓reduceIte] at hc
        rw [volNormSeq, p1ProdP1LogSec, hc, Nat.cast_one, Real.log_one, zero_div]
  exact ⟨hlim, hlim.limsup_eq⟩
/-- **Unconditional Hilbert–Samuel and Yuan Siu on $\mathbb{P}^1 \times \mathbb{P}^1$** (`h = 0`).
-/
theorem p1ProdP1_hilbertSamuel_and_yuan_siu {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hc₂ : 0 ≤ c₂) :
    let L : P1ProdP1Pic := ((a₁ : ℝ), (b₁ : ℝ), c₁)
    let M : P1ProdP1Pic := ((a₂ : ℝ), (b₂ : ℝ), c₂)
    arithVolFunctional 2 (p1ProdP1LogSec a₁ b₁ c₁) = p1ProdP1Weil.selfIntersection L ∧
      p1ProdP1Weil.siuDiff L M ≤
        arithVolFunctional 2 (p1ProdP1LogSec (a₁ - a₂) (b₁ - b₂) (c₁ - c₂)) := by
  intro L M
  have h12 := p1ProdP1_intersection_formulas 0 le_rfl (a₁ : ℝ) (b₁ : ℝ) c₁ (a₂ : ℝ) (b₂ : ℝ) c₂
  have hL : p1ProdP1Weil.selfIntersection L = 6 * (a₁ : ℝ) * (b₁ : ℝ) * c₁ := by
    dsimp [p1ProdP1Weil, L]; linarith [h12.1]
  have hM : p1ProdP1Weil.mixedIntersection L M =
      2 * (a₁ : ℝ) * (b₁ : ℝ) * c₂ + 2 * c₁ * ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) := by
    dsimp [p1ProdP1Weil, L, M]; linarith [h12.2.1]
  have ha₁r : (0 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁
  have hb₁r : (0 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁
  have ha₂r : (0 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂
  have hb₂r : (0 : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb₂
  refine ⟨?_, ?_⟩
  · rw [(tendsto_p1ProdP1_arithVol a₁ b₁ c₁).2, hL]; split_ifs with h
    · rfl
    · rcases (show a₁ = 0 ∨ b₁ = 0 ∨ c₁ = 0 by
        by_contra hne; push Not at hne
        exact h ⟨lt_of_le_of_ne ha₁ (Ne.symm hne.1), lt_of_le_of_ne hb₁ (Ne.symm hne.2.1),
          lt_of_le_of_ne hc₁ (Ne.symm hne.2.2)⟩) with rfl | rfl | rfl <;> simp
  · rw [(tendsto_p1ProdP1_arithVol (a₁ - a₂) (b₁ - b₂) (c₁ - c₂)).2,
      ArakelovIntersectionPairing.siuDiff_eq, hL, hM]; push_cast; split_ifs with h
    · nlinarith [mul_nonneg (mul_nonneg ha₂r hb₂r) (h.2.2 : 0 < c₁ - c₂).le,
        mul_nonneg (mul_nonneg ha₁r hb₂r) hc₂, mul_nonneg (mul_nonneg ha₂r hb₁r) hc₂]
    · rcases (show (a₁ : ℝ) ≤ (a₂ : ℝ) ∨ (b₁ : ℝ) ≤ (b₂ : ℝ) ∨ c₁ ≤ c₂ by
        by_contra hgt; push Not at hgt
        exact h ⟨sub_pos.mpr (by exact_mod_cast hgt.1), sub_pos.mpr (by exact_mod_cast hgt.2.1),
          sub_pos.mpr hgt.2.2⟩) with _ | _ | _
      · nlinarith [mul_nonneg hb₁r hc₁, mul_nonneg ha₁r (mul_nonneg hb₁r hc₂),
          mul_nonneg ha₁r (mul_nonneg hb₂r hc₁)]
      · nlinarith [mul_nonneg ha₁r hc₁, mul_nonneg ha₁r (mul_nonneg hb₁r hc₂),
          mul_nonneg ha₂r (mul_nonneg hb₁r hc₁)]
      · nlinarith [mul_nonneg ha₁r hb₁r, mul_nonneg ha₁r (mul_nonneg hb₂r hc₁),
          mul_nonneg ha₂r (mul_nonneg hb₁r hc₁)]
/-- **Concrete `0`-Binder Ground Realizations** on $\mathbb{P}^1$, $\mathbb{P}^2$,
$\mathbb{P}^1 \times \mathbb{P}^1$, and an integrable logarithmic cusp potential. -/
theorem siuMoriwaki_ground_realizations :
    (arithVolFunctional 1
        (fun m ↦ h0Hat (fubiniStudyMonomialLattice m) (euclideanUnitBall (m + 1))) = 1 / 2 ∧
      Tendsto (fun m : ℕ ↦ (arithEulerChar (ZLattice.dual (fubiniStudyMonomialLattice m)) volume /
        ((m + 1 : ℕ) : ℝ)) / (m : ℝ)) atTop (𝓝 (-(1 / 4 : ℝ)))) ∧
    ((projectiveArakelovPairing 2).selfIntersection (AmpleAsymptotics.fsArithHyperplane 2 1) =
        17 / 4 ∧ 0 < ProjectiveToricVolume.projArithSectionVol 2 (3 - 1) (2 - 0)) ∧
    ((p1ProdP1IntersectionPairing (1 / 2) (by norm_num)).selfIntersection (1, 1, 0) = 3 ∧
      (p1ProdP1IntersectionPairing (1 / 2) (by norm_num)).selfIntersection (2, 1, 1) = 21 ∧
      (p1ProdP1IntersectionPairing (1 / 2) (by norm_num)).mixedIntersection (2, 1, 1) (1, 0, 0) =
        9 / 2 ∧
      (p1ProdP1IntersectionPairing (1 / 2) (by norm_num)).siuDiff (2, 1, 1) (1, 0, 0) = 15 / 2) ∧
    (arithVolFunctional 2 (p1ProdP1LogSec 1 2 1) = 12 ∧
      p1ProdP1Weil.siuDiff (2, 2, 1) (1, 0, 0) = 12) ∧
    (Integrable (cuspLogPlus 1 (fun z : ℝ ↦ if z ∈ Set.Ioc (0 : ℝ) 1 then z else 1))
        unitIntervalProbMeasure ∧
      ∫ z, max 0 (Real.log (1 / (if z ∈ Set.Ioc (0 : ℝ) 1 then z else 1)))
        ∂unitIntervalProbMeasure ≤ 1) := by
  have _ := discreteTopology_fubiniStudyMonomialLattice
  have _ := isZLattice_fubiniStudyMonomialLattice
  have _ := isProbabilityMeasure_unitIntervalProbMeasure
  have hp1_dual : Tendsto (fun m : ℕ ↦ (arithEulerChar (ZLattice.dual
      (fubiniStudyMonomialLattice m)) volume / ((m + 1 : ℕ) : ℝ)) / (m : ℝ))
      atTop (𝓝 (-(1 / 4 : ℝ))) := by
    have hdeg1 : (projectiveArakelovPairing 1).genericDeg (fubiniStudyHyperplaneClass 1) = 1 := by
      change (chowGenericPairing 1 (truncatedComplexInt 2)).evalDiag
        (projectiveChern 2 (fubiniStudyHyperplaneClass 1)) = 1
      rw [chowGenericPairing_evalDiag, fubiniStudyHyperplaneClass_def,
        complexVol_projectiveHyperplaneClass (by omega)]
    have hrk1 : Tendsto (fun m : ℕ ↦ ((1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) / (m : ℝ) ^ 1)
        atTop (𝓝 ((projectiveArakelovPairing 1).genericDeg (fubiniStudyHyperplaneClass 1))) :=
      hdeg1 ▸ (show Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 1) by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).congr'
        ((eventually_ge_atTop 1).mono fun m hm ↦ by
          simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, Nat.cast_add]
          field_simp [(show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm).ne'])
    have hd := ((projectiveArakelovPairing 1).dual_arithEulerChar_slope_and_twist_bound
      hasArithHilbertSamuelAt_p1_fubiniStudy (by rw [hdeg1]; exact zero_lt_one) hrk1).1
    rw [show (projectiveArakelovPairing 1).selfIntersection (fubiniStudyHyperplaneClass 1) = 1 / 2
      from chowArithmeticPairing_fubiniStudyHyperplaneClass_one, hdeg1] at hd
    convert hd using 2; norm_num
  let f : ℝ → ℝ := fun z ↦ if z ∈ Set.Ioc (0 : ℝ) 1 then z else 1
  have hfs1 := (p1ProdP1_intersection_formulas (1 / 2) (by norm_num) 1 1 0 0 0 0).1
  have hfs2 := p1ProdP1_intersection_formulas (1 / 2) (by norm_num) 2 1 1 1 0 0
  have hwe2 := p1ProdP1_intersection_formulas 0 le_rfl 2 2 1 1 0 0
  exact ⟨⟨by rw [(arithVolFunctional_compat_identities 1 _).2.2.1]
             exact p1_fubiniStudy_volume_eq_selfIntersection.1.trans
               p1_fubiniStudy_volume_eq_selfIntersection.2, hp1_dual⟩,
    ⟨by linarith [(fubiniStudy_projective_arithVol_dimOne_dimTwo zero_lt_one).2.1.2],
      (yuan_bigness_projective_realization (d := 2) (by omega)
        (by rw [ProjectiveToricVolume.isProjNef_def]; norm_num)
        (by rw [ProjectiveToricVolume.isProjNef_def]; norm_num) (by norm_num)).1⟩,
    ⟨by linarith, by linarith [hfs2.1], by linarith [hfs2.2.1],
      by rw [ArakelovIntersectionPairing.siuDiff_eq]; push_cast; linarith [hfs2.1, hfs2.2.1]⟩,
    ⟨by rw [(tendsto_p1ProdP1_arithVol 1 2 1).2]; norm_num,
      by rw [ArakelovIntersectionPairing.siuDiff_eq]; push_cast; linarith [hwe2.1, hwe2.2.1]⟩,
    by
      simpa [f, Real.log_one] using integrable_and_integral_cuspLogPlus_le_of_tail_bound
        unitIntervalProbMeasure (Measurable.ite measurableSet_Ioc measurable_id measurable_const)
        (Eventually.of_forall fun z ↦ by
          split_ifs with hz <;> first | exact hz.1 | exact zero_lt_one)
        zero_lt_one zero_lt_one le_rfl (fun t _ ↦ by
          have hsub : {z : ℝ | f z ≤ t} ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) t := fun z ⟨h1, h2⟩ ↦
            ⟨h2.1, by have h1' : (if z ∈ Set.Ioc (0 : ℝ) 1 then z else 1) ≤ t := h1
                      simp only [h2, ↓reduceIte] at h1'; exact h1'⟩
          have hmeas : unitIntervalProbMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) := rfl
          rw [hmeas, Measure.restrict_apply' measurableSet_Ioc, div_one, one_mul, Real.rpow_one]
          exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ioc, sub_zero]))⟩
/-- **Concrete Drop-One Sharpness Counterexamples** (factor `d + 1`, drop-nefness disproofs). -/
theorem siuMoriwaki_drop_one_sharpness :
    (∀ κ : ℝ, κ < 3 → (2, 2, 1) ∈ p1ProdP1Weil.nefCone ∧ (1, 0, 0) ∈ p1ProdP1Weil.nefCone ∧
        arithVolFunctional 2 (p1ProdP1LogSec (2 - 1) (2 - 0) (1 - 0)) = 12 ∧
        arithVolFunctional 2 (p1ProdP1LogSec (2 - 1) (2 - 0) (1 - 0)) <
          p1ProdP1Weil.selfIntersection (2, 2, 1) -
            κ * p1ProdP1Weil.mixedIntersection (2, 2, 1) (1, 0, 0)) ∧
    ((1, 1, 0) ∈ p1ProdP1Weil.nefCone ∧ (1, 1, -1) ∉ p1ProdP1Weil.nefCone ∧
      arithVolFunctional 2 (p1ProdP1LogSec (1 - 1) (1 - 1) (0 - (-1))) = 0 ∧
      p1ProdP1Weil.siuDiff (1, 1, 0) (1, 1, -1) = 6 ∧
      arithVolFunctional 2 (p1ProdP1LogSec (1 - 1) (1 - 1) (0 - (-1))) <
        p1ProdP1Weil.siuDiff (1, 1, 0) (1, 1, -1)) ∧
    ((1, 1, -1) ∉ p1ProdP1Weil.nefCone ∧ arithVolFunctional 2 (p1ProdP1LogSec 1 1 (-1)) = 0 ∧
      p1ProdP1Weil.selfIntersection (1, 1, -1) = -6 ∧
      arithVolFunctional 2 (p1ProdP1LogSec 1 1 (-1)) ≠ p1ProdP1Weil.selfIntersection (1, 1, -1)) ∧
    ((1, 1, 1) ∈ p1ProdP1Weil.nefCone ∧ (0, 0, -2) ∉ p1ProdP1Weil.nefCone ∧
      p1ProdP1Weil.selfIntersection ((1, 1, 1) + (0, 0, -2)) <
        p1ProdP1Weil.selfIntersection (1, 1, 1) + p1ProdP1Weil.selfIntersection (0, 0, -2)) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ κ : ℝ, κ < (d + 1 : ℝ) →
      ProjectiveToricVolume.projArithSectionVol d (1 - 0) (1 - 1) <
        arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
          (ProjectiveToricVolume.projTwistedBundle d 1 1) -
        κ * projectiveArithDeg (d + 1) 0
          (ProjectiveToricVolume.projTwistedBundle d 1 1 ^ d *
            ProjectiveToricVolume.projTwistedBundle d 0 1)) := by
  refine ⟨?_, ?_, ?_, ?_, fun d hd κ hκ ↦ (sharp_yuan_siu_factor_projective hd hκ).2.2.2.2.2⟩
  · intro κ hκ; have h2 := p1ProdP1_intersection_formulas 0 le_rfl 2 2 1 1 0 0
    have hvol : arithVolFunctional 2 (p1ProdP1LogSec (2 - 1) (2 - 0) (1 - 0)) = 12 := by
      rw [(tendsto_p1ProdP1_arithVol (2 - 1) (2 - 0) (1 - 0)).2]; norm_num
    refine ⟨by change (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1; norm_num,
      by change (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0; norm_num, hvol, ?_⟩
    rw [hvol, show p1ProdP1Weil.selfIntersection (2, 2, 1) = 24 by linarith [h2.1],
      show p1ProdP1Weil.mixedIntersection (2, 2, 1) (1, 0, 0) = 4 by linarith [h2.2.1]]; linarith
  · have h2 := p1ProdP1_intersection_formulas 0 le_rfl 1 1 0 1 1 (-1)
    have hvol : arithVolFunctional 2 (p1ProdP1LogSec (1 - 1) (1 - 1) (0 - (-1))) = 0 := by
      rw [(tendsto_p1ProdP1_arithVol (1 - 1) (1 - 1) (0 - (-1))).2]; norm_num
    have hsiu : p1ProdP1Weil.siuDiff (1, 1, 0) (1, 1, -1) = 6 := by
      rw [ArakelovIntersectionPairing.siuDiff_eq]; push_cast; linarith [h2.1, h2.2.1]
    exact ⟨by change (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0; norm_num,
      fun h ↦ by change (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ -1 at h; linarith,
      hvol, hsiu, by linarith⟩
  · have h1 := (p1ProdP1_intersection_formulas 0 le_rfl 1 1 (-1) 0 0 0).1
    have hvol : arithVolFunctional 2 (p1ProdP1LogSec 1 1 (-1)) = 0 := by
      rw [(tendsto_p1ProdP1_arithVol 1 1 (-1)).2]; norm_num
    exact ⟨fun h ↦ by change (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ -1 at h; linarith,
      hvol, by linarith, by linarith⟩
  · have h1 := (p1ProdP1_intersection_formulas 0 le_rfl 1 1 1 0 0 0).1
    have h2 := (p1ProdP1_intersection_formulas 0 le_rfl 0 0 (-2) 0 0 0).1
    have h3 := (p1ProdP1_intersection_formulas 0 le_rfl 1 1 (-1) 0 0 0).1
    exact ⟨by change (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1; norm_num,
      fun h ↦ by change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ -2 at h; linarith, by
        rw [show ((1, 1, 1) + (0, 0, -2) : P1ProdP1Pic) = (1, 1, -1) by ext <;> norm_num]; linarith⟩
end ConcreteRealizationsAndSharpness
end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
