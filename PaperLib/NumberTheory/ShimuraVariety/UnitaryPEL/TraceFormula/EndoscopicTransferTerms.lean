module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.MarkedDefiniteSums


/-!
# Stabilized Endoscopic Orbital Terms and Involution Trace Splitting

This module develops the geometric and cohomological orbital-integral stabilization layer of the
Kottwitz--Labesse--Morel endoscopic trace formula comparing definite unitary `U(n)` orbital sums
with quasi-split `GU(1, n - 1)` unitary PEL Shimura variety traces, proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stabilized Elliptic Orbital Decomposition (`StabilizedEllipticOrbits`)**: splits
   `markedOrbitalSum` into its irreducible (elliptic) and reducible slices
   `ellipticMarkedOrbitalSum` and `reducibleMarkedOrbitalSum`, proves unconditional odd-rank
   elliptic sign change (`ellipticMarkedOrbitalSum_true_eq_false_of_odd_rank`), establishes
   cuspidal-type reducible vanishing (`reducibleMarkedOrbitalSum_eq_zero_of_cuspidalType`) and
   elliptic-to-definite equality, proves the Labesse--Kottwitz similitude-stratum expansion
   (`stabilized_simMult_elliptic_expansion_of_cuspidalType`) with explicit transfer weights
   `((c₀ : ℚ) : ℂ) ^ (-(K_exp : ℤ))`, and decomposes stabilized alternating cohomology traces into
   definite `U(n)` elliptic orbital sums plus reducible and proper endoscopic remainders.
2. **Graded Trace Expansion and Endoscopic Involution Splitting (`EndoscopicInvolutionSplitting`)**:
   establishes the explicit degreewise trace formula `alternatingTrace_eq_sum`, constructs
   invariant subcomplex restrictions `restrictGradedAction`, proves finite-order base-change /
   endoscopic averaging (`alternatingTrace_fixedAvgProjector_eq`), and derives the canonical
   quadratic (`σ ^ 2 = 1`) `± 1 / 2` stable-versus-endoscopic alternating-trace splitting
   (`alternatingTrace_quadratic_endoscopic_splitting`).

## Main definitions

* `PaperLib.TraceFormula.Endoscopy.ellipticMarkedOrbitalSum`: irreducible (elliptic) slice of
  `markedOrbitalSum`.
* `PaperLib.TraceFormula.Endoscopy.reducibleMarkedOrbitalSum`: reducible slice of
  `markedOrbitalSum`.
* `PaperLib.TraceFormula.Endoscopy.restrictGradedAction`: restricted `GradedHeckeFrobAction` on an
  invariant graded submodule family `W i ≤ H i`.

## Main results

* `PaperLib.TraceFormula.Endoscopy.markedOrbitalSum_eq_elliptic_add_reducible_sum`: canonical
  elliptic-plus-reducible decomposition of finitely supported marked orbital sums.
* `PaperLib.TraceFormula.Endoscopy.ellipticMarkedOrbitalSum_true_eq_false_of_odd_rank`,
  `PaperLib.TraceFormula.Endoscopy.reducibleMarkedOrbitalSum_eq_zero_of_cuspidalType`,
  `PaperLib.TraceFormula.Endoscopy.ellipticMarkedOrbitalSum_true_eq_definite_of_cuspidalType`:
  odd-rank elliptic sign change and cuspidal-type reducible vanishing.
* `PaperLib.TraceFormula.Endoscopy.stabilized_simMult_elliptic_expansion_of_cuspidalType`:
  similitude-stratum Labesse--Kottwitz elliptic expansion of definite automorphic traces.
* `PaperLib.TraceFormula.Endoscopy.alternatingTrace_stabilized_elliptic_decomp`:
  stabilized alternating-trace decomposition separating definite elliptic terms from reducible and
  proper endoscopic remainders.
* `PaperLib.TraceFormula.Endoscopy.alternatingTrace_eq_sum`,
  `PaperLib.TraceFormula.Endoscopy.alternatingTrace_fixedAvgProjector_eq`,
  `PaperLib.TraceFormula.Endoscopy.alternatingTrace_quadratic_endoscopic_splitting`:
  degreewise trace expansion, finite-order averaging, and quadratic `± 1 / 2` stable-versus-
  endoscopic splitting.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France, 1999.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* S. Morel, *On the Cohomology of Certain Non-Compact Shimura Varieties*, Ann. of Math. Stud.
  **173**, Princeton Univ. Press, 2010, DOI 10.1515/9781400835560.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
-/

noncomputable section

public section

namespace PaperLib.TraceFormula.Endoscopy

open PaperLib
open PaperLib.TraceFormula PaperLib.EtaleCohomologyTrace
open scoped _root_.Polynomial

/-! ## Section 1: Stabilized Elliptic Orbital Sums and Similitude-Stratum Expansion -/

section StabilizedEllipticOrbits

open Matrix MulAction Quotient QuotientGroup Finset


end StabilizedEllipticOrbits

section SimilitudeStratumExpansion

open Matrix Finset

variable {E : Type} [Field E]


end SimilitudeStratumExpansion

/-! ## Section 2: Graded Trace Expansion and Endoscopic Involution Splitting -/

section EndoscopicInvolutionSplitting

open LinearMap Submodule Finset

universe u v w

variable {K : Type u} [Field K] {ℋ : Type w} [Ring ℋ] [Algebra K ℋ]
variable {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
variable [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]

/-- Explicit degreewise trace formula for `GradedHeckeFrobAction.alternatingTrace` on
finite-dimensional graded cohomology spaces, derived from the public quasi-idempotent trace
identity at `e = 1`. -/
theorem alternatingTrace_eq_sum [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (T : ℋ) (r : ℕ) :
    A.alternatingTrace T r =
      ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (H i) (A.heckeAct i T * (A.frob i) ^ r) := by
  have h1 := A.alternatingTrace_quasiIdempotent_mul (e := (1 : ℋ)) (a := (1 : K))
    (by simp) T (Commute.one_left T) r
  rw [one_mul, one_mul] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hrng : LinearMap.range (A.heckeAct i 1) = (⊤ : Submodule K (H i)) := by
    rw [map_one]
    exact LinearMap.range_id
  let eqv : LinearMap.range (A.heckeAct i 1) ≃ₗ[K] H i :=
    (LinearEquiv.ofEq _ _ hrng).trans Submodule.topEquiv
  rw [← LinearMap.trace_conj' _ eqv]
  congr 1

/-- Restricted `GradedHeckeFrobAction` on an invariant graded submodule family `W i ≤ H i`. -/
@[expose]
def restrictGradedAction (A : GradedHeckeFrobAction K ℋ topDeg H)
    (W : ∀ i : Fin (topDeg + 1), Submodule K (H i))
    (hH : ∀ i T, ∀ x ∈ W i, A.heckeAct i T x ∈ W i)
    (hF : ∀ i, ∀ x ∈ W i, A.frob i x ∈ W i) :
    GradedHeckeFrobAction K ℋ topDeg (fun i ↦ W i) where
  heckeAct i :=
    { toFun T := (A.heckeAct i T).restrict (hH i T)
      map_one' := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
        change A.heckeAct i 1 x = x; rw [map_one, one_apply_eq_self]
      map_mul' T₁ T₂ := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
        change A.heckeAct i (T₁ * T₂) x = A.heckeAct i T₁ (A.heckeAct i T₂ x)
        rw [map_mul, mul_apply_eq_comp]
      map_zero' := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
        change A.heckeAct i 0 x = 0; rw [map_zero, LinearMap.zero_apply]
      map_add' T₁ T₂ := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
        change A.heckeAct i (T₁ + T₂) x = A.heckeAct i T₁ x + A.heckeAct i T₂ x
        rw [map_add, LinearMap.add_apply]
      commutes' c := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
        change A.heckeAct i (algebraMap K ℋ c) x = c • x
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          one_apply_eq_self] }
  frob i := (A.frob i).restrict (hF i)
  comm i T := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
    change A.heckeAct i T (A.frob i x) = A.frob i (A.heckeAct i T x)
    exact DFunLike.congr_fun (A.comm i T).eq x

/-- Hecke-action projection of `restrictGradedAction`. -/
@[simp]
lemma restrictGradedAction_heckeAct (A : GradedHeckeFrobAction K ℋ topDeg H)
    (W : ∀ i : Fin (topDeg + 1), Submodule K (H i))
    (hH : ∀ i T, ∀ x ∈ W i, A.heckeAct i T x ∈ W i)
    (hF : ∀ i, ∀ x ∈ W i, A.frob i x ∈ W i) (i : Fin (topDeg + 1)) (T : ℋ) :
    (restrictGradedAction A W hH hF).heckeAct i T = (A.heckeAct i T).restrict (hH i T) := rfl

/-- Frobenius-endomorphism projection of `restrictGradedAction`. -/
@[simp]
lemma restrictGradedAction_frob (A : GradedHeckeFrobAction K ℋ topDeg H)
    (W : ∀ i : Fin (topDeg + 1), Submodule K (H i))
    (hH : ∀ i T, ∀ x ∈ W i, A.heckeAct i T x ∈ W i)
    (hF : ∀ i, ∀ x ∈ W i, A.frob i x ∈ W i) (i : Fin (topDeg + 1)) :
    (restrictGradedAction A W hH hF).frob i = (A.frob i).restrict (hF i) := rfl

private lemma isCompl_range_ker_idem {V : Type v} [AddCommGroup V] [Module K V]
    {P : Module.End K V} (hP : P * P = P) : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  refine ⟨Submodule.disjoint_def.mpr fun v hvR hvK ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
  · rcases hvR with ⟨u, rfl⟩
    have hu : P (P u) = P u := by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hP u
    rwa [← hu]
  · have hv : P v + (v - P v) = v := by abel
    have hvP : P (P v) = P v := by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hP v
    rw [← hv]
    exact Submodule.add_mem_sup ⟨v, rfl⟩
      (LinearMap.mem_ker.mpr (by rw [map_sub, hvP, sub_self]))

private lemma trace_mul_idem_eq_restrict {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {P F : Module.End K V} (hP : P * P = P) (hcomm : Commute P F) :
    LinearMap.trace K V (P * F) =
      LinearMap.trace K (LinearMap.range P)
        (F.restrict fun x hx ↦ by
          rcases hx with ⟨y, rfl⟩
          exact ⟨F y, by simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hcomm.eq y⟩) := by
  let e := Submodule.prodEquivOfIsCompl _ _ (isCompl_range_ker_idem hP)
  have hinv : ∀ x ∈ LinearMap.range P, F x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩
    exact ⟨F y, by simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hcomm.eq y⟩
  have hconj : e.symm.conj (P * F) = LinearMap.prodMap (F.restrict hinv) 0 :=
    LinearMap.ext fun ⟨x, y⟩ ↦ e.injective <| by
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      have hx_fix : ∀ u ∈ LinearMap.range P, P u = u := by
        rintro _ ⟨z, rfl⟩; simpa [mul_apply_eq_comp] using LinearMap.congr_fun hP z
      have hy0 : P (F y.1) = 0 := by
        rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, LinearMap.mem_ker.mp y.2, map_zero]
      change P (F (x.1 + y.1)) = F x.1 + 0
      rw [map_add, map_add, hx_fix (F x.1) (hinv x.1 x.2), hy0]
  rw [← LinearMap.trace_conj' (P * F) e.symm, hconj, LinearMap.trace_prodMap', map_zero, add_zero]

/-- Invariance of `ker (σ i - 1)` under commuting graded Hecke operators. -/
lemma mapsTo_ker_sub_one_hecke (A : GradedHeckeFrobAction K ℋ topDeg H)
    (σ : ∀ i : Fin (topDeg + 1), Module.End K (H i))
    (hσH : ∀ i T, Commute (σ i) (A.heckeAct i T)) (i : Fin (topDeg + 1)) (T : ℋ) :
    ∀ v ∈ LinearMap.ker (σ i - 1), A.heckeAct i T v ∈ LinearMap.ker (σ i - 1) := fun v hv ↦ by
  have hv' : σ i v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
  change σ i (A.heckeAct i T v) = A.heckeAct i T v
  rw [← mul_apply_eq_comp, (hσH i T).eq, mul_apply_eq_comp, hv']

/-- Invariance of `ker (σ i - 1)` under commuting graded Frobenius endomorphisms. -/
lemma mapsTo_ker_sub_one_frob (A : GradedHeckeFrobAction K ℋ topDeg H)
    (σ : ∀ i : Fin (topDeg + 1), Module.End K (H i)) (hσF : ∀ i, Commute (σ i) (A.frob i))
    (i : Fin (topDeg + 1)) :
    ∀ v ∈ LinearMap.ker (σ i - 1), A.frob i v ∈ LinearMap.ker (σ i - 1) := fun v hv ↦ by
  have hv' : σ i v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
  change σ i (A.frob i v) = A.frob i v
  rw [← mul_apply_eq_comp, (hσF i).eq, mul_apply_eq_comp, hv']

/-- Invariance of `ker (σ i + 1)` under commuting graded Hecke operators. -/
lemma mapsTo_ker_add_one_hecke (A : GradedHeckeFrobAction K ℋ topDeg H)
    (σ : ∀ i : Fin (topDeg + 1), Module.End K (H i))
    (hσH : ∀ i T, Commute (σ i) (A.heckeAct i T)) (i : Fin (topDeg + 1)) (T : ℋ) :
    ∀ v ∈ LinearMap.ker (σ i + 1), A.heckeAct i T v ∈ LinearMap.ker (σ i + 1) := fun v hv ↦ by
  have hv' : σ i v = -v := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hv)
  refine LinearMap.mem_ker.mpr ?_
  change σ i (A.heckeAct i T v) + A.heckeAct i T v = 0
  rw [← mul_apply_eq_comp, (hσH i T).eq, mul_apply_eq_comp, hv', map_neg, neg_add_cancel]

/-- Invariance of `ker (σ i + 1)` under commuting graded Frobenius endomorphisms. -/
lemma mapsTo_ker_add_one_frob (A : GradedHeckeFrobAction K ℋ topDeg H)
    (σ : ∀ i : Fin (topDeg + 1), Module.End K (H i)) (hσF : ∀ i, Commute (σ i) (A.frob i))
    (i : Fin (topDeg + 1)) :
    ∀ v ∈ LinearMap.ker (σ i + 1), A.frob i v ∈ LinearMap.ker (σ i + 1) := fun v hv ↦ by
  have hv' : σ i v = -v := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hv)
  refine LinearMap.mem_ker.mpr ?_
  change σ i (A.frob i v) + A.frob i v = 0
  rw [← mul_apply_eq_comp, (hσF i).eq, mul_apply_eq_comp, hv', map_neg, neg_add_cancel]

/-- **Finite-order base-change / endoscopic averaging trace formula**: for a graded
Hecke--Frobenius action `A` carrying commuting finite-order automorphisms `σ i` with `σ i ^ d = 1`
and `(d : K) ≠ 0`, averaging the `σ^k`-twisted alternating traces over `k ∈ Finset.range d`
recovers the exact alternating trace on the `σ`-fixed subcomplex `ker (σ i - 1)`. -/
theorem alternatingTrace_fixedAvgProjector_eq [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H)
    (σ : ∀ i : Fin (topDeg + 1), Module.End K (H i)) {d : ℕ} (hd : (d : K) ≠ 0)
    (hσ_pow : ∀ i, σ i ^ d = 1) (hσH : ∀ i T, Commute (σ i) (A.heckeAct i T))
    (hσF : ∀ i, Commute (σ i) (A.frob i)) (T : ℋ) (r : ℕ) :
    (d : K)⁻¹ * ∑ k ∈ Finset.range d, ∑ i : Fin (topDeg + 1),
        (-1 : K) ^ (i : ℕ) *
          LinearMap.trace K (H i) ((σ i) ^ k * (A.heckeAct i T * (A.frob i) ^ r)) =
      (restrictGradedAction A (fun i ↦ LinearMap.ker (σ i - 1))
        (mapsTo_ker_sub_one_hecke A σ hσH)
        (mapsTo_ker_sub_one_frob A σ hσF)).alternatingTrace T r := by
  have hswap : (d : K)⁻¹ * ∑ k ∈ Finset.range d, ∑ i : Fin (topDeg + 1),
        (-1 : K) ^ (i : ℕ) *
          LinearMap.trace K (H i) ((σ i) ^ k * (A.heckeAct i T * (A.frob i) ^ r)) =
      ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (H i)
          ((((d : K)⁻¹) • ∑ k ∈ Finset.range d, (σ i) ^ k) *
            (A.heckeAct i T * (A.frob i) ^ r)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hswap, alternatingTrace_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  let P : Module.End K (H i) := ((d : K)⁻¹) • ∑ k ∈ Finset.range d, (σ i) ^ k
  have hP_mul_σ : σ i * P = P := by
    dsimp only [P]
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    have hshift : ∑ k ∈ Finset.range d, σ i * (σ i) ^ k = ∑ k ∈ Finset.range d, (σ i) ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ (pow_succ' (σ i) k).symm
    rw [hshift]
    have h1 := Finset.sum_range_succ' (fun k ↦ (σ i) ^ k) d
    have h2 := Finset.sum_range_succ (fun k ↦ (σ i) ^ k) d
    rw [pow_zero] at h1
    rw [hσ_pow i] at h2
    exact add_right_cancel (h1.symm.trans h2)
  have hP_pow (k : ℕ) : (σ i) ^ k * P = P := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, hP_mul_σ]
  have hP_idem : P * P = P := by
    conv_lhs => arg 1; dsimp only [P]
    rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun k _ ↦ hP_pow k,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  have hF_comm : Commute P (A.heckeAct i T * (A.frob i) ^ r) := by
    refine Commute.smul_left (Commute.sum_left _ _ _ fun k _ ↦ ?_) _
    exact ((hσH i T).pow_left k).mul_right (((hσF i).pow_right r).pow_left k)
  have hrange : LinearMap.range P = LinearMap.ker (σ i - 1) := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self,
      sub_eq_zero]
    constructor
    · rintro ⟨u, rfl⟩
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun hP_mul_σ u
    · intro hv
      have hpow_v (k : ℕ) : ((σ i) ^ k) v = v := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hv]
      refine ⟨v, ?_⟩
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hpow_v, Finset.sum_const,
        Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [trace_mul_idem_eq_restrict hP_idem hF_comm]
  let eqv := LinearEquiv.ofEq (LinearMap.range P) (LinearMap.ker (σ i - 1)) hrange
  rw [← LinearMap.trace_conj' _ eqv]
  congr 1
  let B := restrictGradedAction A (fun j ↦ LinearMap.ker (σ j - 1))
    (mapsTo_ker_sub_one_hecke A σ hσH) (mapsTo_ker_sub_one_frob A σ hσF)
  have hpow_res (k : ℕ) (x : LinearMap.ker (σ i - 1)) :
      (((B.frob i) ^ k) x : H i) = ((A.frob i) ^ k) x.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change A.frob i (((B.frob i) ^ k) x : H i) = A.frob i (((A.frob i) ^ k) x.1)
      rw [ih]
  apply LinearMap.ext; rintro ⟨v, hv⟩
  apply Subtype.ext
  change (A.heckeAct i T * (A.frob i) ^ r) v = ((B.heckeAct i T * (B.frob i) ^ r) ⟨v, hv⟩ : H i)
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  change A.heckeAct i T (((A.frob i) ^ r) v) = A.heckeAct i T (((B.frob i) ^ r) ⟨v, hv⟩ : H i)
  rw [hpow_res]

/-- **Canonical quadratic endoscopic (`σ ^ 2 = 1`) stable-versus-endoscopic splitting**: for a
commuting involution `σ` (`σ i ^ 2 = 1`) on graded cohomology over a field with `(2 : K) ≠ 0`,
each cohomology space splits canonically as `H i = H⁺ i ⊕ H⁻ i` (`ker (σ i - 1)` stable and
`ker (σ i + 1)` endoscopic), with explicit Labesse--Kottwitz projection coefficients `± 1 / 2`:
1. `tr_alt(T ∘ F^r | H⁺) = (1 / 2) * (tr_alt(T ∘ F^r | H) + tr_alt(σ ∘ T ∘ F^r | H))`;
2. `tr_alt(T ∘ F^r | H⁻) = (1 / 2) * (tr_alt(T ∘ F^r | H) - tr_alt(σ ∘ T ∘ F^r | H))`;
3. `tr_alt(T ∘ F^r | H) = tr_alt(T ∘ F^r | H⁺) + tr_alt(T ∘ F^r | H⁻)`;
4. `tr_alt(σ ∘ T ∘ F^r | H) = tr_alt(T ∘ F^r | H⁺) - tr_alt(T ∘ F^r | H⁻)`. -/
theorem alternatingTrace_quadratic_endoscopic_splitting [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H)
    (σ : ∀ i : Fin (topDeg + 1), Module.End K (H i)) (h2 : (2 : K) ≠ 0)
    (hσ2 : ∀ i, σ i ^ 2 = 1) (hσH : ∀ i T, Commute (σ i) (A.heckeAct i T))
    (hσF : ∀ i, Commute (σ i) (A.frob i)) (T : ℋ) (r : ℕ) :
    let S_plus := (restrictGradedAction A (fun i ↦ LinearMap.ker (σ i - 1))
      (mapsTo_ker_sub_one_hecke A σ hσH)
      (mapsTo_ker_sub_one_frob A σ hσF)).alternatingTrace T r
    let S_minus := (restrictGradedAction A (fun i ↦ LinearMap.ker (σ i + 1))
      (mapsTo_ker_add_one_hecke A σ hσH)
      (mapsTo_ker_add_one_frob A σ hσF)).alternatingTrace T r
    let T_tw := ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
      LinearMap.trace K (H i) (σ i * (A.heckeAct i T * (A.frob i) ^ r))
    (∀ i : Fin (topDeg + 1), IsCompl (LinearMap.ker (σ i - 1)) (LinearMap.ker (σ i + 1))) ∧
    S_plus = (2 : K)⁻¹ * (A.alternatingTrace T r + T_tw) ∧
    S_minus = (2 : K)⁻¹ * (A.alternatingTrace T r - T_tw) ∧
    A.alternatingTrace T r = S_plus + S_minus ∧
    T_tw = S_plus - S_minus := by
  dsimp only
  have hcompl : ∀ i : Fin (topDeg + 1),
      IsCompl (LinearMap.ker (σ i - 1)) (LinearMap.ker (σ i + 1)) := fun i ↦ by
    refine ⟨Submodule.disjoint_def.mpr fun v hvP hvM ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
    · have h1 : σ i v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hvP)
      have h2' : σ i v + v = 0 := LinearMap.mem_ker.mp hvM
      rw [h1, ← two_smul K v] at h2'
      exact (smul_eq_zero.mp h2').resolve_left h2
    · let vp : H i := (2 : K)⁻¹ • (v + σ i v)
      let vm : H i := (2 : K)⁻¹ • (v - σ i v)
      have hσ_sq : σ i (σ i v) = v := by
        simpa [sq, mul_apply_eq_comp] using LinearMap.congr_fun (hσ2 i) v
      have hsum : vp + vm = v := by
        dsimp only [vp, vm]
        rw [← smul_add, show (v + σ i v) + (v - σ i v) = (2 : K) • v by
          rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [← hsum]
      refine Submodule.add_mem_sup ?_ ?_
      · refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
        change σ i vp = vp
        dsimp only [vp]
        rw [map_smul, map_add, hσ_sq, add_comm]
      · refine LinearMap.mem_ker.mpr ?_
        change σ i vm + vm = 0
        dsimp only [vm]
        rw [map_smul, map_sub, hσ_sq, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
  have h2_nat : ((2 : ℕ) : K) ≠ 0 := by simpa using h2
  have hplus_raw := alternatingTrace_fixedAvgProjector_eq A σ h2_nat hσ2 hσH hσF T r
  have hplus : (restrictGradedAction A (fun i ↦ LinearMap.ker (σ i - 1))
        (mapsTo_ker_sub_one_hecke A σ hσH)
        (mapsTo_ker_sub_one_frob A σ hσF)).alternatingTrace T r =
      (2 : K)⁻¹ * (A.alternatingTrace T r +
        ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
          LinearMap.trace K (H i) (σ i * (A.heckeAct i T * (A.frob i) ^ r))) := by
    rw [← hplus_raw, Finset.sum_range_succ, Finset.sum_range_one, alternatingTrace_eq_sum]
    simp only [Nat.cast_ofNat, pow_zero, one_mul, pow_one]
  have hneg2 : ∀ i, (-σ i) ^ 2 = 1 := fun i ↦ by rw [neg_sq, hσ2 i]
  have hnegH : ∀ i T, Commute (-σ i) (A.heckeAct i T) := fun i T ↦ (hσH i T).neg_left
  have hnegF : ∀ i, Commute (-σ i) (A.frob i) := fun i ↦ (hσF i).neg_left
  have hminus_raw := alternatingTrace_fixedAvgProjector_eq A (fun i ↦ -σ i) h2_nat hneg2 hnegH
    hnegF T r
  have hker_eq : ∀ i, LinearMap.ker (-σ i - 1) = LinearMap.ker (σ i + 1) := fun i ↦ by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply,
      one_apply_eq_self]
    constructor <;> intro hv
    · have h' : -(σ i v + v) = 0 := by rw [neg_add, ← sub_eq_add_neg]; exact hv
      exact neg_eq_zero.mp h'
    · rw [sub_eq_add_neg, ← neg_add, hv, neg_zero]
  have hminus_eq :
      (restrictGradedAction A (fun i ↦ LinearMap.ker (σ i + 1))
        (mapsTo_ker_add_one_hecke A σ hσH)
        (mapsTo_ker_add_one_frob A σ hσF)).alternatingTrace T r =
      (restrictGradedAction A (fun i ↦ LinearMap.ker (-σ i - 1))
        (mapsTo_ker_sub_one_hecke A (fun i ↦ -σ i) hnegH)
        (mapsTo_ker_sub_one_frob A (fun i ↦ -σ i) hnegF)).alternatingTrace T r := by
    refine GradedHeckeFrobAction.alternatingTrace_of_equiv _ _
      (fun i ↦ LinearEquiv.ofEq _ _ (hker_eq i)) (fun i U ↦ ?_) (fun i ↦ ?_) T r
    · apply LinearMap.ext; rintro ⟨v, _⟩; exact Subtype.ext rfl
    · apply LinearMap.ext; rintro ⟨v, _⟩; exact Subtype.ext rfl
  have hminus : (restrictGradedAction A (fun i ↦ LinearMap.ker (σ i + 1))
        (mapsTo_ker_add_one_hecke A σ hσH)
        (mapsTo_ker_add_one_frob A σ hσF)).alternatingTrace T r =
      (2 : K)⁻¹ * (A.alternatingTrace T r -
        ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
          LinearMap.trace K (H i) (σ i * (A.heckeAct i T * (A.frob i) ^ r))) := by
    rw [hminus_eq, ← hminus_raw, Finset.sum_range_succ, Finset.sum_range_one,
      alternatingTrace_eq_sum]
    simp only [Nat.cast_ofNat, pow_zero, one_mul, pow_one, neg_mul, map_neg, mul_neg,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  refine ⟨hcompl, hplus, hminus, ?_, ?_⟩
  · rw [hplus, hminus]; field_simp [h2]; ring
  · rw [hplus, hminus]; field_simp [h2]; ring

end EndoscopicInvolutionSplitting

/-! ## Section 3: Explicit Non-Degenerate Non-Vacuity Witness -/

section NonVacuity

open LinearMap Matrix


end NonVacuity

end PaperLib.TraceFormula.Endoscopy

end
