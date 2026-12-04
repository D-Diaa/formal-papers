module

public import PaperLib.NumberTheory.Automorphic.CohomologicalWeakLift
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Twisted Endoscopic Character Comparison and Weak-to-Strong Cyclic Base Change

This module upgrades the stabilized weak cyclic base-change framework of
`PaperLib.NumberTheory.Automorphic.CohomologicalWeakLift` to strong local-global Langlands
parameter consistency across all places $v \in \mathcal{V}$, following Shin and
Kaletha–Mínguez–Shin–White (KMSW):

1. **Split-Place Projection and Saito–Shintani Trace Identity**: for any commutative ring $R$ and
   $J_w \in \mathrm{GL}_n(R)$, the transposed invertible matrix `transposeGL`, unconditional
   mutual inversion `twistedAut_transposeGL_comp`, the split base-change involution
   `splitTwistedAut`, the split unitary subgroup `splitUnitarySubgroup`, the first-projection
   isomorphism `splitUnitaryEquivGL`, the Kronecker endomorphism `kroneckerEndo`, Saito–Shintani's
   tensor-swap trace identity `saitoShintani_tensorSwap_trace`, and split-place local character
   consistency `splitPlace_character_consistency`.
2. **Conjugate-Self-Dual Weil–Deligne Pairings and KMSW Sign Invariants**: $(\theta_W, \varepsilon)$
   conjugate-self-dual pairings `IsCSDWeilDelignePairing` on Weil–Deligne representations,
   nondegeneracy upgrade, canonical injective dual Weil–Deligne morphism
   `csdPairingDualIntertwiner` and finite-dimensional equivalence `csdPairingWeilDeligneEquiv`,
   orthogonal direct sum `orthSumBilin`, KMSW parity sign `kmswSign` and endoscopic twist law
   `kmswSign_endoscopic_twist_eq`, invariance of monodromy-graded traces and kernels, and forced
   symplectic parity $\varepsilon = -1$ on rank-$2$ Steinberg blocks.
3. **Vandermonde Power-Sum and Monodromy-Graded Rigidity**: Vandermonde weight uniqueness
   `weights_eq_zero_of_powerSum_eq_zero` and `weights_eq_of_powerSum_eq`, Frobenius eigenvalue
   multiset rigidity `eigenvalueMultiset_eq_of_powerSum_eq` from $1 \le p \le 2n$, Satake
   reverse-polynomial rigidity `satakePoly_eq_of_powerSum_eq`, monodromy-graded Jordan and
   Frobenius rigidity `gradedRanks_and_multisets_eq_of_traces`, and the global
   `weak_to_strong_cyclic_base_change` theorem.
4. **Explicit Producers and Hypothesis Sharpness**: concrete `0`-axiom unramified split rank-$2$
   and ramified Steinberg rank-$2$ parameters, complete rank-$1$ and rank-$2$ global strong lifts,
   and three sharpness counterexamples (`firstPowerTrace_insufficient_for_rigidity`,
   `not_isCSDWeilDelignePairing_steinberg_pos_one`, `semisimpleTrace_insufficient_for_monodromy`).

## Main declarations and `.tex` correspondence
* `\label{def:rpc-split-unitary}` & `\label{thm:rpc-split-consistency}`:
  `transposeGL`, `twistedAut_transposeGL_comp`, `splitTwistedAut`, `splitTwistedAut_involutive`,
  `splitUnitarySubgroup`, `mem_splitUnitarySubgroup_iff_fixed`,
  `mem_splitUnitarySubgroup_iff_mul_eq`, `splitUnitaryEquivGL`,
  `fst_cyclicNorm_two_splitTwistedAut`, `kroneckerEndo`, `saitoShintani_tensorSwap_trace`,
  `splitPlace_character_consistency`.
* `\label{def:rpc-csd-wd-pairing}` & `\label{thm:rpc-kmsw-properties}`:
  `IsCSDWeilDelignePairing`, `kmswSign`, `kmswSign_eq_neg_one_pow_pred`, `orthSumBilin`,
  `csdPairingDualIntertwiner`, `isWeilDeligneHom_csdPairingDualIntertwiner`,
  `csdPairingWeilDeligneEquiv`, `isCSDWeilDelignePairing_orthSum`, `kmswSign_endoscopic_twist_eq`,
  `weilDeligneEquiv_trace_pow_eq`, `weilDeligneEquiv_ker_pow_equiv`,
  `steinberg_kmsw_sign_eq_neg_one`.
* `\label{thm:rpc-vandermonde-strong-upgrade}`:
  `weights_eq_zero_of_powerSum_eq_zero`, `weights_eq_of_powerSum_eq`,
  `eigenvalueMultiset_eq_of_powerSum_eq`, `satakePoly_eq_of_powerSum_eq`,
  `gradedRanks_and_multisets_eq_of_traces`, `weak_to_strong_cyclic_base_change`.
* `\label{ex:rpc-ground-and-sharpness}`:
  `splitRankTwoParameter`, `steinbergRamifiedParameter`, `globalRankOneStrongLift`,
  `globalRankTwoStrongLift`, `firstPowerTrace_insufficient_for_rigidity`,
  `not_isCSDWeilDelignePairing_steinberg_pos_one`, `semisimpleTrace_insufficient_for_monodromy`.
-/

@[expose] public section

open Matrix Polynomial

namespace Automorphic.UnitaryBaseChange

/-! ### 1. Split-Place Projection Isomorphism and Saito–Shintani Trace Identity -/

section SplitPlaceConsistency

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The transposed invertible matrix $J^{\mathsf{T}} \in \mathrm{GL}_n(R)$. -/
def transposeGL (J : GL n R) : GL n R := sigmaAdjGL (RingEquiv.refl R) J

@[scoped simp] theorem transposeGL_val (J : GL n R) : (transposeGL J).val = J.valᵀ := by
  rw [transposeGL, sigmaAdjGL_val, sigmaAdj_refl]

@[scoped simp] theorem transposeGL_inv_val (J : GL n R) :
    ((transposeGL J)⁻¹).val = ((J⁻¹).val)ᵀ := by
  rw [transposeGL, sigmaAdjGL_inv_val, sigmaAdj_refl]

@[scoped simp] theorem transposeGL_transposeGL (J : GL n R) :
    transposeGL (transposeGL J) = J := by
  apply Units.ext
  rw [transposeGL_val, transposeGL_val, Matrix.transpose_transpose]

/-- Unconditional mutual-inverse law $\tau_{J^{\mathsf{T}}}(\tau_J(g)) = g$ for
$\tau_J = \theta_{J,\mathrm{id}_R}$ on $\mathrm{GL}_n(R)$, requiring no symmetry on $J$. -/
theorem twistedAut_transposeGL_comp (J g : GL n R) :
    twistedAut (RingEquiv.refl R) (transposeGL J)
        (twistedAut (RingEquiv.refl R) J g) = g ∧
      twistedAut (RingEquiv.refl R) J
        (twistedAut (RingEquiv.refl R) (transposeGL J) g) = g := by
  have h1 : ∀ (K : GL n R) (x : GL n R),
      twistedAut (RingEquiv.refl R) (transposeGL K) (twistedAut (RingEquiv.refl R) K x) = x := by
    intro K x
    apply Units.ext
    rw [twistedAut_val, twistedAut_inv_val, sigmaAdj_refl, sigmaAdj_refl,
      transposeGL_val, transposeGL_inv_val]
    have htr : (K.val * x.valᵀ * (K⁻¹).val)ᵀ = ((K⁻¹).val)ᵀ * x.val * K.valᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc]
    have hid : K.valᵀ * ((K⁻¹).val)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    rw [htr]
    calc
      K.valᵀ * (((K⁻¹).val)ᵀ * x.val * K.valᵀ) * ((K⁻¹).val)ᵀ
          = (K.valᵀ * ((K⁻¹).val)ᵀ) * x.val * (K.valᵀ * ((K⁻¹).val)ᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = 1 * x.val * 1 := by rw [hid]
      _ = x.val := by rw [Matrix.one_mul, Matrix.mul_one]
  refine ⟨h1 J g, ?_⟩
  have h2 := h1 (transposeGL J) g
  rwa [transposeGL_transposeGL] at h2

/-- The split twisted base-change automorphism
$\theta^{\mathrm{split}}_{J_w}(g_1, g_2) = (\tau_{J_w}(g_2), \tau_{J_w^{\mathsf{T}}}(g_1))$
on $\mathrm{GL}_n(R) \times \mathrm{GL}_n(R)$. -/
def splitTwistedAut (Jw : GL n R) : MulAut (GL n R × GL n R) where
  toFun p :=
    (twistedAut (RingEquiv.refl R) Jw p.2,
      twistedAut (RingEquiv.refl R) (transposeGL Jw) p.1)
  invFun p :=
    (twistedAut (RingEquiv.refl R) Jw p.2,
      twistedAut (RingEquiv.refl R) (transposeGL Jw) p.1)
  left_inv p := by
    ext1
    · exact (twistedAut_transposeGL_comp Jw p.1).2
    · exact (twistedAut_transposeGL_comp Jw p.2).1
  right_inv p := by
    ext1
    · exact (twistedAut_transposeGL_comp Jw p.1).2
    · exact (twistedAut_transposeGL_comp Jw p.2).1
  map_mul' p q := Prod.ext (map_mul _ p.2 q.2) (map_mul _ p.1 q.1)

@[scoped simp] theorem splitTwistedAut_fst (Jw : GL n R) (p : GL n R × GL n R) :
    (splitTwistedAut Jw p).1 = twistedAut (RingEquiv.refl R) Jw p.2 := rfl

@[scoped simp] theorem splitTwistedAut_snd (Jw : GL n R) (p : GL n R × GL n R) :
    (splitTwistedAut Jw p).2 = twistedAut (RingEquiv.refl R) (transposeGL Jw) p.1 := rfl

/-- $\theta^{\mathrm{split}}_{J_w}$ is involutive on $\mathrm{GL}_n(R) \times \mathrm{GL}_n(R)$. -/
theorem splitTwistedAut_involutive (Jw : GL n R) :
    Function.Involutive (splitTwistedAut Jw) :=
  (splitTwistedAut Jw).left_inv

/-- The split unitary subgroup
$U^{\mathrm{split}}(J_w) = \{(g_1, g_2) \mid g_2 = \tau_{J_w^{\mathsf{T}}}(g_1)\}$. -/
def splitUnitarySubgroup (Jw : GL n R) : Subgroup (GL n R × GL n R) where
  carrier := {p | p.2 = twistedAut (RingEquiv.refl R) (transposeGL Jw) p.1}
  one_mem' := (map_one (twistedAut (RingEquiv.refl R) (transposeGL Jw))).symm
  mul_mem' {a b} ha hb := by
    change a.2 * b.2 = twistedAut (RingEquiv.refl R) (transposeGL Jw) (a.1 * b.1)
    rw [map_mul, ← ha, ← hb]
  inv_mem' {a} ha := by
    change a.2⁻¹ = twistedAut (RingEquiv.refl R) (transposeGL Jw) a.1⁻¹
    rw [map_inv, ← ha]

@[scoped simp] theorem mem_splitUnitarySubgroup_iff {Jw : GL n R} {p : GL n R × GL n R} :
    p ∈ splitUnitarySubgroup Jw ↔
      p.2 = twistedAut (RingEquiv.refl R) (transposeGL Jw) p.1 := Iff.rfl

/-- Fixed-point characterization:
$\theta^{\mathrm{split}}_{J_w}(p) = p \iff p \in U^{\mathrm{split}}(J_w)$. -/
theorem mem_splitUnitarySubgroup_iff_fixed (Jw : GL n R) (p : GL n R × GL n R) :
    splitTwistedAut Jw p = p ↔ p ∈ splitUnitarySubgroup Jw := by
  rw [Prod.ext_iff, splitTwistedAut_fst, splitTwistedAut_snd, mem_splitUnitarySubgroup_iff]
  constructor
  · exact fun h ↦ h.2.symm
  · intro hp
    refine ⟨?_, hp.symm⟩
    rw [hp]
    exact (twistedAut_transposeGL_comp Jw p.1).2

/-- Bilinear matrix characterization:
$(g_1, g_2) \in U^{\mathrm{split}}(J_w) \iff g_1 J_w g_2^{\mathsf{T}} = J_w$. -/
theorem mem_splitUnitarySubgroup_iff_mul_eq (Jw : GL n R) (p : GL n R × GL n R) :
    p ∈ splitUnitarySubgroup Jw ↔ p.1.val * Jw.val * p.2.valᵀ = Jw.val := by
  rw [mem_splitUnitarySubgroup_iff]
  constructor
  · intro hp
    have hval : p.2.val = Jw.valᵀ * ((p.1⁻¹).val)ᵀ * ((Jw⁻¹).val)ᵀ := by
      rw [hp, twistedAut_val, transposeGL_val, transposeGL_inv_val, sigmaAdj_refl]
    have htr : p.2.valᵀ = (Jw⁻¹).val * (p.1⁻¹).val * Jw.val := by
      rw [hval, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    rw [htr]
    calc
      p.1.val * Jw.val * ((Jw⁻¹).val * (p.1⁻¹).val * Jw.val)
          = p.1.val * (Jw.val * (Jw⁻¹).val) * (p.1⁻¹).val * Jw.val := by
        simp only [Matrix.mul_assoc]
      _ = p.1.val * 1 * (p.1⁻¹).val * Jw.val := by rw [Units.mul_inv]
      _ = (p.1.val * (p.1⁻¹).val) * Jw.val := by rw [Matrix.mul_one]
      _ = Jw.val := by rw [Units.mul_inv, Matrix.one_mul]
  · intro hmul
    apply Units.ext
    rw [twistedAut_val, transposeGL_val, transposeGL_inv_val, sigmaAdj_refl]
    have hstep1 : Jw.val * p.2.valᵀ = (p.1⁻¹).val * Jw.val := by
      calc
        Jw.val * p.2.valᵀ = (p.1⁻¹).val * (p.1.val * Jw.val * p.2.valᵀ) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = (p.1⁻¹).val * Jw.val := by rw [hmul]
    have hstep2 : p.2.valᵀ = (Jw⁻¹).val * (p.1⁻¹).val * Jw.val := by
      calc
        p.2.valᵀ = (Jw⁻¹).val * (Jw.val * p.2.valᵀ) := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = (Jw⁻¹).val * ((p.1⁻¹).val * Jw.val) := by rw [hstep1]
        _ = (Jw⁻¹).val * (p.1⁻¹).val * Jw.val := by rw [Matrix.mul_assoc]
    have htr := congrArg Matrix.transpose hstep2
    rw [Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul]
      at htr
    rw [htr, Matrix.mul_assoc]

/-- **Split Unitary First-Projection Isomorphism**:
$\mathrm{proj}_1 : U^{\mathrm{split}}(J_w) \simeq* \mathrm{GL}_n(R)$ with inverse
$g \mapsto (g, \tau_{J_w^{\mathsf{T}}}(g))$. -/
def splitUnitaryEquivGL (Jw : GL n R) : splitUnitarySubgroup Jw ≃* GL n R where
  toFun u := u.val.1
  invFun g := ⟨(g, twistedAut (RingEquiv.refl R) (transposeGL Jw) g), rfl⟩
  left_inv u := Subtype.ext (Prod.ext rfl u.property.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[scoped simp] theorem splitUnitaryEquivGL_apply (Jw : GL n R) (u : splitUnitarySubgroup Jw) :
    splitUnitaryEquivGL Jw u = u.val.1 := rfl

@[scoped simp] theorem splitUnitaryEquivGL_symm_fst (Jw : GL n R) (g : GL n R) :
    ((splitUnitaryEquivGL Jw).symm g).val.1 = g := rfl

/-- First component of the quadratic split twisted norm:
$\mathrm{proj}_1(N_{\theta^{\mathrm{split}}_{J_w}, 2}(g_1, g_2)) = g_1 \cdot \tau_{J_w}(g_2)$. -/
theorem fst_cyclicNorm_two_splitTwistedAut (Jw g₁ g₂ : GL n R) :
    (cyclicNorm (splitTwistedAut Jw).toMonoidHom 2 (g₁, g₂)).1 =
      g₁ * twistedAut (RingEquiv.refl R) Jw g₂ := by
  rw [cyclicNorm_two]
  rfl

/-- Second component of the quadratic split twisted norm:
$\mathrm{proj}_2(N_{\theta^{\mathrm{split}}_{J_w}, 2}(g_1, g_2)) =
g_2 \cdot \tau_{J_w^{\mathsf{T}}}(g_1)$. -/
theorem snd_cyclicNorm_two_splitTwistedAut (Jw g₁ g₂ : GL n R) :
    (cyclicNorm (splitTwistedAut Jw).toMonoidHom 2 (g₁, g₂)).2 =
      g₂ * twistedAut (RingEquiv.refl R) (transposeGL Jw) g₁ := by
  rw [cyclicNorm_two]
  rfl

end SplitPlaceConsistency

section SaitoShintaniTrace

variable {k : Type*} [CommRing k] {I : Type*}

/-- Coordinate-swap linear equivalence $S_{\mathrm{swap}}(\varphi)(i, j) = \varphi(j, i)$ on
$I \times I \to k$. -/
def tensorSwapEquiv : (I × I → k) ≃ₗ[k] (I × I → k) where
  toFun φ p := φ (p.2, p.1)
  invFun φ p := φ (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp] theorem tensorSwapEquiv_apply (φ : I × I → k) (p : I × I) :
    tensorSwapEquiv φ p = φ (p.2, p.1) := rfl

/-- Kronecker product matrix
$(M \boxtimes N)_{(i_1, i_2), (j_1, j_2)} = M_{i_1 j_1} N_{i_2 j_2}$. -/
def kroneckerMatrix (M N : Matrix I I k) : Matrix (I × I) (I × I) k :=
  Matrix.of fun p q ↦ M p.1 q.1 * N p.2 q.2

@[scoped simp] theorem kroneckerMatrix_apply (M N : Matrix I I k) (p q : I × I) :
    kroneckerMatrix M N p q = M p.1 q.1 * N p.2 q.2 := rfl

theorem kroneckerMatrix_one [DecidableEq I] :
    kroneckerMatrix (1 : Matrix I I k) (1 : Matrix I I k) = 1 := by
  ext p q
  rw [kroneckerMatrix_apply]
  by_cases h : p = q
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun hp2 ↦ h (Prod.ext h1 hp2)
      rw [Matrix.one_apply_ne h2, mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul]

theorem kroneckerMatrix_mul [Fintype I] (M₁ M₂ N₁ N₂ : Matrix I I k) :
    kroneckerMatrix (M₁ * M₂) (N₁ * N₂) = kroneckerMatrix M₁ N₁ * kroneckerMatrix M₂ N₂ := by
  ext p q
  rw [kroneckerMatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [kroneckerMatrix_apply, kroneckerMatrix_apply]
  ring

section FintypeDecidableSaitoShintani

variable [Fintype I] [DecidableEq I]

/-- Permutation matrix on $I \times I$ representing `tensorSwapEquiv`. -/
def swapPermMatrix : Matrix (I × I) (I × I) k :=
  Matrix.of fun p q ↦ if (p.2, p.1) = q then 1 else 0

theorem toLin'_swapPermMatrix :
    (swapPermMatrix (k := k) (I := I)).toLin' = tensorSwapEquiv.toLinearMap := by
  refine LinearMap.ext fun φ ↦ funext fun p ↦ ?_
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  change (∑ q : I × I, (if (p.2, p.1) = q then (1 : k) else 0) * φ q) = φ (p.2, p.1)
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp
  · intro q _ hne
    have hneq : (p.2, p.1) ≠ q := fun h ↦ hne h.symm
    simp [hneq]
  · intro hnot
    exact absurd (Finset.mem_univ (p.2, p.1)) hnot

theorem swapPermMatrix_mul_kroneckerMatrix (M N : Matrix I I k) :
    swapPermMatrix * kroneckerMatrix N M = kroneckerMatrix M N * swapPermMatrix := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hleft : (∑ r : I × I, swapPermMatrix p r * kroneckerMatrix N M r q) =
      N p.2 q.1 * M p.1 q.2 := by
    rw [Finset.sum_eq_single (p.2, p.1)]
    · simp [swapPermMatrix]
    · intro r _ hne
      have hneq : (p.2, p.1) ≠ r := fun h ↦ hne h.symm
      simp [swapPermMatrix, hneq]
    · intro hnot
      exact absurd (Finset.mem_univ (p.2, p.1)) hnot
  have hright : (∑ r : I × I, kroneckerMatrix M N p r * swapPermMatrix r q) =
      M p.1 q.2 * N p.2 q.1 := by
    rw [Finset.sum_eq_single (q.2, q.1)]
    · have heq : ((q.2, q.1).2, (q.2, q.1).1) = q := Prod.ext rfl rfl
      simp [swapPermMatrix, heq]
    · intro r _ hne
      have hneq : (r.2, r.1) ≠ q := fun h ↦ hne (Prod.ext (congrArg Prod.snd h)
        (congrArg Prod.fst h))
      simp [swapPermMatrix, hneq]
    · intro hnot
      exact absurd (Finset.mem_univ (q.2, q.1)) hnot
  rw [hleft, hright, mul_comm]

/-- Kronecker tensor endomorphism $A \boxtimes B \in \mathrm{End}_k(I \times I \to k)$ associated
to $A, B \in \mathrm{End}_k(I \to k)$. -/
def kroneckerEndo (A B : Module.End k (I → k)) : Module.End k (I × I → k) :=
  Matrix.toLin' (kroneckerMatrix (LinearMap.toMatrix' A) (LinearMap.toMatrix' B))

theorem kroneckerEndo_one :
    kroneckerEndo (1 : Module.End k (I → k)) (1 : Module.End k (I → k)) = 1 := by
  change Matrix.toLin' (kroneckerMatrix (LinearMap.toMatrix' LinearMap.id)
    (LinearMap.toMatrix' LinearMap.id)) = LinearMap.id
  rw [LinearMap.toMatrix'_id, kroneckerMatrix_one, Matrix.toLin'_one]

theorem kroneckerEndo_mul (A₁ A₂ B₁ B₂ : Module.End k (I → k)) :
    kroneckerEndo (A₁ * A₂) (B₁ * B₂) = kroneckerEndo A₁ B₁ * kroneckerEndo A₂ B₂ := by
  rw [kroneckerEndo, kroneckerEndo, kroneckerEndo]
  change Matrix.toLin' (kroneckerMatrix (LinearMap.toMatrix' (A₁.comp A₂))
      (LinearMap.toMatrix' (B₁.comp B₂))) =
    (Matrix.toLin' (kroneckerMatrix (LinearMap.toMatrix' A₁) (LinearMap.toMatrix' B₁))).comp
      (Matrix.toLin' (kroneckerMatrix (LinearMap.toMatrix' A₂) (LinearMap.toMatrix' B₂)))
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, kroneckerMatrix_mul,
    ← Matrix.toLin'_mul]

theorem tensorSwapEquiv_comp_kroneckerEndo (A B : Module.End k (I → k)) :
    tensorSwapEquiv.toLinearMap ∘ₗ kroneckerEndo B A =
      kroneckerEndo A B ∘ₗ tensorSwapEquiv.toLinearMap := by
  rw [← toLin'_swapPermMatrix, kroneckerEndo, kroneckerEndo, ← Matrix.toLin'_mul,
    ← Matrix.toLin'_mul, swapPermMatrix_mul_kroneckerMatrix]

/-- **Saito–Shintani Tensor-Swap Trace Formula**:
$\mathrm{tr}_k((A \boxtimes B) \circ S_{\mathrm{swap}}) = \mathrm{tr}_k(A \circ B)$. -/
theorem saitoShintani_tensorSwap_trace (A B : Module.End k (I → k)) :
    LinearMap.trace k (I × I → k) (kroneckerEndo A B ∘ₗ tensorSwapEquiv.toLinearMap) =
      LinearMap.trace k (I → k) (A ∘ₗ B) := by
  let M := LinearMap.toMatrix' A
  let N := LinearMap.toMatrix' B
  have hAB : A ∘ₗ B = (M * N).toLin' := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  rw [← toLin'_swapPermMatrix, kroneckerEndo, ← Matrix.toLin'_mul, hAB,
    Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, i)]
  · have hsw1 : swapPermMatrix (k := k) (j, i) (i, j) = 1 := by simp [swapPermMatrix]
    rw [hsw1, mul_one, kroneckerMatrix_apply]
  · intro q _ hne
    have hneq : (q.2, q.1) ≠ (i, j) := fun h ↦
      hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hsw0 : swapPermMatrix (k := k) q (i, j) = 0 := by simp [swapPermMatrix, hneq]
    rw [hsw0, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ (j, i)) hnot

/-- External box tensor representation $\rho_1 \boxtimes \rho_2$ of $G_1 \times G_2$ on
$I \times I \to k$. -/
def boxTensorRep {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ρ₁ : Representation k G₁ (I → k)) (ρ₂ : Representation k G₂ (I → k)) :
    Representation k (G₁ × G₂) (I × I → k) where
  toFun p := kroneckerEndo (ρ₁ p.1) (ρ₂ p.2)
  map_one' := by rw [Prod.fst_one, Prod.snd_one, map_one, map_one, kroneckerEndo_one]
  map_mul' p q := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, kroneckerEndo_mul]

@[scoped simp] theorem boxTensorRep_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ρ₁ : Representation k G₁ (I → k)) (ρ₂ : Representation k G₂ (I → k)) (p : G₁ × G₂) :
    boxTensorRep ρ₁ ρ₂ p = kroneckerEndo (ρ₁ p.1) (ρ₂ p.2) := rfl

/-- **Split-Place Local Parameter Consistency**: at a split place where
$\Pi_{\bar{w}} = \Pi_w \circ \tau_{J_w}$, `tensorSwapEquiv` is a
$\theta^{\mathrm{split}}_{J_w}$-intertwiner for $\Pi_w \boxtimes \Pi_{\bar{w}}$, and matching
the split twisted character with the unitary trace along the quadratic split norm forces
$\mathrm{tr}(\Pi_w(g)) = \mathrm{tr}(\pi_v(g))$ and
$\mathrm{tr}(\Pi_{\bar{w}}(g)) = \mathrm{tr}(\pi_v(\tau_{J_w}(g)))$ on $\mathrm{GL}_n(R)$. -/
theorem splitPlace_character_consistency {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (Jw : GL n R) (ρw πv : Representation k (GL n R) (I → k)) :
    let τJw := (twistedAut (RingEquiv.refl R) Jw).toMonoidHom
    let ρbar := twistedRep τJw ρw
    let Fsplit := boxTensorRep ρw ρbar
    let θsplit := (splitTwistedAut Jw).toMonoidHom
    IsTwistedIntertwiner θsplit Fsplit (tensorSwapEquiv (k := k) (I := I)) ∧
      ((∀ g₁ g₂ : GL n R,
          twistedChar Fsplit tensorSwapEquiv (g₁, g₂) =
            LinearMap.trace k (I → k) (πv (cyclicNorm θsplit 2 (g₁, g₂)).1)) →
        (∀ g : GL n R, LinearMap.trace k (I → k) (ρw g) = LinearMap.trace k (I → k) (πv g)) ∧
          (∀ g : GL n R,
            LinearMap.trace k (I → k) (ρbar g) = LinearMap.trace k (I → k) (πv (τJw g)))) := by
  intro τJw ρbar Fsplit θsplit
  refine ⟨fun p ↦ ?_, fun hmatch ↦ ?_⟩
  · change tensorSwapEquiv.toLinearMap ∘ₗ
        kroneckerEndo (ρw (twistedAut (RingEquiv.refl R) Jw p.2))
          (ρw (twistedAut (RingEquiv.refl R) Jw
            (twistedAut (RingEquiv.refl R) (transposeGL Jw) p.1))) =
      kroneckerEndo (ρw p.1) (ρw (twistedAut (RingEquiv.refl R) Jw p.2)) ∘ₗ
        tensorSwapEquiv.toLinearMap
    rw [(twistedAut_transposeGL_comp Jw p.1).2]
    exact tensorSwapEquiv_comp_kroneckerEndo (ρw p.1) (ρw (twistedAut (RingEquiv.refl R) Jw p.2))
  · have hw : ∀ g : GL n R,
        LinearMap.trace k (I → k) (ρw g) = LinearMap.trace k (I → k) (πv g) := by
      intro g
      have h1 := hmatch g 1
      rw [twistedChar_def, boxTensorRep_apply, saitoShintani_tensorSwap_trace,
        fst_cyclicNorm_two_splitTwistedAut, map_one, map_one, mul_one,
        Module.End.one_eq_id, LinearMap.comp_id] at h1
      exact h1
    exact ⟨hw, fun g ↦ hw (τJw g)⟩

end FintypeDecidableSaitoShintani

end SaitoShintaniTrace

/-! ### 2. Conjugate-Self-Dual Weil–Deligne Pairings and KMSW Sign Invariants -/

section KMSWSignsAndPairings

/-- A $(\theta_W, \varepsilon)$-conjugate-self-dual Weil–Deligne pairing $(B, \varepsilon)$ for
$(\rho, N)$ on a $k$-module $V$: left-separating, $\varepsilon$-symmetric with $\varepsilon^2 = 1$,
$\theta_W$-conjugate $W$-invariant, and $N$-skew-adjoint. -/
structure IsCSDWeilDelignePairing {k W V : Type*} [CommRing k] [Group W]
    [AddCommGroup V] [Module k V] (θW : W →* W) (ρ : Representation k W V)
    (N : Module.End k V) (B : LinearMap.BilinForm k V) (ε : k) : Prop where
  sep_left : B.SeparatingLeft
  eps_sq : ε * ε = 1
  eps_symm : ∀ x y : V, B y x = ε * B x y
  conj_inv : ∀ (γ : W) (x y : V), B (ρ (θW γ) x) (ρ γ y) = B x y
  monodromy_skew : ∀ x y : V, B (N x) y + B x (N y) = 0

/-- Standard Kaletha–Mínguez–Shin–White parity sign
$\varepsilon_{\mathrm{KMSW}}(n) = (-1)^{n+1}$. -/
def kmswSign (k : Type*) [CommRing k] (n : ℕ) : k := (-1 : k) ^ (n + 1)

@[scoped simp] theorem kmswSign_zero (k : Type*) [CommRing k] : kmswSign k 0 = -1 := by
  simp [kmswSign]

theorem kmswSign_one (k : Type*) [CommRing k] : kmswSign k 1 = 1 := by
  norm_num [kmswSign]

theorem kmswSign_two (k : Type*) [CommRing k] : kmswSign k 2 = -1 := by
  norm_num [kmswSign]

/-- For every positive rank $n \ge 1$, $(-1)^{n+1} = (-1)^{n-1}$ in any commutative ring $k$. -/
theorem kmswSign_eq_neg_one_pow_pred (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    kmswSign k n = (-1 : k) ^ (n - 1) := by
  have hadd : n + 1 = (n - 1) + 2 := by omega
  rw [kmswSign, hadd, pow_add]
  have hsq : (-1 : k) ^ 2 = 1 := by ring
  rw [hsq, mul_one]

/-- Every $(\theta_W, \varepsilon)$-conjugate-self-dual pairing is two-sided nondegenerate. -/
theorem IsCSDWeilDelignePairing.nondegenerate {k W V : Type*} [CommRing k] [Group W]
    [AddCommGroup V] [Module k V] {θW : W →* W} {ρ : Representation k W V}
    {N : Module.End k V} {B : LinearMap.BilinForm k V} {ε : k}
    (h : IsCSDWeilDelignePairing θW ρ N B ε) : B.Nondegenerate := by
  refine ⟨h.sep_left, fun y hy ↦ h.sep_left y fun x ↦ ?_⟩
  have h0 : B x y = 0 := hy x
  rw [h.eps_symm x y, h0, mul_zero]

/-- Canonical $W$-intertwining map $\Phi_B : \rho \circ \theta_W \to \rho^\vee$ sending
$x \mapsto B(x, -)$. -/
def csdPairingDualIntertwiner {k W V : Type*} [CommRing k] [Group W]
    [AddCommGroup V] [Module k V] {θW : W →* W} {ρ : Representation k W V}
    {N : Module.End k V} {B : LinearMap.BilinForm k V} {ε : k}
    (h : IsCSDWeilDelignePairing θW ρ N B ε) :
    Representation.IntertwiningMap (twistedRep θW ρ) ρ.dual where
  toLinearMap := B
  isIntertwining' γ := by
    ext x y
    change B (ρ (θW γ) x) y = B x (ρ γ⁻¹ y)
    have hinv := h.conj_inv γ x (ρ γ⁻¹ y)
    rwa [ρ.self_inv_apply γ y] at hinv

@[scoped simp] theorem csdPairingDualIntertwiner_apply {k W V : Type*} [CommRing k] [Group W]
    [AddCommGroup V] [Module k V] {θW : W →* W} {ρ : Representation k W V}
    {N : Module.End k V} {B : LinearMap.BilinForm k V} {ε : k}
    (h : IsCSDWeilDelignePairing θW ρ N B ε) (x y : V) :
    csdPairingDualIntertwiner h x y = B x y := rfl

/-- Injectivity of `csdPairingDualIntertwiner` from left-separability of $B$. -/
theorem csdPairingDualIntertwiner_injective {k W V : Type*} [CommRing k] [Group W]
    [AddCommGroup V] [Module k V] {θW : W →* W} {ρ : Representation k W V}
    {N : Module.End k V} {B : LinearMap.BilinForm k V} {ε : k}
    (h : IsCSDWeilDelignePairing θW ρ N B ε) :
    Function.Injective (csdPairingDualIntertwiner h) := by
  intro x x' hxx'
  refine sub_eq_zero.mp (h.sep_left (x - x') fun y ↦ ?_)
  rw [map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.mpr (LinearMap.congr_fun hxx' y)

/-- `csdPairingDualIntertwiner` is a Weil–Deligne morphism intertwining $N$ with $N^\vee = -N^*$. -/
theorem isWeilDeligneHom_csdPairingDualIntertwiner {k W V : Type*} [CommRing k] [Group W]
    [AddCommGroup V] [Module k V] {θW : W →* W} {ρ : Representation k W V}
    {N : Module.End k V} {B : LinearMap.BilinForm k V} {ε : k}
    (h : IsCSDWeilDelignePairing θW ρ N B ε) :
    (csdPairingDualIntertwiner h).IsWeilDeligneHom N (Representation.weilDeligneDualEndo N) := by
  rw [Representation.IntertwiningMap.isWeilDeligneHom_iff]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
    csdPairingDualIntertwiner_apply, Representation.weilDeligneDualEndo_apply_apply]
  exact eq_neg_of_add_eq_zero_left (h.monodromy_skew x y)

/-- Over any field $K$ and finite-dimensional space $V$, a conjugate-self-dual Weil–Deligne
pairing induces a canonical equivalence $\rho \circ \theta_W \xrightarrow{\sim} \rho^\vee$. -/
noncomputable def csdPairingWeilDeligneEquiv {K W V : Type*} [Field K] [Group W]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {θW : W →* W} {ρ : Representation K W V}
    {N : Module.End K V} {B : LinearMap.BilinForm K V} {ε : K}
    (h : IsCSDWeilDelignePairing θW ρ N B ε) :
    (twistedRep θW ρ).Equiv ρ.dual :=
  Representation.Equiv.mk (B.toDual h.nondegenerate) (csdPairingDualIntertwiner h).isIntertwining'

/-- `csdPairingWeilDeligneEquiv` intertwines $N$ with `Representation.weilDeligneDualEndo N`. -/
theorem isWeilDeligneHom_csdPairingWeilDeligneEquiv {K W V : Type*} [Field K] [Group W]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {θW : W →* W} {ρ : Representation K W V}
    {N : Module.End K V} {B : LinearMap.BilinForm K V} {ε : K}
    (h : IsCSDWeilDelignePairing θW ρ N B ε) :
    (csdPairingWeilDeligneEquiv h).toIntertwiningMap.IsWeilDeligneHom
      N (Representation.weilDeligneDualEndo N) :=
  isWeilDeligneHom_csdPairingDualIntertwiner h

/-- Orthogonal direct sum $B_1 \oplus B_2$ of two $k$-bilinear forms on $V_1 \times V_2$. -/
def orthSumBilin {k V₁ V₂ : Type*} [CommRing k] [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂]
    (B₁ : LinearMap.BilinForm k V₁) (B₂ : LinearMap.BilinForm k V₂) :
    LinearMap.BilinForm k (V₁ × V₂) :=
  LinearMap.mk₂ k (fun x y ↦ B₁ x.1 y.1 + B₂ x.2 y.2)
    (fun x x' y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y y' ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

@[scoped simp] theorem orthSumBilin_apply {k V₁ V₂ : Type*} [CommRing k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (B₁ : LinearMap.BilinForm k V₁) (B₂ : LinearMap.BilinForm k V₂) (x y : V₁ × V₂) :
    orthSumBilin B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 := rfl

/-- **Endoscopic Orthogonal Direct Sum of CSD Weil–Deligne Pairings**: two conjugate-self-dual
pairings of matching parity sign $\varepsilon$ assemble on
$(\rho_1 \oplus \rho_2, N_1 \oplus N_2)$. -/
theorem isCSDWeilDelignePairing_orthSum {k W V₁ V₂ : Type*} [CommRing k] [Group W]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {θW : W →* W} {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    {B₁ : LinearMap.BilinForm k V₁} {B₂ : LinearMap.BilinForm k V₂} {ε : k}
    (h₁ : IsCSDWeilDelignePairing θW ρ₁ N₁ B₁ ε)
    (h₂ : IsCSDWeilDelignePairing θW ρ₂ N₂ B₂ ε) :
    IsCSDWeilDelignePairing θW (ρ₁.prod ρ₂) (N₁.prodMap N₂) (orthSumBilin B₁ B₂) ε where
  sep_left x hx := by
    ext
    · refine h₁.sep_left x.1 fun y₁ ↦ ?_
      have hy := hx (y₁, 0)
      simpa only [orthSumBilin_apply, map_zero, add_zero] using hy
    · refine h₂.sep_left x.2 fun y₂ ↦ ?_
      have hy := hx (0, y₂)
      simpa only [orthSumBilin_apply, map_zero, zero_add] using hy
  eps_sq := h₁.eps_sq
  eps_symm x y := by
    rw [orthSumBilin_apply, orthSumBilin_apply, h₁.eps_symm x.1 y.1, h₂.eps_symm x.2 y.2, mul_add]
  conj_inv γ x y := by
    change B₁ (ρ₁ (θW γ) x.1) (ρ₁ γ y.1) + B₂ (ρ₂ (θW γ) x.2) (ρ₂ γ y.2) = B₁ x.1 y.1 + B₂ x.2 y.2
    rw [h₁.conj_inv γ x.1 y.1, h₂.conj_inv γ x.2 y.2]
  monodromy_skew x y := by
    change (B₁ (N₁ x.1) y.1 + B₂ (N₂ x.2) y.2) + (B₁ x.1 (N₁ y.1) + B₂ x.2 (N₂ y.2)) = 0
    have hsum : (B₁ (N₁ x.1) y.1 + B₂ (N₂ x.2) y.2) + (B₁ x.1 (N₁ y.1) + B₂ x.2 (N₂ y.2)) =
        (B₁ (N₁ x.1) y.1 + B₁ x.1 (N₁ y.1)) + (B₂ (N₂ x.2) y.2 + B₂ x.2 (N₂ y.2)) := by ring
    rw [hsum, h₁.monodromy_skew x.1 y.1, h₂.monodromy_skew x.2 y.2, add_zero]

/-- **KMSW Twisted Endoscopic Sign Equalization Law**: for any partition $n = n_1 + n_2$,
$(-1)^{n_2} \varepsilon_{\mathrm{KMSW}}(n_1) = (-1)^{n_1} \varepsilon_{\mathrm{KMSW}}(n_2) =
\varepsilon_{\mathrm{KMSW}}(n_1 + n_2)$. -/
theorem kmswSign_endoscopic_twist_eq (k : Type*) [CommRing k] (n₁ n₂ : ℕ) :
    (-1 : k) ^ n₂ * kmswSign k n₁ = kmswSign k (n₁ + n₂) ∧
      (-1 : k) ^ n₁ * kmswSign k n₂ = kmswSign k (n₁ + n₂) := by
  simp only [kmswSign, ← pow_add]
  have h1 : n₂ + (n₁ + 1) = n₁ + n₂ + 1 := by omega
  have h2 : n₁ + (n₂ + 1) = n₁ + n₂ + 1 := by omega
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- Any Weil–Deligne equivalence preserves monodromy-weighted traces
$\mathrm{tr}_k(\rho(\gamma) \circ N^r)$ for all $\gamma \in W$ and $r \in \mathbb{N}$. -/
theorem weilDeligneEquiv_trace_pow_eq {k W V₁ V₂ : Type*} [CommRing k] [Monoid W]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (e : ρ₁.Equiv ρ₂) (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) (γ : W) (r : ℕ) :
    LinearMap.trace k V₁ (ρ₁ γ ∘ₗ N₁ ^ r) = LinearMap.trace k V₂ (ρ₂ γ ∘ₗ N₂ ^ r) := by
  have hconj : e.toLinearEquiv.conj (ρ₁ γ ∘ₗ N₁ ^ r) = ρ₂ γ ∘ₗ N₂ ^ r := by
    ext y
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap γ
      ((N₁ ^ r) (e.toLinearEquiv.symm y))
    have h2 := (he.pow r).apply (e.toLinearEquiv.symm y)
    change e.toLinearEquiv (ρ₁ γ ((N₁ ^ r) (e.toLinearEquiv.symm y))) = ρ₂ γ ((N₂ ^ r) y)
    change e.toLinearEquiv (ρ₁ γ ((N₁ ^ r) (e.toLinearEquiv.symm y))) =
      ρ₂ γ (e.toLinearEquiv ((N₁ ^ r) (e.toLinearEquiv.symm y))) at h1
    change e.toLinearEquiv ((N₁ ^ r) (e.toLinearEquiv.symm y)) =
      (N₂ ^ r) (e.toLinearEquiv (e.toLinearEquiv.symm y)) at h2
    rw [e.toLinearEquiv.apply_symm_apply y] at h2
    rw [h1, h2]
  rw [← hconj, LinearMap.trace_conj']

/-- Any Weil–Deligne equivalence induces $k$-linear equivalences
$\ker(N_1^r) \simeq_k \ker(N_2^r)$ and $\mathrm{im}(N_1^r) \simeq_k \mathrm{im}(N_2^r)$. -/
theorem weilDeligneEquiv_ker_pow_equiv {k W V₁ V₂ : Type*} [CommRing k] [Monoid W]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (e : ρ₁.Equiv ρ₂) (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) (r : ℕ) :
    Nonempty (LinearMap.ker (N₁ ^ r) ≃ₗ[k] LinearMap.ker (N₂ ^ r)) ∧
      Nonempty (LinearMap.range (N₁ ^ r) ≃ₗ[k] LinearMap.range (N₂ ^ r)) := by
  have he_symm := e.symm_isWeilDeligneHom he
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · exact
      { toFun := fun v ↦ ⟨e v.val, he.mem_ker_pow r v.property⟩
        invFun := fun w ↦ ⟨e.symm w.val, he_symm.mem_ker_pow r w.property⟩
        left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
        map_add' := fun u v ↦ Subtype.ext (map_add e u.val v.val)
        map_smul' := fun c v ↦ Subtype.ext (map_smul e c v.val) }
  · exact
      { toFun := fun v ↦ ⟨e v.val, he.mem_range_pow r v.property⟩
        invFun := fun w ↦ ⟨e.symm w.val, he_symm.mem_range_pow r w.property⟩
        left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
        map_add' := fun u v ↦ Subtype.ext (map_add e u.val v.val)
        map_smul' := fun c v ↦ Subtype.ext (map_smul e c v.val) }

/-- Principal nilpotent endomorphism $N_{\mathrm{St}}(v_0, v_1) = (v_1, 0)$ on
$\mathrm{Fin}\,2 \to k$. -/
def principalNilpotentTwo (k : Type*) [CommRing k] : Module.End k (Fin 2 → k) where
  toFun x i := if i = 0 then x 1 else 0
  map_add' x y := by
    ext i
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]

@[scoped simp] theorem principalNilpotentTwo_zero {k : Type*} [CommRing k] (x : Fin 2 → k) :
    principalNilpotentTwo k x 0 = x 1 := rfl

@[scoped simp] theorem principalNilpotentTwo_one {k : Type*} [CommRing k] (x : Fin 2 → k) :
    principalNilpotentTwo k x 1 = 0 := rfl

/-- **Rank-$2$ Steinberg Forced Symplectic KMSW Parity**: over any integral domain $k$, any
$(\theta_W, \varepsilon)$-conjugate-self-dual pairing on $(\rho, N_{\mathrm{St}})$ satisfies
$\varepsilon = -1 = \varepsilon_{\mathrm{KMSW}}(2)$. -/
theorem steinberg_kmsw_sign_eq_neg_one {k W : Type*} [CommRing k] [IsDomain k] [Group W]
    {θW : W →* W} {ρ : Representation k W (Fin 2 → k)}
    {B : LinearMap.BilinForm k (Fin 2 → k)} {ε : k}
    (h : IsCSDWeilDelignePairing θW ρ (principalNilpotentTwo k) B ε) :
    ε = -1 ∧ ε = kmswSign k 2 := by
  let e0 : Fin 2 → k := ![1, 0]
  let e1 : Fin 2 → k := ![0, 1]
  have hNe0 : principalNilpotentTwo k e0 = 0 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hNe1 : principalNilpotentTwo k e1 = e0 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hb00 : B e0 e0 = 0 := by
    have hsk := h.monodromy_skew e0 e1
    rw [hNe0, hNe1, map_zero, LinearMap.zero_apply, zero_add] at hsk
    exact hsk
  have hb01_ne : B e0 e1 ≠ 0 := by
    intro hb01
    have hall : ∀ y : Fin 2 → k, B e0 y = 0 := by
      intro y
      have hy : y = y 0 • e0 + y 1 • e1 := by
        ext i
        fin_cases i
        · simp [e0, e1]
        · simp [e0, e1]
      rw [hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb00, hb01,
        mul_zero, mul_zero, add_zero]
    have he0_zero : e0 = 0 := h.sep_left e0 hall
    have h10 : (1 : k) = 0 := congrFun he0_zero 0
    exact one_ne_zero h10
  have hsk11 := h.monodromy_skew e1 e1
  rw [hNe1, h.eps_symm e0 e1] at hsk11
  have hprod : (1 + ε) * B e0 e1 = 0 := by
    calc
      (1 + ε) * B e0 e1 = B e0 e1 + ε * B e0 e1 := by ring
      _ = 0 := hsk11
  have h1eps : 1 + ε = 0 := (mul_eq_zero.mp hprod).resolve_right hb01_ne
  have heps : ε = -1 := eq_neg_of_add_eq_zero_right h1eps
  exact ⟨heps, heps.trans (kmswSign_two k).symm⟩

end KMSWSignsAndPairings

/-! ### 3. Vandermonde Power-Sum Rigidity and Global Weak-to-Strong Base Change -/

section VandermondeAndStrongUpgrade

/-- **Vandermonde Positive-Power Weight Vanishing**: over an integral domain $R$, if
$\lambda : \mathrm{Fin}\,d \to R$ is injective with $\lambda_i \neq 0$ and
$\sum_i c_i \lambda_i^{m+1} = 0$ for all $m \in \mathrm{Fin}\,d$, then $c = 0$. -/
theorem weights_eq_zero_of_powerSum_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {d : ℕ} {lam c : Fin d → R} (hlam_inj : Function.Injective lam)
    (hlam_ne : ∀ i : Fin d, lam i ≠ 0)
    (hsum : ∀ m : Fin d, (∑ i : Fin d, c i * lam i ^ ((m : ℕ) + 1)) = 0) : c = 0 := by
  let v : Fin d → R := fun i ↦ c i * lam i
  have hv0 : v = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hlam_inj fun m ↦ ?_
    rw [← hsum m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [v]
    rw [pow_succ]
    ring
  ext i
  have hvi : c i * lam i = 0 := congrFun hv0 i
  exact (mul_eq_zero.mp hvi).resolve_right (hlam_ne i)

/-- **Vandermonde Positive-Power Weight Uniqueness**: matching $\sum_i c_i \lambda_i^{m+1}$ for
all $m \in \mathrm{Fin}\,d$ forces $c = c'$. -/
theorem weights_eq_of_powerSum_eq {R : Type*} [CommRing R] [IsDomain R]
    {d : ℕ} {lam c c' : Fin d → R} (hlam_inj : Function.Injective lam)
    (hlam_ne : ∀ i : Fin d, lam i ≠ 0)
    (hsum : ∀ m : Fin d,
      (∑ i : Fin d, c i * lam i ^ ((m : ℕ) + 1)) =
        (∑ i : Fin d, c' i * lam i ^ ((m : ℕ) + 1))) : c = c' := by
  have hdiff : c - c' = 0 := by
    refine weights_eq_zero_of_powerSum_eq_zero hlam_inj hlam_ne fun m ↦ ?_
    have hrew : (∑ i : Fin d, (c - c') i * lam i ^ ((m : ℕ) + 1)) =
        (∑ i : Fin d, c i * lam i ^ ((m : ℕ) + 1)) -
          (∑ i : Fin d, c' i * lam i ^ ((m : ℕ) + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.sub_apply, sub_mul]
    rw [hrew, hsum m, sub_self]
  ext i
  exact sub_eq_zero.mp (congrFun hdiff i)

/-- Multiset of Frobenius eigenvalues attached to an ordered tuple
$\alpha : \mathrm{Fin}\,n \to K^\times$. -/
def eigenvalueMultiset {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → Kˣ) : Multiset Kˣ :=
  Finset.univ.val.map α

theorem count_eigenvalueMultiset {K : Type*} [CommRing K] [DecidableEq Kˣ]
    {n : ℕ} (α : Fin n → Kˣ) (u : Kˣ) :
    (eigenvalueMultiset α).count u = (Finset.univ.filter fun j : Fin n ↦ α j = u).card := by
  rw [eigenvalueMultiset, Multiset.count_map]
  change (Multiset.filter (fun j : Fin n ↦ u = α j) Finset.univ.val).card =
    (Finset.filter (fun j : Fin n ↦ α j = u) Finset.univ).card
  rw [Finset.card_def]
  congr 1
  refine Multiset.filter_congr fun j _ ↦ eq_comm

lemma sum_pow_eq_sum_count_mul {K : Type*} [CommRing K] [DecidableEq Kˣ]
    {n : ℕ} (α : Fin n → Kˣ) (S : Finset Kˣ) (hS : ∀ j : Fin n, α j ∈ S) (p : ℕ) :
    (∑ j : Fin n, (α j : K) ^ p) =
      ∑ u ∈ S, ((eigenvalueMultiset α).count u : K) * (u : K) ^ p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := α) (t := S) (fun j _ ↦ hS j)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hconst : (∑ j ∈ Finset.univ with α j = u, (α j : K) ^ p) =
      ∑ _j ∈ Finset.univ with α _j = u, (u : K) ^ p := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, count_eigenvalueMultiset]

/-- **Vandermonde Frobenius Eigenvalue Multiset Rigidity**: over a field $K$ of characteristic $0$,
matching power sums $\sum_{j=1}^n \alpha_j^p = \sum_{j=1}^n \beta_j^p$ for $1 \le p \le 2n$
uniquely determines the exact multiset of eigenvalues in $K^\times$. -/
theorem eigenvalueMultiset_eq_of_powerSum_eq {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (α β : Fin n → Kˣ)
    (hpow : ∀ p : ℕ, 1 ≤ p → p ≤ 2 * n →
      (∑ j : Fin n, (α j : K) ^ p) = (∑ j : Fin n, (β j : K) ^ p)) :
    eigenvalueMultiset α = eigenvalueMultiset β := by
  classical
  let S : Finset Kˣ := Finset.univ.image α ∪ Finset.univ.image β
  have hcard : S.card ≤ 2 * n := by
    calc
      S.card ≤ (Finset.univ.image α).card + (Finset.univ.image β).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * n := by
        rw [Finset.card_fin]
        omega
  have hαS : ∀ j : Fin n, α j ∈ S := fun j ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ j))
  have hβS : ∀ j : Fin n, β j ∈ S := fun j ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  let e : S ≃ Fin S.card := S.equivFin
  let lam : Fin S.card → K := fun i ↦ (((e.symm i : S) : Kˣ) : K)
  have hlam_inj : Function.Injective lam := by
    intro i₁ i₂ hi
    exact e.symm.injective (Subtype.ext (Units.ext hi))
  have hlam_ne : ∀ i : Fin S.card, lam i ≠ 0 := fun i ↦ Units.ne_zero ((e.symm i : S) : Kˣ)
  let c₁ : Fin S.card → K := fun i ↦ ((eigenvalueMultiset α).count ((e.symm i : S) : Kˣ) : K)
  let c₂ : Fin S.card → K := fun i ↦ ((eigenvalueMultiset β).count ((e.symm i : S) : Kˣ) : K)
  have hreindex : ∀ (γ : Fin n → Kˣ) (hγ : ∀ j, γ j ∈ S) (p : ℕ),
      (∑ i : Fin S.card,
          ((eigenvalueMultiset γ).count ((e.symm i : S) : Kˣ) : K) * lam i ^ p) =
        ∑ j : Fin n, (γ j : K) ^ p := by
    intro γ hγ p
    rw [sum_pow_eq_sum_count_mul γ S hγ p, ← Finset.sum_attach S]
    exact Equiv.sum_comp e.symm
      (fun u : S ↦ ((eigenvalueMultiset γ).count (u : Kˣ) : K) * ((u : Kˣ) : K) ^ p)
  have hc_eq : c₁ = c₂ := by
    refine weights_eq_of_powerSum_eq hlam_inj hlam_ne fun m ↦ ?_
    have hp1 : 1 ≤ (m : ℕ) + 1 := by omega
    have hp2 : (m : ℕ) + 1 ≤ 2 * n := by omega
    rw [hreindex α hαS ((m : ℕ) + 1), hreindex β hβS ((m : ℕ) + 1)]
    exact hpow ((m : ℕ) + 1) hp1 hp2
  rw [Multiset.ext]
  intro u
  by_cases hu : u ∈ S
  · let idx : Fin S.card := e ⟨u, hu⟩
    have hci : c₁ idx = c₂ idx := congrFun hc_eq idx
    dsimp [c₁, c₂, idx] at hci
    rw [e.symm_apply_apply] at hci
    exact Nat.cast_injective hci
  · have hα0 : (eigenvalueMultiset α).count u = 0 := by
      rw [count_eigenvalueMultiset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hju
      exact hu (hju ▸ hαS j)
    have hβ0 : (eigenvalueMultiset β).count u = 0 := by
      rw [count_eigenvalueMultiset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hju
      exact hu (hju ▸ hβS j)
    rw [hα0, hβ0]

/-- **Satake Reverse-Polynomial Rigidity**: matching power sums across $1 \le p \le 2n$ over a
characteristic-$0$ field forces identical reverse characteristic polynomials
$\prod_j (1 - \alpha_j X) = \prod_j (1 - \beta_j X)$. -/
theorem satakePoly_eq_of_powerSum_eq {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (α β : Fin n → Kˣ)
    (hpow : ∀ p : ℕ, 1 ≤ p → p ≤ 2 * n →
      (∑ j : Fin n, (α j : K) ^ p) = (∑ j : Fin n, (β j : K) ^ p)) :
    (∏ j : Fin n, (1 - Polynomial.C (α j : K) * Polynomial.X)) =
      (∏ j : Fin n, (1 - Polynomial.C (β j : K) * Polynomial.X)) := by
  have hms := eigenvalueMultiset_eq_of_powerSum_eq α β hpow
  have hprod : ∀ γ : Fin n → Kˣ,
      (∏ j : Fin n, (1 - Polynomial.C (γ j : K) * Polynomial.X)) =
        ((eigenvalueMultiset γ).map
          (fun u : Kˣ ↦ 1 - Polynomial.C (u : K) * Polynomial.X)).prod := by
    intro γ
    rw [eigenvalueMultiset, Multiset.map_map]
    rfl
  rw [hprod α, hprod β, hms]

/-- **Monodromy-Graded Jordan and Frobenius Rigidity**: matching power sums for $p = 0$ and
$1 \le p \le n_r + m_r$ at each monodromy grade $r \in \mathrm{Fin}\,d$ forces $n_r = m_r$ and
exact equality of Frobenius eigenvalue multisets at every grade $r$. -/
theorem gradedRanks_and_multisets_eq_of_traces {K : Type*} [Field K] [CharZero K]
    {d : ℕ} {nr mr : Fin d → ℕ}
    (α : ∀ r : Fin d, Fin (nr r) → Kˣ) (β : ∀ r : Fin d, Fin (mr r) → Kˣ)
    (htr : ∀ r : Fin d, ∀ p : ℕ, p ≤ nr r + mr r →
      (∑ j : Fin (nr r), (α r j : K) ^ p) = (∑ j : Fin (mr r), (β r j : K) ^ p)) :
    (∀ r : Fin d, nr r = mr r) ∧
      (∀ r : Fin d, eigenvalueMultiset (α r) = eigenvalueMultiset (β r)) := by
  have hranks : ∀ r : Fin d, nr r = mr r := by
    intro r
    have h0 := htr r 0 (Nat.zero_le _)
    simp only [pow_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h0
    exact Nat.cast_injective h0
  refine ⟨hranks, fun r ↦ ?_⟩
  have hnr : nr r = mr r := hranks r
  let β' : Fin (nr r) → Kˣ := fun j ↦ β r (Fin.cast hnr j)
  have hβ_ms : eigenvalueMultiset β' = eigenvalueMultiset (β r) := by
    let eqv : Fin (nr r) ≃ Fin (mr r) := finCongr hnr
    have huniv : (Finset.univ : Finset (Fin (nr r))).map eqv.toEmbedding = Finset.univ := by
      ext j
      simp
    have hval : (Finset.univ : Finset (Fin (nr r))).val.map eqv =
        (Finset.univ : Finset (Fin (mr r))).val := congrArg Finset.val huniv
    rw [eigenvalueMultiset, eigenvalueMultiset, ← hval, Multiset.map_map]
    rfl
  have hβ_sum : ∀ p : ℕ,
      (∑ j : Fin (nr r), (β' j : K) ^ p) = (∑ j : Fin (mr r), (β r j : K) ^ p) := by
    intro p
    exact Equiv.sum_comp (finCongr hnr) (fun j : Fin (mr r) ↦ (β r j : K) ^ p)
  rw [← hβ_ms]
  refine eigenvalueMultiset_eq_of_powerSum_eq (α r) β' fun p hp1 hp2 ↦ ?_
  have hp_le : p ≤ nr r + mr r := by omega
  rw [hβ_sum p]
  exact htr r p hp_le

/-- **Global Weak-to-Strong Cyclic Base Change Theorem** (Labesse–Shin–KMSW):
combining Labesse's Euler–Poincaré stabilized isolation outside $S$, split-place Saito–Shintani
twisted trace projection at split places inside $S$, and Shin–KMSW monodromy-graded character and
parity matching at ramified places inside $S$ upgrades weak base change to strong local parameter
consistency across *all* places:
1. outside $S$, exact equality of unramified Frobenius eigenvalue multisets and Satake reverse
   characteristic polynomials,
2. at every split place in $S$, exact component character consistency
   $\mathrm{tr}(\Pi_w(g)) = \mathrm{tr}(\pi_v(g))$ and
   $\mathrm{tr}(\Pi_{\bar{w}}(g)) = \mathrm{tr}(\pi_v(\tau_{J_w}(g)))$,
3. at every ramified place in $S$ with elliptic endoscopic partition $n_1(u) + n_2(u) = n$,
   equality of all monodromy-graded Jordan ranks, graded Frobenius eigenvalue multisets, and
   twisted endoscopic KMSW parity signs equalizing to $\varepsilon_{\mathrm{KMSW}}(n)$. -/
theorem weak_to_strong_cyclic_base_change {K Γ : Type*} [Field K] [CharZero K] [Group Γ]
    {ι 𝒱 V_split I_split : Type*} [Fintype ι] [Fintype I_split] [DecidableEq I_split]
    {n d_ep d_wd : ℕ}
    {M : ι → Fin d_ep → Type*} [∀ i q, AddCommGroup (M i q)] [∀ i q, Module K (M i q)]
    (H : ∀ i : ι, ∀ q : Fin d_ep, Representation K Γ (M i q))
    (i₀ : ι) {q₀ : Fin d_ep} {mμ : ℕ} (hreg : IsMiddleDegreeCohomological (H i₀) q₀ mμ)
    (hpar : ∀ i : ι, i ≠ i₀ → Nonempty (HasOddParityShift (H i)))
    {c : ι → K} (hc₀ : c i₀ ≠ 0) (S : Finset 𝒱)
    (θ_dual : GL (Fin n) K →* GL (Fin n) K) (ℓ : ℕ)
    (α_unram : ι → 𝒱 → Fin n → Kˣ) (β_norm : 𝒱 → Fin n → Kˣ)
    (A : 𝒱 → GL (Fin n) K)
    (hnorm_diag : ∀ v : 𝒱, v ∉ S → ∀ m : ℕ, 1 ≤ m →
      (((cyclicNorm θ_dual ℓ (A v)).val ^ m).trace) = ∑ j : Fin n, (β_norm v j : K) ^ m)
    (hstab : ∀ v : 𝒱, v ∉ S → ∀ m : ℕ, 1 ≤ m →
      (∑ i : ι, c i * eulerPoincareTrace (H i) 1 *
          (((diagSatakeGL (α_unram i v)).val ^ m).trace)) =
        c i₀ * eulerPoincareTrace (H i₀) 1 * (((cyclicNorm θ_dual ℓ (A v)).val ^ m).trace))
    (Jw : V_split → GL (Fin n) K)
    (ρw πv : V_split → Representation K (GL (Fin n) K) (I_split → K))
    (hsplit : ∀ w : V_split, ∀ g₁ g₂ : GL (Fin n) K,
      twistedChar
          (boxTensorRep (ρw w) (twistedRep (twistedAut (RingEquiv.refl K) (Jw w)).toMonoidHom
            (ρw w)))
          tensorSwapEquiv (g₁, g₂) =
        LinearMap.trace K (I_split → K)
          (πv w (cyclicNorm (splitTwistedAut (Jw w)).toMonoidHom 2 (g₁, g₂)).1))
    {V_ram : Type*} {nr mr : V_ram → Fin d_wd → ℕ}
    (α_ram : ∀ u : V_ram, ∀ r : Fin d_wd, Fin (nr u r) → Kˣ)
    (β_ram : ∀ u : V_ram, ∀ r : Fin d_wd, Fin (mr u r) → Kˣ)
    (n₁ n₂ : V_ram → ℕ) (ε_ram : V_ram → K)
    (hram_tr : ∀ u : V_ram, ∀ r : Fin d_wd, ∀ p : ℕ, p ≤ nr u r + mr u r →
      (∑ j : Fin (nr u r), (α_ram u r j : K) ^ p) =
        (∑ j : Fin (mr u r), (β_ram u r j : K) ^ p))
    (hpart : ∀ u : V_ram, n₁ u + n₂ u = n)
    (hram_sign : ∀ u : V_ram, ε_ram u = (-1 : K) ^ (n₂ u) * kmswSign K (n₁ u)) :
    IsWeakCyclicBaseChange S θ_dual ℓ A (fun v ↦ diagSatakeGL (α_unram i₀ v)) ∧
      (∀ v : 𝒱, v ∉ S →
        eigenvalueMultiset (α_unram i₀ v) = eigenvalueMultiset (β_norm v) ∧
          (∏ j : Fin n, (1 - Polynomial.C (α_unram i₀ v j : K) * Polynomial.X)) =
            (∏ j : Fin n, (1 - Polynomial.C (β_norm v j : K) * Polynomial.X))) ∧
      (∀ w : V_split, ∀ g : GL (Fin n) K,
        LinearMap.trace K (I_split → K) (ρw w g) = LinearMap.trace K (I_split → K) (πv w g) ∧
          LinearMap.trace K (I_split → K)
              (twistedRep (twistedAut (RingEquiv.refl K) (Jw w)).toMonoidHom (ρw w) g) =
            LinearMap.trace K (I_split → K)
              (πv w ((twistedAut (RingEquiv.refl K) (Jw w)).toMonoidHom g))) ∧
      (∀ u : V_ram,
        (∀ r : Fin d_wd, nr u r = mr u r) ∧
          (∀ r : Fin d_wd, eigenvalueMultiset (α_ram u r) = eigenvalueMultiset (β_ram u r)) ∧
          ε_ram u = kmswSign K n ∧
          (-1 : K) ^ (n₁ u) * kmswSign K (n₂ u) = kmswSign K n) := by
  have hweak : IsWeakCyclicBaseChange S θ_dual ℓ A (fun v ↦ diagSatakeGL (α_unram i₀ v)) :=
    labesse_stabilized_weak_base_change H i₀ hreg hpar hc₀ S θ_dual ℓ A
      (fun i v ↦ diagSatakeGL (α_unram i v)) hstab
  refine ⟨hweak, ?_, ?_, ?_⟩
  · intro v hv
    have hpow : ∀ p : ℕ, 1 ≤ p → p ≤ 2 * n →
        (∑ j : Fin n, (α_unram i₀ v j : K) ^ p) = (∑ j : Fin n, (β_norm v j : K) ^ p) := by
      intro p hp1 _
      rw [← trace_pow_diagSatakeGL (α_unram i₀ v) p, hweak v hv p hp1, hnorm_diag v hv p hp1]
    exact ⟨eigenvalueMultiset_eq_of_powerSum_eq _ _ hpow,
      satakePoly_eq_of_powerSum_eq _ _ hpow⟩
  · intro w g
    have hsp := (splitPlace_character_consistency (k := K) (Jw w) (ρw w) (πv w)).2 (hsplit w)
    exact ⟨hsp.1 g, hsp.2 g⟩
  · intro u
    have hgr := gradedRanks_and_multisets_eq_of_traces (α_ram u) (β_ram u) (hram_tr u)
    have htw := kmswSign_endoscopic_twist_eq K (n₁ u) (n₂ u)
    rw [hpart u] at htw
    exact ⟨hgr.1, hgr.2, (hram_sign u).trans htw.1, htw.2⟩

end VandermondeAndStrongUpgrade

/-! ### 4. Explicit Split/Ramified Producers and Sharpness Counterexamples -/

section ProducersAndSharpness

/-- Standard symplectic form $B_{\mathrm{symp}}(x, y) = x_0 y_1 - x_1 y_0$ on $\mathbb{Q}^2$. -/
def stdSymplecticBilinQ : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y ↦ x 0 * y 1 - x 1 * y 0)
    (fun x x' y ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun x y y' ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

@[scoped simp] theorem stdSymplecticBilinQ_apply (x y : Fin 2 → ℚ) :
    stdSymplecticBilinQ x y = x 0 * y 1 - x 1 * y 0 := rfl

lemma stdSymplecticBilinQ_separatingLeft : stdSymplecticBilinQ.SeparatingLeft := by
  intro x hx
  have h1 := hx ![0, 1]
  have h0 := hx ![1, 0]
  simp only [stdSymplecticBilinQ_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h0
  ext i
  fin_cases i
  · exact h1
  · exact h0

/-- Rank-$2$ diagonal Weil representation $\rho_{\mathrm{symp}}(\mathrm{ofAdd}\,m)(x_0, x_1) =
(2^m x_0, 2^{-m} x_1)$ of $\mathrm{Multiplicative}\,\mathbb{Z}$ over $\mathbb{Q}$. -/
def sympWeilRepQ : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) where
  toFun w :=
    { toFun x i := if i = 0 then (2 : ℚ) ^ w.toAdd * x 0 else ((2 : ℚ) ^ w.toAdd)⁻¹ * x 1
      map_add' x y := by
        ext i
        by_cases hi : i = 0
        · simp [hi, mul_add]
        · simp [hi, mul_add]
      map_smul' c x := by
        ext i
        by_cases hi : i = 0
        · simp [hi, mul_left_comm]
        · simp [hi, mul_left_comm] }
  map_one' := LinearMap.ext fun x ↦ funext fun i ↦ by
    fin_cases i
    · simp
    · simp
  map_mul' w₁ w₂ := LinearMap.ext fun x ↦ funext fun i ↦ by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    by_cases hi : i = 0
    · subst hi
      simp [toAdd_mul, zpow_add₀ h2, mul_assoc]
    · change (if i = 0 then (2 : ℚ) ^ (w₁ * w₂).toAdd * x 0 else
          ((2 : ℚ) ^ (w₁ * w₂).toAdd)⁻¹ * x 1) =
        (if i = 0 then (2 : ℚ) ^ w₁.toAdd * ((2 : ℚ) ^ w₂.toAdd * x 0)
          else ((2 : ℚ) ^ w₁.toAdd)⁻¹ * (((2 : ℚ) ^ w₂.toAdd)⁻¹ * x 1))
      simp only [hi, ↓reduceIte, toAdd_mul, zpow_add₀ h2, DivisionMonoid.mul_inv_rev]
      ring

@[scoped simp] theorem sympWeilRepQ_zero (w : Multiplicative ℤ) (x : Fin 2 → ℚ) :
    sympWeilRepQ w x 0 = (2 : ℚ) ^ w.toAdd * x 0 := rfl

@[scoped simp] theorem sympWeilRepQ_one (w : Multiplicative ℤ) (x : Fin 2 → ℚ) :
    sympWeilRepQ w x 1 = ((2 : ℚ) ^ w.toAdd)⁻¹ * x 1 := rfl

/-- Scale character $\chi_4(\mathrm{ofAdd}\,m) = 4^m$ on $\mathrm{Multiplicative}\,\mathbb{Z}$. -/
def scaleFourCharQ : Multiplicative ℤ →* ℚˣ :=
  zpowersHom ℚˣ (Units.mk0 (4 : ℚ) (by norm_num))

@[scoped simp] theorem val_scaleFourCharQ (w : Multiplicative ℤ) :
    (scaleFourCharQ w : ℚ) = (4 : ℚ) ^ w.toAdd := by
  simp [scaleFourCharQ]

/-- **Ground Producer 1 (`splitRankTwoParameter`)**: unramified rank-$2$ conjugate-symplectic
Weil–Deligne parameter $(\rho_{\mathrm{symp}}, 0)$ with $(B_{\mathrm{symp}}, -1)$ and split
unitary group isomorphism witness over $\mathbb{Q}$. -/
theorem splitRankTwoParameter :
    (sympWeilRepQ.IsWeilDeligne scaleFourCharQ 0) ∧
      IsCSDWeilDelignePairing (MonoidHom.id (Multiplicative ℤ))
        sympWeilRepQ 0 stdSymplecticBilinQ (-1) ∧
      kmswSign ℚ 2 = -1 ∧
      ((1 : GL (Fin 2) ℚ), (1 : GL (Fin 2) ℚ)) ∈ splitUnitarySubgroup (1 : GL (Fin 2) ℚ) ∧
      splitUnitaryEquivGL (1 : GL (Fin 2) ℚ)
        ⟨(1, 1), (splitUnitarySubgroup (1 : GL (Fin 2) ℚ)).one_mem⟩ = 1 := by
  refine ⟨Representation.isWeilDeligne_zero scaleFourCharQ sympWeilRepQ, ?_,
    kmswSign_two ℚ, (splitUnitarySubgroup (1 : GL (Fin 2) ℚ)).one_mem, rfl⟩
  refine
    { sep_left := stdSymplecticBilinQ_separatingLeft
      eps_sq := by norm_num
      eps_symm := fun x y ↦ by
        simp only [stdSymplecticBilinQ_apply]
        ring
      conj_inv := fun γ x y ↦ by
        have hnz : (2 : ℚ) ^ γ.toAdd ≠ 0 := zpow_ne_zero γ.toAdd (by norm_num)
        simp only [MonoidHom.id_apply, stdSymplecticBilinQ_apply, sympWeilRepQ_zero,
          sympWeilRepQ_one]
        have hmul : (2 : ℚ) ^ γ.toAdd * x 0 * (((2 : ℚ) ^ γ.toAdd)⁻¹ * y 1) -
            ((2 : ℚ) ^ γ.toAdd)⁻¹ * x 1 * ((2 : ℚ) ^ γ.toAdd * y 0) =
            ((2 : ℚ) ^ γ.toAdd * ((2 : ℚ) ^ γ.toAdd)⁻¹) * (x 0 * y 1 - x 1 * y 0) := by ring
        rw [hmul, mul_inv_cancel₀ hnz, one_mul]
      monodromy_skew := fun x y ↦ by simp }

lemma isMonodromy_sympWeilRepQ_principal :
    sympWeilRepQ.IsMonodromy scaleFourCharQ (principalNilpotentTwo ℚ) := by
  rw [Representation.isMonodromy_iff]
  intro w
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, principalNilpotentTwo_zero,
      sympWeilRepQ_zero, sympWeilRepQ_one, val_scaleFourCharQ, Pi.smul_apply, smul_eq_mul]
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have h4 : (4 : ℚ) ^ w.toAdd = (2 : ℚ) ^ w.toAdd * (2 : ℚ) ^ w.toAdd := by
      rw [← mul_zpow]
      norm_num
    rw [h4]
    have hcancel : (2 : ℚ) ^ w.toAdd * (2 : ℚ) ^ w.toAdd * (((2 : ℚ) ^ w.toAdd)⁻¹ * x 1) =
        (2 : ℚ) ^ w.toAdd * ((2 : ℚ) ^ w.toAdd * ((2 : ℚ) ^ w.toAdd)⁻¹) * x 1 := by ring
    rw [hcancel, mul_inv_cancel₀ (zpow_ne_zero w.toAdd h2), mul_one]
  · have hi1 : i = 1 := by omega
    subst hi1
    simp

lemma isNilpotent_principalNilpotentTwo (k : Type*) [CommRing k] :
    IsNilpotent (principalNilpotentTwo k) := by
  refine ⟨2, LinearMap.ext fun x ↦ funext fun i ↦ ?_⟩
  fin_cases i
  · rfl
  · rfl

lemma isCSD_steinberg_symp :
    IsCSDWeilDelignePairing (MonoidHom.id (Multiplicative ℤ))
      sympWeilRepQ (principalNilpotentTwo ℚ) stdSymplecticBilinQ (-1) where
  sep_left := stdSymplecticBilinQ_separatingLeft
  eps_sq := by norm_num
  eps_symm x y := by
    simp only [stdSymplecticBilinQ_apply]
    ring
  conj_inv := splitRankTwoParameter.2.1.conj_inv
  monodromy_skew x y := by
    simp only [stdSymplecticBilinQ_apply, principalNilpotentTwo_zero, principalNilpotentTwo_one]
    ring

/-- **Ground Producer 2 (`steinbergRamifiedParameter`)**: ramified rank-$2$ Steinberg Weil–Deligne
parameter $(\rho_{\mathrm{symp}}, N_{\mathrm{St}})$ with $N_{\mathrm{St}} \neq 0$, symplectic
conjugate-self-dual pairing $(B_{\mathrm{symp}}, -1)$, and forced KMSW sign $\varepsilon = -1$. -/
theorem steinbergRamifiedParameter :
    sympWeilRepQ.IsWeilDeligne scaleFourCharQ (principalNilpotentTwo ℚ) ∧
      principalNilpotentTwo ℚ ≠ 0 ∧
      IsCSDWeilDelignePairing (MonoidHom.id (Multiplicative ℤ))
        sympWeilRepQ (principalNilpotentTwo ℚ) stdSymplecticBilinQ (-1) ∧
      Nonempty ((twistedRep (MonoidHom.id (Multiplicative ℤ)) sympWeilRepQ).Equiv
        sympWeilRepQ.dual) ∧
      kmswSign ℚ 2 = -1 := by
  refine ⟨Representation.isWeilDeligne_iff.mpr
      ⟨isNilpotent_principalNilpotentTwo ℚ, isMonodromy_sympWeilRepQ_principal⟩,
    ?_, isCSD_steinberg_symp, ⟨csdPairingWeilDeligneEquiv isCSD_steinberg_symp⟩, kmswSign_two ℚ⟩
  intro h0
  have heval := congrFun (LinearMap.congr_fun h0 ![0, 1]) 0
  norm_num [principalNilpotentTwo] at heval

/-- **Global Producer 1 (`globalRankOneStrongLift`)**: complete rank-$1$ strong cyclic base-change
instance over $\mathbb{Q}$ invoking `weak_to_strong_cyclic_base_change`. -/
theorem globalRankOneStrongLift :
    let α : Unit → ℕ → Fin 1 → ℚˣ := fun _ _ _ ↦ 1
    let β : ℕ → Fin 1 → ℚˣ := fun _ _ ↦ 1
    let θ₀ := (twistedAut (RingEquiv.refl ℚ) (1 : GL (Fin 1) ℚ)).toMonoidHom
    let ρtriv := Representation.trivial ℚ (GL (Fin 1) ℚ) (Fin 1 → ℚ)
    IsWeakCyclicBaseChange (∅ : Finset ℕ) θ₀ 2 (fun _ ↦ 1) (fun v ↦ diagSatakeGL (α () v)) ∧
      (∀ v : ℕ, v ∉ (∅ : Finset ℕ) →
        eigenvalueMultiset (α () v) = eigenvalueMultiset (β v) ∧
          (∏ j : Fin 1, (1 - Polynomial.C (α () v j : ℚ) * Polynomial.X)) =
            (∏ j : Fin 1, (1 - Polynomial.C (β v j : ℚ) * Polynomial.X))) ∧
      (∀ _w : Unit, ∀ g : GL (Fin 1) ℚ,
        LinearMap.trace ℚ (Fin 1 → ℚ) (ρtriv g) = LinearMap.trace ℚ (Fin 1 → ℚ) (ρtriv g) ∧
          LinearMap.trace ℚ (Fin 1 → ℚ) (twistedRep θ₀ ρtriv g) =
            LinearMap.trace ℚ (Fin 1 → ℚ) (ρtriv (θ₀ g))) ∧
      (∀ _u : Unit,
        (∀ _r : Fin 1, (1 : ℕ) = (1 : ℕ)) ∧
          (∀ _r : Fin 1, eigenvalueMultiset (fun _ : Fin 1 ↦ (1 : ℚˣ)) =
            eigenvalueMultiset (fun _ : Fin 1 ↦ (1 : ℚˣ))) ∧
          (1 : ℚ) = kmswSign ℚ 1 ∧
          (-1 : ℚ) ^ 1 * kmswSign ℚ 0 = kmswSign ℚ 1) := by
  intro α β θ₀ ρtriv
  refine weak_to_strong_cyclic_base_change
    (fun _ ↦ rankOneMiddleComplex) () rankOneMiddleCohomological
    (fun i hi ↦ absurd (Subsingleton.elim i ()) hi) (c := fun _ ↦ 1) one_ne_zero
    (∅ : Finset ℕ) θ₀ 2 α β (fun _ ↦ 1)
    (fun _ _ m _ ↦ by simp [β, cyclicNorm_one])
    (fun _ _ m _ ↦ by
      dsimp only [α]
      rw [cyclicNorm_one, trace_pow_diagSatakeGL]
      simp)
    (fun _ ↦ 1) (fun _ ↦ ρtriv) (fun _ ↦ ρtriv)
    (fun _ g₁ g₂ ↦ by
      rw [twistedChar_def, boxTensorRep_apply, saitoShintani_tensorSwap_trace]
      rfl)
    (nr := fun _ _ ↦ 1) (mr := fun _ _ ↦ 1)
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by norm_num [kmswSign])

/-- Quasisplit anti-diagonal pinning matrix $J_{\mathrm{qs}} =
\begin{psmallmatrix} 0 & 1 \\ 1 & 0 \end{psmallmatrix} \in \mathrm{GL}_2(\mathbb{Q})$. -/
def antiDiagPinningQ : GL (Fin 2) ℚ where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := finTwoMatExt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  inv_val := finTwoMatExt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Degree-$2$ dimension map `(0, 2)` for a rank-$2$ regular cohomological constituent. -/
def rankTwoEvenMiddleDim : Fin 2 → ℕ
  | 0 => 0
  | 1 => 2

/-- **Global Producer 2 (`globalRankTwoStrongLift`)**: complete rank-$2$ strong cyclic base-change
instance over $\mathbb{Q}$ with bad set $S = \{0\}$, nontrivial self-contragredient Satake
parameter $(2, 2^{-1})$ arising from anti-diagonal pinning $J_{\mathrm{qs}}$, parabolic summand
cancellation, and elliptic endoscopic $U(1) \times U(1) \to U(2)$ KMSW sign $-1$ at the ramified
place. -/
theorem globalRankTwoStrongLift :
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let A : ℕ → GL (Fin 2) ℚ := fun _ ↦ diagSatakeGL ![u2, 1]
    let α : Bool → ℕ → Fin 2 → ℚˣ := fun b _ ↦ if b then ![u2, u2⁻¹] else ![1, 1]
    let β : ℕ → Fin 2 → ℚˣ := fun _ ↦ ![u2, u2⁻¹]
    let θqs := (twistedAut (RingEquiv.refl ℚ) antiDiagPinningQ).toMonoidHom
    IsWeakCyclicBaseChange ({0} : Finset ℕ) θqs 2 A (fun v ↦ diagSatakeGL (α true v)) ∧
      eigenvalueMultiset (α true 1) = eigenvalueMultiset (β 1) ∧
      (∏ j : Fin 2, (1 - Polynomial.C (α true 1 j : ℚ) * Polynomial.X)) =
        (∏ j : Fin 2, (1 - Polynomial.C (β 1 j : ℚ) * Polynomial.X)) ∧
      (-1 : ℚ) = kmswSign ℚ 2 := by
  intro u2 A α β θqs
  have hnorm_eq : ∀ v : ℕ, cyclicNorm θqs 2 (A v) = diagSatakeGL ![u2, u2⁻¹] := by
    intro v
    apply Units.ext
    rw [cyclicNorm_two, Units.val_mul]
    change (diagSatakeGL ![u2, 1]).val *
        (twistedAut (RingEquiv.refl ℚ) antiDiagPinningQ (diagSatakeGL ![u2, 1])).val =
      (diagSatakeGL ![u2, u2⁻¹]).val
    rw [twistedAut_val, sigmaAdj_refl, diagSatakeGL_inv_val,
      Matrix.diagonal_transpose, diagSatakeGL_val, diagSatakeGL_val]
    exact finTwoMatExt
      (by norm_num [antiDiagPinningQ, u2, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two])
      (by norm_num [antiDiagPinningQ, u2, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two])
      (by norm_num [antiDiagPinningQ, u2, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two])
      (by norm_num [antiDiagPinningQ, u2, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two])
  let Hfam : ∀ b : Bool, ∀ q : Fin 2,
      Representation ℚ (Multiplicative ℤ)
        (Fin (if b then rankTwoEvenMiddleDim q else 1) → ℚ) :=
    fun _ _ ↦ Representation.trivial ℚ (Multiplicative ℤ) _
  have hmid : IsMiddleDegreeCohomological (Hfam true) 1 2 :=
    { pos_rank := by omega
      subsingleton_of_ne := fun q hq ↦ by
        fin_cases q
        · exact inferInstanceAs (Subsingleton (Fin 0 → ℚ))
        · exact absurd rfl hq
      middleEquiv := LinearEquiv.refl ℚ (Fin 2 → ℚ) }
  have hpar : ∀ b : Bool, b ≠ true → Nonempty (HasOddParityShift (Hfam b)) := by
    intro b hb
    cases b with
    | true => exact absurd rfl hb
    | false => exact ⟨degTwoParabolicShift 1⟩
  let ρtriv := Representation.trivial ℚ (GL (Fin 2) ℚ) (Fin 2 → ℚ)
  have hstrong := weak_to_strong_cyclic_base_change
    Hfam true hmid hpar (c := fun _ ↦ 1) one_ne_zero ({0} : Finset ℕ) θqs 2 α β A
    (fun v _ m _ ↦ by rw [hnorm_eq v, trace_pow_diagSatakeGL])
    (fun v _ m _ ↦ by
      have hep0 : eulerPoincareTrace (Hfam false) 1 = 0 :=
        eulerPoincareTrace_eq_zero_of_oddParityShift (H := Hfam false) (by norm_num)
          ⟨degTwoParabolicShift 1⟩ 1
      rw [Fintype.sum_bool, hep0, mul_zero, zero_mul, add_zero, hnorm_eq v]
      rfl)
    (fun _ : Unit ↦ antiDiagPinningQ) (fun _ ↦ ρtriv) (fun _ ↦ ρtriv)
    (fun _ _ _ ↦ by
      rw [twistedChar_def, boxTensorRep_apply, saitoShintani_tensorSwap_trace]
      rfl)
    (nr := fun _ : Unit ↦ fun _ : Fin 2 ↦ 1) (mr := fun _ : Unit ↦ fun _ : Fin 2 ↦ 1)
    (fun _ _ _ ↦ u2) (fun _ _ _ ↦ u2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ -1)
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by norm_num [kmswSign])
  have hv1 : (1 : ℕ) ∉ ({0} : Finset ℕ) := by decide
  exact ⟨hstrong.1, (hstrong.2.1 1 hv1).1, (hstrong.2.1 1 hv1).2, (hstrong.2.2.2 ()).2.2.1⟩

/-- **Sharpness Counterexample 1 (`firstPowerTrace_insufficient_for_rigidity`)**:
$\alpha = (1, 4)$ and $\beta = (2, 3)$ in $(\mathbb{Q}^\times)^2$ match at $p = 1$ ($1 + 4 = 5 =
2 + 3$) yet disagree at $p = 2$ ($17 \neq 13$) and have distinct eigenvalue multisets and Satake
reverse characteristic polynomials, proving necessity of higher powers $p \le 2n$. -/
theorem firstPowerTrace_insufficient_for_rigidity :
    let u4 : ℚˣ := Units.mk0 (4 : ℚ) (by norm_num)
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
    let α : Fin 2 → ℚˣ := ![1, u4]
    let β : Fin 2 → ℚˣ := ![u2, u3]
    (∑ j : Fin 2, (α j : ℚ) ^ 1) = (∑ j : Fin 2, (β j : ℚ) ^ 1) ∧
      (∑ j : Fin 2, (α j : ℚ) ^ 2) ≠ (∑ j : Fin 2, (β j : ℚ) ^ 2) ∧
      eigenvalueMultiset α ≠ eigenvalueMultiset β ∧
      (∏ j : Fin 2, (1 - Polynomial.C (α j : ℚ) * Polynomial.X)) ≠
        (∏ j : Fin 2, (1 - Polynomial.C (β j : ℚ) * Polynomial.X)) := by
  intro u4 u2 u3 α β
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [α, β, u4, u2, u3, Fin.sum_univ_two]
  · norm_num [α, β, u4, u2, u3, Fin.sum_univ_two]
  · intro hms
    have hcnt := congrArg (fun s : Multiset ℚˣ ↦ s.count 1) hms
    rw [count_eigenvalueMultiset, count_eigenvalueMultiset] at hcnt
    have h12 : (1 : ℚˣ) ≠ u2 := fun h ↦ by
      have hv := congrArg Units.val h
      norm_num [u2] at hv
    have h13 : (1 : ℚˣ) ≠ u3 := fun h ↦ by
      have hv := congrArg Units.val h
      norm_num [u3] at hv
    have hβ0 : (Finset.univ.filter fun j : Fin 2 ↦ β j = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ hj
      fin_cases j
      · exact h12 hj.symm
      · exact h13 hj.symm
    have hα_pos : 0 ∈ (Finset.univ.filter fun j : Fin 2 ↦ α j = 1) := by
      simp [α]
    rw [hβ0, Finset.card_empty] at hcnt
    exact (Finset.card_pos.mpr ⟨0, hα_pos⟩).ne' hcnt
  · intro hpoly
    have heval := congrArg (Polynomial.eval (1 : ℚ)) hpoly
    simp only [Fin.prod_univ_two, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X] at heval
    norm_num [α, β, u4, u2, u3] at heval

/-- **Sharpness Counterexample 2 (`not_isCSDWeilDelignePairing_steinberg_pos_one`)**: no
$k$-bilinear form on $\mathbb{Q}^2$ can equip the rank-$2$ Steinberg Weil–Deligne representation
$(\rho_{\mathrm{symp}}, N_{\mathrm{St}})$ with orthogonal KMSW parity sign $\varepsilon = +1$. -/
theorem not_isCSDWeilDelignePairing_steinberg_pos_one
    (B : LinearMap.BilinForm ℚ (Fin 2 → ℚ)) :
    ¬ IsCSDWeilDelignePairing (MonoidHom.id (Multiplicative ℤ))
        sympWeilRepQ (principalNilpotentTwo ℚ) B (1 : ℚ) := by
  intro h
  have hneg := (steinberg_kmsw_sign_eq_neg_one h).1
  norm_num at hneg

/-- **Sharpness Counterexample 3 (`semisimpleTrace_insufficient_for_monodromy`)**: the ramified
Steinberg Weil–Deligne pair $(\rho_{\mathrm{symp}}, N_{\mathrm{St}})$ and its unramified
semisimplification $(\rho_{\mathrm{symp}}, 0)$ have identical Frobenius traces $2^m + 2^{-m}$ for
every $\gamma \in \mathrm{Multiplicative}\,\mathbb{Z}$, yet admit no Weil–Deligne equivalence. -/
theorem semisimpleTrace_insufficient_for_monodromy :
    (∀ γ : Multiplicative ℤ,
      LinearMap.trace ℚ (Fin 2 → ℚ) (sympWeilRepQ γ) =
        (2 : ℚ) ^ γ.toAdd + ((2 : ℚ) ^ γ.toAdd)⁻¹) ∧
      ¬ ∃ e : sympWeilRepQ.Equiv sympWeilRepQ,
          e.toIntertwiningMap.IsWeilDeligneHom (principalNilpotentTwo ℚ) 0 := by
  refine ⟨fun γ ↦ ?_, ?_⟩
  · have htr := Matrix.trace_toLin'_eq (LinearMap.toMatrix' (sympWeilRepQ γ))
    rw [Matrix.toLin'_toMatrix'] at htr
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix'_apply,
      sympWeilRepQ_zero, sympWeilRepQ_one, Pi.single_eq_same, mul_one]
  · rintro ⟨e, he⟩
    have hv := he.apply ![0, 1]
    simp only [LinearMap.zero_apply] at hv
    have hinj : principalNilpotentTwo ℚ ![0, 1] = 0 :=
      e.toLinearEquiv.injective (hv.trans (map_zero e.toLinearEquiv).symm)
    have h0 := congrFun hinj 0
    norm_num [principalNilpotentTwo] at h0

end ProducersAndSharpness

end Automorphic.UnitaryBaseChange
