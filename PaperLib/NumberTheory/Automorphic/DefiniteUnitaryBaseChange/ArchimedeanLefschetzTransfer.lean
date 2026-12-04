/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanBorelWeight
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanPseudocoefficient
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurParameterWeights
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.DiscreteSeriesTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicCharacterLift
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedLocalCharacter
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Archimedean Twisted Lefschetz Transfer, Clozel–Delorme Pseudocoefficients, and Endoscopy

Clozel–Delorme twisted Lefschetz pseudocoefficients, $(\mathfrak{g}, K)$-cohomology Lefschetz
traces, definite unitary stable base-change matching with Kottwitz signs, and elliptic endoscopic
weight-splitting transfer to $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Graded $(\mathfrak{g}, K)$-cohomology Lefschetz traces, exact-sequence additivity,
   Hopf–Lefschetz invariance, Künneth multiplicativity across $v \mid \infty$, and collapse.
2. Clozel–Delorme Lefschetz functions $\phi_\lambda$ selecting $\chi_\lambda$, $\pm 1$
   normalization, spectral uniqueness, and non-tempered / non-cohomological packet annihilation.
3. Definite $\mathrm{U}(n)(\mathbb{R})$ base-change matching with Kottwitz sign $e(\mathrm{U}(n))$,
   Weyl denominator identities, and global CM factorization across $V_\infty(E^+)$.
4. Elliptic endoscopic transfer to $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$ over
   $(n_1, n_2)$-shuffles ($\binom{n}{n_1}$), strict dominance, and signed character identities.
5. Low-rank realizations ($n = 1, 2, 3$), global sign matching, and sharpness counterexamples.

## References
* L. Clozel, Perspect. Math. **10** (1990), 77–159 (`MR1044819`); L. Clozel and P. Delorme,
  Ann. Sci. ÉNS (4) **23** (1990), no. 2, 193–228 (`MR1046496`).
* J.-P. Labesse, Astérisque **257** (1999), Ch. 3–4 (`MR1695940`); J.-P. Labesse, `[L.IV.A]` §3,
  pp. 429–470 (`MR2856380`), and L. Clozel, M. Harris, and J.-P. Labesse, `[CHL.IV.C]` §4,
  pp. 497–527 (`MR2856383`), International Press (2011), ISBN `978-1-57146-227-5`.
-/

public noncomputable section

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate Matrix TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### Private Algebraic & Sign Helpers -/

private lemma units_int_sq_alt (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
private lemma kottwitzRescale_eq_mul_alt {R : Type*} [CommRing R] (e : ℤˣ) (c : R) :
    kottwitzRescale e c = ((e : ℤ) : R) * c := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [kottwitzRescale_one]
  · simp [kottwitzRescale_neg_one]
private lemma compactWeylShift_eq_alt (n : ℕ) (k : Fin n) :
    compactWeylShift n k = (n : ℤ) - 1 - (k.1 : ℤ) := by
  have h := compactWeylShift_rev n (Fin.rev k); rw [Fin.rev_rev, Fin.val_rev] at h; omega
private lemma star_twistedLefschetzPseudocoeff_alt {n : ℕ} (d : TauCeti.DominantWeight n)
    (θ₁ θ₂ : Fin n → ℝ) :
    star (twistedLefschetzPseudocoeff d θ₁ θ₂) = twistedBaseChangeChar d θ₁ θ₂ := by
  rw [twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm,
    compactMatrixPseudocoeff_eq_star_char, star_star, twistedBaseChangeChar_eq_compactWeylCharacter]
  rfl
private lemma kottwitzSignDefinite_mul_ratio_alt (n₁ n₂ : ℕ) :
    endoscopicDefiniteSignRatio n₁ n₂ * (kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂) =
      kottwitzSignDefinite (n₁ + n₂) := by
  rw [endoscopicDefiniteSignRatio_eq_neg_one_pow, kottwitzSignDefinite_eq, kottwitzSignDefinite_eq,
    kottwitzSignDefinite_eq]
  have hq : ∀ m : ℕ, quasiSplitUnitaryHalfDim m = m ^ 2 / 4 := fun m ↦ by
    have h := quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four m 0
    rw [add_zero, unitarySymSpaceHalfDim_zero_right, Nat.sub_zero, Nat.dist_zero_right] at h
    exact h
  have hle := quasiSplitUnitaryHalfDim_add_ge n₁ n₂
  rw [hq n₁, hq n₂, hq (n₁ + n₂)] at hle ⊢; rw [← pow_add, ← pow_add]; congr 1; omega
private lemma trace_restrict_eq_of_eq_alt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S₁ S₂ : Submodule K V} (heq : S₁ = S₂) {f : V →ₗ[K] V}
    (h1 : ∀ x ∈ S₁, f x ∈ S₁) (h2 : ∀ x ∈ S₂, f x ∈ S₂) :
    LinearMap.trace K S₁ (f.restrict h1) = LinearMap.trace K S₂ (f.restrict h2) := by
  subst heq; rfl
private lemma continuous_finset_sum_alt {X A ι : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι) {f : ι → X → A}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma trace_pi_diag_alt {K ι : Type*} [Field K] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module.Finite K (V i)] (f : ∀ i, V i →ₗ[K] V i) :
    LinearMap.trace K (∀ i, V i)
      ({ toFun := fun v i ↦ f i (v i)
         map_add' := fun u v ↦ funext fun i ↦ map_add (f i) (u i) (v i)
         map_smul' := fun c v ↦ funext fun i ↦ map_smul (f i) c (v i) } :
        (∀ i, V i) →ₗ[K] (∀ i, V i)) = ∑ i : ι, LinearMap.trace K (V i) (f i) := by
  classical
  let b := fun i : ι ↦ Module.Free.chooseBasis K (V i)
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_eq_matrix_trace K (b i), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr]
  change ((b i).repr (f i (Pi.single i (b i j) i))) j = _; rw [Pi.single_eq_same]
private lemma alternating_sum_eq_of_telescope_alt {K : Type*} [Field K] (D : ℕ)
    (a c r : ℕ → K) (hrD : r D = 0)
    (hdeg : ∀ q ≤ D, a q = c q + ((match q with | 0 => 0 | k + 1 => r k) + r q)) :
    (∑ q ∈ Finset.range (D + 1), (-1 : K) ^ q * a q) =
      ∑ q ∈ Finset.range (D + 1), (-1 : K) ^ q * c q := by
  let b : ℕ → K := fun q ↦ match q with | 0 => 0 | k + 1 => r k
  have htel : ∀ m, ∑ q ∈ Finset.range (m + 1), (-1 : K) ^ q * (b q + r q) = (-1 : K) ^ m * r m := by
    intro m; induction m with
    | zero => simp [b]
    | succ m ih => rw [Finset.sum_range_succ, ih, show b (m + 1) = r m from rfl, pow_succ]; ring
  rw [show (∑ q ∈ Finset.range (D + 1), (-1 : K) ^ q * a q) =
        (∑ q ∈ Finset.range (D + 1), (-1 : K) ^ q * c q) +
          ∑ q ∈ Finset.range (D + 1), (-1 : K) ^ q * (b q + r q) from by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq ↦ by
        rw [hdeg q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]; ring,
    htel D, hrD, mul_zero, add_zero]
private lemma neg_one_pow_tri_mod_four_alt (n : ℕ) :
    (-1 : ℤˣ) ^ (n * (n - 1) / 2) = (-1 : ℤˣ) ^ ((n % 4) * (n % 4 - 1) / 2) := by
  have h4 : ∀ m, (-1 : ℤˣ) ^ ((m + 4) * (m + 4 - 1) / 2) = (-1 : ℤˣ) ^ (m * (m - 1) / 2) :=
    fun m ↦ by
      have h1 : (m + 4) * (m + 4 - 1) = m * (m - 1) + 2 * (4 * m + 6) := by
        cases m <;> simp; ring
      rw [show (m + 4) * (m + 4 - 1) / 2 = m * (m - 1) / 2 + 2 * (2 * m + 3) by
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]; omega,
        pow_add, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 from Units.ext (by norm_num), one_pow, mul_one]
  conv_lhs => rw [← Nat.div_add_mod n 4]
  induction (n / 4) with
  | zero => simp
  | succ k ih => rw [show 4 * (k + 1) + n % 4 = (4 * k + n % 4) + 4 by ring, h4, ih]
private lemma two_mul_sum_shift_alt (n : ℕ) :
    2 * (∑ k : Fin n, compactWeylShift n k) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add, show compactWeylShift (n + 1) (Fin.last n) = 0 from by
        rw [compactWeylShift_eq_alt]; simp,
      show (∑ k : Fin n, compactWeylShift (n + 1) k.castSucc) =
          (∑ k : Fin n, compactWeylShift n k) + (n : ℤ) from by
        rw [show (∑ k : Fin n, compactWeylShift (n + 1) k.castSucc) =
            ∑ k : Fin n, (compactWeylShift n k + 1) from Finset.sum_congr rfl fun k _ ↦ by
              rw [compactWeylShift_eq_alt, compactWeylShift_eq_alt]; simp; omega,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one], mul_add, ih]; push_cast; ring

/-! ### 1. Twisted $(\mathfrak{g}, K)$-Cohomology & Lefschetz Numbers -/

section TwistedCohomologyLefschetz

/-- **Short Exact Sequence Trace Additivity**: for $0 \to A \xrightarrow{i} B \xrightarrow{p} C
\to 0$ over $K$ and commuting endomorphisms $(f_A, f_B, f_C)$,
$\mathrm{Tr}_K(f_B) = \mathrm{Tr}_K(f_A) + \mathrm{Tr}_K(f_C)$. -/
theorem trace_eq_add_of_shortExact {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [Module.Finite K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [Module.Finite K C]
    {i : A →ₗ[K] B} {p : B →ₗ[K] C} (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.ker p = LinearMap.range i) {fA : A →ₗ[K] A} {fB : B →ₗ[K] B} {fC : C →ₗ[K] C}
    (hcomm₁ : i.comp fA = fB.comp i) (hcomm₂ : p.comp fB = fC.comp p) :
    LinearMap.trace K B fB = LinearMap.trace K A fA + LinearMap.trace K C fC := by
  classical
  let bA := Module.Free.chooseBasis K A; let bC := Module.Free.chooseBasis K C
  choose sec hsec using hp; let s : C →ₗ[K] B := bC.constr K (fun j ↦ sec (bC j))
  have hps : ∀ c, p (s c) = c := LinearMap.congr_fun (show p.comp s = LinearMap.id from bC.ext
    fun j ↦ by simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
               exact hsec _)
  have hpi : ∀ a, p (i a) = 0 := fun a ↦
    LinearMap.mem_ker.mp (hex.symm ▸ LinearMap.mem_range_self i a)
  let Φ : (A × C) ≃ₗ[K] B := LinearEquiv.ofBijective (i.coprod s) ⟨by
    rw [injective_iff_map_eq_zero]; rintro ⟨a, c⟩ h0
    have hc : c = 0 := by simpa [hpi, hps] using congrArg p h0
    subst hc; simp only [LinearMap.coprod_apply, map_zero, add_zero] at h0
    exact Prod.ext (hi (h0.trans (map_zero i).symm)) rfl, fun b ↦ by
    obtain ⟨a, ha⟩ : b - s (p b) ∈ LinearMap.range i := by
      rw [← hex, LinearMap.mem_ker, map_sub, hps, sub_self]
    exact ⟨(a, p b), by simp [ha]⟩⟩
  let g : (A × C) →ₗ[K] (A × C) := Φ.symm.toLinearMap.comp (fB.comp Φ.toLinearMap)
  have hga : ∀ a, g (a, 0) = (fA a, 0) := fun a ↦ Φ.injective <| by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change fB (i a + s 0) = i (fA a) + s 0
    simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hcomm₁ a).symm
  have hgc : ∀ c, (g (0, c)).2 = fC c := fun c ↦ by
    have hp2 := congrArg p (show Φ (g (0, c)) = fB (s c) by
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      change fB (i 0 + s c) = fB (s c); rw [map_zero, zero_add])
    rw [show p (Φ (g (0, c))) = (g (0, c)).2 from by
      change p (i (g (0, c)).1 + s (g (0, c)).2) = _; rw [map_add, hpi, hps, zero_add]] at hp2
    simpa [LinearMap.comp_apply, hps] using hp2.trans (LinearMap.congr_fun hcomm₂ (s c))
  rw [show fB = Φ.conj g from LinearMap.ext fun b ↦ by simp [g, LinearEquiv.conj_apply],
    LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (bA.prod bC),
    LinearMap.trace_eq_matrix_trace K bA, LinearMap.trace_eq_matrix_trace K bC,
    Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun k _ ↦ ?_)
  · simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
      Module.Basis.prod_repr_inl]; change (bA.repr (g (bA j, 0)).1) j = _; rw [hga]
  · simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
      Module.Basis.prod_repr_inr]; change (bC.repr (g (0, bC k)).2) k = _; rw [hgc]
/-- **Kernel–Range Trace Decomposition** for commuting endomorphisms across $d : V \to_K W$. -/
theorem trace_eq_trace_ker_add_trace_range {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup W] [Module K W]
    (d : V →ₗ[K] W) {fV : V →ₗ[K] V} {fW : W →ₗ[K] W} (hcomm : d.comp fV = fW.comp d) :
    let hker : ∀ v ∈ LinearMap.ker d, fV v ∈ LinearMap.ker d := fun v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢
      have hc := LinearMap.congr_fun hcomm v; simp only [LinearMap.comp_apply] at hc
      rw [hc, hv, map_zero]
    let hran : ∀ w ∈ LinearMap.range d, fW w ∈ LinearMap.range d := by
      rintro _ ⟨v, rfl⟩; exact ⟨fV v, LinearMap.congr_fun hcomm v⟩
    LinearMap.trace K V fV = LinearMap.trace K (LinearMap.ker d) (fV.restrict hker) +
      LinearMap.trace K (LinearMap.range d) (fW.restrict hran) := by
  intro hker hran
  exact trace_eq_add_of_shortExact (i := (LinearMap.ker d).subtype) (p := d.rangeRestrict)
    (Submodule.subtype_injective _) d.surjective_rangeRestrict
    (by ext v; simp [LinearMap.mem_ker]) rfl (by ext v; exact LinearMap.congr_fun hcomm v)
/-- **Graded Twisted Lefschetz Number**
$\mathrm{Lef}_\theta(H^\bullet) = \sum_{q = 0}^{D} (-1)^q\,\mathrm{Tr}_K(\theta_q \mid H^q)$. -/
@[expose] def gradedLefschetzNumber {K : Type*} [Field K] (D : ℕ) (H : ℕ → Type*)
    [∀ q, AddCommGroup (H q)] [∀ q, Module K (H q)] (θ : ∀ q : ℕ, H q →ₗ[K] H q) : K :=
  ∑ q ∈ Finset.range (D + 1), (-1 : K) ^ q * LinearMap.trace K (H q) (θ q)
/-- **Linearity, Graded-Equivalence Invariance, Concentration & Degree-Shift Sign Laws** for
`gradedLefschetzNumber`. -/
theorem gradedLefschetzNumber_linear_equiv_and_shift {K : Type*} [Field K] (D : ℕ)
    (H H' : ℕ → Type*) [∀ q, AddCommGroup (H q)] [∀ q, Module K (H q)]
    [∀ q, AddCommGroup (H' q)] [∀ q, Module K (H' q)]
    (c : K) (e : ∀ q, H q ≃ₗ[K] H' q) (θ₁ θ₂ : ∀ q, H q →ₗ[K] H q) :
    gradedLefschetzNumber D H (fun q ↦ θ₁ q + θ₂ q) =
        gradedLefschetzNumber D H θ₁ + gradedLefschetzNumber D H θ₂ ∧
      gradedLefschetzNumber D H (fun q ↦ c • θ₁ q) = c * gradedLefschetzNumber D H θ₁ ∧
      gradedLefschetzNumber D H (fun q ↦ -θ₁ q) = -gradedLefschetzNumber D H θ₁ ∧
      gradedLefschetzNumber D H' (fun q ↦ (e q).conj (θ₁ q)) = gradedLefschetzNumber D H θ₁ ∧
      (∀ {q₀ : ℕ}, q₀ ≤ D → (∀ q ≤ D, q ≠ q₀ → Subsingleton (H q)) →
        gradedLefschetzNumber D H θ₁ = (-1 : K) ^ q₀ * LinearMap.trace K (H q₀) (θ₁ q₀)) ∧
      (∀ (s : ℕ) (θ' : ∀ q, H' q →ₗ[K] H' q), (∀ q < s, Subsingleton (H' q)) →
        (∀ q ≤ D, ∃ f : H q ≃ₗ[K] H' (q + s), θ' (q + s) = f.conj (θ₁ q)) →
        gradedLefschetzNumber (D + s) H' θ' = (-1 : K) ^ s * gradedLefschetzNumber D H θ₁) := by
  unfold gradedLefschetzNumber
  refine ⟨by rw [← Finset.sum_add_distrib]
             exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, mul_add],
    by rw [Finset.mul_sum]
       exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]; ring,
    by rw [← Finset.sum_neg_distrib]
       exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_neg, mul_neg],
    Finset.sum_congr rfl fun _ _ ↦ by rw [LinearMap.trace_conj'], fun {q₀} hq₀ hvan ↦ ?_,
    fun s θ' hlow hhi ↦ ?_⟩
  · refine Finset.sum_eq_single q₀ (fun q hq hne ↦ ?_)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hq₀))))
    have _ : Subsingleton (H q) := hvan q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) hne
    rw [show θ₁ q = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero, mul_zero]
  · rw [Finset.mul_sum, show D + s + 1 = s + (D + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun q hq ↦ by
        have _ : Subsingleton (H' q) := hlow q (Finset.mem_range.mp hq)
        rw [show θ' q = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero, mul_zero],
      zero_add]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨f, hf⟩ := hhi q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))
    rw [add_comm s q, hf, LinearMap.trace_conj', pow_add]; ring
/-- $q$-th cocycle submodule $Z^q(C^\bullet) = \ker(d^q) \le C^q$. -/
@[expose] def cochainCocycles {K : Type*} [Field K] (C : ℕ → Type*)
    [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)] (d : ∀ q, C q →ₗ[K] C (q + 1)) (q : ℕ) :
    Submodule K (C q) := LinearMap.ker (d q)
/-- $q$-th coboundary submodule $B^q(C^\bullet) \le Z^q(C^\bullet)$. -/
@[expose] def cochainCoboundaries {K : Type*} [Field K] (C : ℕ → Type*)
    [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)] (d : ∀ q, C q →ₗ[K] C (q + 1)) :
    ∀ q : ℕ, Submodule K (cochainCocycles C d q)
  | 0 => ⊥
  | q + 1 => (LinearMap.range (d q)).comap (cochainCocycles C d (q + 1)).subtype
/-- $q$-th cohomology vector space $H^q(C^\bullet) = Z^q(C^\bullet) / B^q(C^\bullet)$. -/
abbrev cochainCohomology {K : Type*} [Field K] (C : ℕ → Type*)
    [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)] (d : ∀ q, C q →ₗ[K] C (q + 1)) (q : ℕ) :
    Type _ := cochainCocycles C d q ⧸ cochainCoboundaries C d q
private lemma cochain_map_cocycles_alt {K : Type*} [Field K] {C : ℕ → Type*}
    [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)] {d : ∀ q, C q →ₗ[K] C (q + 1)}
    {θ : ∀ q, C q →ₗ[K] C q} (hcomm : ∀ q, (d q).comp (θ q) = (θ (q + 1)).comp (d q)) (q : ℕ)
    {x : C q} (hx : x ∈ cochainCocycles C d q) : θ q x ∈ cochainCocycles C d q := by
  rw [cochainCocycles, LinearMap.mem_ker] at hx ⊢
  have hc := LinearMap.congr_fun (hcomm q) x; simp only [LinearMap.comp_apply] at hc
  rw [hc, hx, map_zero]
private lemma cochain_map_coboundaries_alt {K : Type*} [Field K] {C : ℕ → Type*}
    [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)] {d : ∀ q, C q →ₗ[K] C (q + 1)}
    {θ : ∀ q, C q →ₗ[K] C q} (hcomm : ∀ q, (d q).comp (θ q) = (θ (q + 1)).comp (d q)) (q : ℕ) :
    ∀ x ∈ cochainCoboundaries C d q,
      (θ q).restrict (fun _ hx ↦ cochain_map_cocycles_alt hcomm q hx) x ∈
        cochainCoboundaries C d q := by
  cases q with
  | zero =>
    intro x hx; rw [cochainCoboundaries, Submodule.mem_bot] at hx
    subst hx; rw [map_zero]; exact Submodule.zero_mem _
  | succ r =>
    rintro ⟨x, _⟩ hxB
    simp only [cochainCoboundaries, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range] at hxB ⊢
    obtain ⟨y, hy⟩ := hxB; refine ⟨θ r y, ?_⟩
    change d r (θ r y) = θ (r + 1) x; rw [← hy]; exact LinearMap.congr_fun (hcomm r) y
/-- Induced cohomology endomorphism $H^q(\theta)$ of a cochain map $\theta$. -/
def cochainCohomologyEndo {K : Type*} [Field K] {C : ℕ → Type*}
    [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)] {d : ∀ q, C q →ₗ[K] C (q + 1)}
    {θ : ∀ q, C q →ₗ[K] C q} (hcomm : ∀ q, (d q).comp (θ q) = (θ (q + 1)).comp (d q)) (q : ℕ) :
    cochainCohomology C d q →ₗ[K] cochainCohomology C d q :=
  Submodule.mapQ (cochainCoboundaries C d q) (cochainCoboundaries C d q)
    ((θ q).restrict (fun _ hx ↦ cochain_map_cocycles_alt hcomm q hx))
    (fun _ hx ↦ cochain_map_coboundaries_alt hcomm q _ hx)
/-- **Hopf–Lefschetz Trace Formula**: $\mathrm{Lef}_\theta(C^\bullet) =
\mathrm{Lef}_{H^\bullet(\theta)}(H^\bullet(C^\bullet))$ for any bounded cochain complex. -/
theorem hopfLefschetz_cochain_eq_cohomology {K : Type*} [Field K] (D : ℕ) (C : ℕ → Type*)
    [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)] [∀ q, Module.Finite K (C q)]
    (d : ∀ q, C q →ₗ[K] C (q + 1)) (hd : ∀ q < D, (d (q + 1)).comp (d q) = 0) (hd_top : d D = 0)
    (θ : ∀ q, C q →ₗ[K] C q) (hcomm : ∀ q, (d q).comp (θ q) = (θ (q + 1)).comp (d q)) :
    gradedLefschetzNumber D C θ =
      gradedLefschetzNumber D (cochainCohomology C d) (cochainCohomologyEndo hcomm) := by
  have hran : ∀ q, ∀ w ∈ LinearMap.range (d q), θ (q + 1) w ∈ LinearMap.range (d q) := by
    rintro q _ ⟨v, rfl⟩; exact ⟨θ q v, LinearMap.congr_fun (hcomm q) v⟩
  let rTr : ℕ → K := fun q ↦
    LinearMap.trace K (LinearMap.range (d q)) ((θ (q + 1)).restrict (hran q))
  refine alternating_sum_eq_of_telescope_alt D _ _ rTr ?_ fun q hq ↦ ?_
  · have _ : Subsingleton (LinearMap.range (d D)) := by
      rw [hd_top, LinearMap.range_zero]; infer_instance
    dsimp only [rTr]; rw [show (θ (D + 1)).restrict (hran D) = 0 from
      LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]
  · let θZ := (θ q).restrict (fun _ hx ↦ cochain_map_cocycles_alt hcomm q hx)
    have h1 := trace_eq_trace_ker_add_trace_range (d q) (hcomm q); dsimp only at h1
    have h2 := trace_eq_add_of_shortExact (i := (cochainCoboundaries C d q).subtype)
      (p := (cochainCoboundaries C d q).mkQ) (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _) (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
      (fA := θZ.restrict (cochain_map_coboundaries_alt hcomm q)) (fB := θZ)
      (fC := cochainCohomologyEndo hcomm q) rfl rfl
    have h3 : LinearMap.trace K (cochainCoboundaries C d q)
        (θZ.restrict (cochain_map_coboundaries_alt hcomm q)) =
        match q with | 0 => 0 | r + 1 => rTr r := by
      cases q with
      | zero =>
        have _ : Subsingleton (cochainCoboundaries C d 0) := by
          change Subsingleton (⊥ : Submodule K (cochainCocycles C d 0)); infer_instance
        rw [show θZ.restrict _ = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]
      | succ r =>
        let e : cochainCoboundaries C d (r + 1) ≃ₗ[K] LinearMap.range (d r) :=
          { toFun := fun x ↦ ⟨x.1.1, by simpa [cochainCoboundaries] using x.2⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
            invFun := fun y ↦ ⟨⟨y.1, by obtain ⟨v, hv⟩ := y.2; rw [cochainCocycles,
              LinearMap.mem_ker, ← hv]; exact LinearMap.congr_fun (hd r (by omega)) v⟩,
              by simp [cochainCoboundaries]⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        change _ = LinearMap.trace K (LinearMap.range (d r)) ((θ (r + 1)).restrict (hran r))
        rw [show (θ (r + 1)).restrict (hran r) = e.conj (θZ.restrict _) from
            LinearMap.ext fun _ ↦ rfl, LinearMap.trace_conj']
    rw [h1]; change LinearMap.trace K (cochainCocycles C d q) θZ + rTr q = _; rw [h2, h3]; ring
/-- **Long Exact Cohomology Sequence Additivity** (Clozel 1990; Labesse 1999, Ch. 3):
$\mathrm{Lef}_\theta(B^\bullet) = \mathrm{Lef}_\theta(A^\bullet) + \mathrm{Lef}_\theta(C^\bullet)$.
-/
theorem gradedLefschetzNumber_longExact_add {K : Type*} [Field K] (D : ℕ) (A B C : ℕ → Type*)
    [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)] [∀ q, Module.Finite K (A q)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module K (B q)] [∀ q, Module.Finite K (B q)]
    [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)] [∀ q, Module.Finite K (C q)]
    (i : ∀ q, A q →ₗ[K] B q) (p : ∀ q, B q →ₗ[K] C q) (δ : ∀ q, C q →ₗ[K] A (q + 1))
    (hi0 : LinearMap.ker (i 0) = ⊥)
    (hexA : ∀ q < D, LinearMap.ker (i (q + 1)) = LinearMap.range (δ q))
    (hexB : ∀ q ≤ D, LinearMap.ker (p q) = LinearMap.range (i q))
    (hexC : ∀ q ≤ D, LinearMap.ker (δ q) = LinearMap.range (p q)) (hδD : δ D = 0)
    (θA : ∀ q, A q →ₗ[K] A q) (θB : ∀ q, B q →ₗ[K] B q) (θC : ∀ q, C q →ₗ[K] C q)
    (hcommI : ∀ q ≤ D, (i q).comp (θA q) = (θB q).comp (i q))
    (hcommP : ∀ q ≤ D, (p q).comp (θB q) = (θC q).comp (p q))
    (hcommδ : ∀ q ≤ D, (δ q).comp (θC q) = (θA (q + 1)).comp (δ q)) :
    gradedLefschetzNumber D B θB =
      gradedLefschetzNumber D A θA + gradedLefschetzNumber D C θC := by
  have hranδ : ∀ q ≤ D, ∀ x ∈ LinearMap.range (δ q), θA (q + 1) x ∈ LinearMap.range (δ q) := by
    rintro q hq _ ⟨c, rfl⟩; exact ⟨θC q c, LinearMap.congr_fun (hcommδ q hq) c⟩
  let rTr : ℕ → K := fun q ↦ if hq : q ≤ D then
    LinearMap.trace K (LinearMap.range (δ q)) ((θA (q + 1)).restrict (hranδ q hq)) else 0
  have htel := alternating_sum_eq_of_telescope_alt D
    (fun q ↦ LinearMap.trace K (A q) (θA q) + LinearMap.trace K (C q) (θC q))
    (fun q ↦ LinearMap.trace K (B q) (θB q)) rTr (by
      simp only [rTr, dite_eq_left le_rfl]
      have _ : Subsingleton (LinearMap.range (δ D)) := by
        rw [hδD, LinearMap.range_zero]; infer_instance
      rw [show (θA (D + 1)).restrict (hranδ D le_rfl) = 0 from
        LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]) fun q hq ↦ by
    have hA := trace_eq_trace_ker_add_trace_range (i q) (hcommI q hq)
    have hB := trace_eq_trace_ker_add_trace_range (p q) (hcommP q hq)
    have hC := trace_eq_trace_ker_add_trace_range (δ q) (hcommδ q hq); dsimp only at hA hB hC
    let bTr : ℕ → K := fun k ↦ match k with | 0 => 0 | j + 1 => rTr j
    have hkerI : ∀ h : ∀ v ∈ LinearMap.ker (i q), θA q v ∈ LinearMap.ker (i q),
        LinearMap.trace K (LinearMap.ker (i q)) ((θA q).restrict h) = bTr q := fun h ↦ by
      cases q with
      | zero =>
        have _ : Subsingleton (LinearMap.ker (i 0)) := by rw [hi0]; infer_instance
        rw [show (θA 0).restrict h = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]
      | succ k =>
        simp only [bTr, rTr, dite_eq_left (show k ≤ D by omega)]
        exact trace_restrict_eq_of_eq_alt (hexA k (by omega)) h (hranδ k (by omega))
    rw [hkerI _] at hA
    rw [trace_restrict_eq_of_eq_alt (hexB q hq) _
      (by rintro _ ⟨a, rfl⟩; exact ⟨θA q a, LinearMap.congr_fun (hcommI q hq) a⟩)] at hB
    rw [trace_restrict_eq_of_eq_alt (hexC q hq) _
        (by rintro _ ⟨b, rfl⟩; exact ⟨θB q b, LinearMap.congr_fun (hcommP q hq) b⟩),
      show LinearMap.trace K (LinearMap.range (δ q)) ((θA (q + 1)).restrict _) = rTr q from by
        simp only [rTr, dite_eq_left hq]] at hC
    change _ = _ + (bTr q + rTr q); linear_combination hA + hC - hB
  symm; unfold gradedLefschetzNumber
  rwa [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _]
/-- Total degree-$r$ Künneth tensor-product graded space $\bigoplus_{p + q = r} H_1^p \otimes
H_2^q$. -/
abbrev gradedTensorSpace (K : Type*) [Field K] (H₁ H₂ : ℕ → Type*)
    [∀ p, AddCommGroup (H₁ p)] [∀ p, Module K (H₁ p)]
    [∀ q, AddCommGroup (H₂ q)] [∀ q, Module K (H₂ q)] (D₁ D₂ r : ℕ) : Type _ :=
  ∀ pq : {pq : Fin (D₁ + 1) × Fin (D₂ + 1) // pq.1.1 + pq.2.1 = r}, H₁ pq.1.1.1 ⊗[K] H₂ pq.1.2.1
/-- Total degree-$r$ Künneth tensor-product endomorphism $\theta_1 \otimes \theta_2$. -/
def gradedTensorEndo {K : Type*} [Field K] {H₁ H₂ : ℕ → Type*}
    [∀ p, AddCommGroup (H₁ p)] [∀ p, Module K (H₁ p)]
    [∀ q, AddCommGroup (H₂ q)] [∀ q, Module K (H₂ q)] (D₁ D₂ : ℕ)
    (θ₁ : ∀ p, H₁ p →ₗ[K] H₁ p) (θ₂ : ∀ q, H₂ q →ₗ[K] H₂ q) (r : ℕ) :
    gradedTensorSpace K H₁ H₂ D₁ D₂ r →ₗ[K] gradedTensorSpace K H₁ H₂ D₁ D₂ r where
  toFun v pq := TensorProduct.map (θ₁ pq.1.1.1) (θ₂ pq.1.2.1) (v pq)
  map_add' u v := funext fun pq ↦ map_add _ (u pq) (v pq)
  map_smul' c v := funext fun pq ↦ map_smul _ c (v pq)
/-- **Künneth Tensor-Product Multiplicativity** of twisted Lefschetz numbers. -/
theorem gradedLefschetzNumber_tensorProd {K : Type*} [Field K] (D₁ D₂ : ℕ) (H₁ H₂ : ℕ → Type*)
    [∀ p, AddCommGroup (H₁ p)] [∀ p, Module K (H₁ p)] [∀ p, Module.Finite K (H₁ p)]
    [∀ q, AddCommGroup (H₂ q)] [∀ q, Module K (H₂ q)] [∀ q, Module.Finite K (H₂ q)]
    (θ₁ : ∀ p, H₁ p →ₗ[K] H₁ p) (θ₂ : ∀ q, H₂ q →ₗ[K] H₂ q) :
    gradedLefschetzNumber (D₁ + D₂) (gradedTensorSpace K H₁ H₂ D₁ D₂)
        (gradedTensorEndo D₁ D₂ θ₁ θ₂) =
      gradedLefschetzNumber D₁ H₁ θ₁ * gradedLefschetzNumber D₂ H₂ θ₂ := by
  classical
  unfold gradedLefschetzNumber
  have htr : ∀ r : ℕ, LinearMap.trace K (gradedTensorSpace K H₁ H₂ D₁ D₂ r)
      (gradedTensorEndo D₁ D₂ θ₁ θ₂ r) =
      ∑ pq : {pq : Fin (D₁ + 1) × Fin (D₂ + 1) // pq.1.1 + pq.2.1 = r},
        LinearMap.trace K (H₁ pq.1.1.1) (θ₁ pq.1.1.1) *
          LinearMap.trace K (H₂ pq.1.2.1) (θ₂ pq.1.2.1) := fun r ↦
    (trace_pi_diag_alt (fun pq : {pq : Fin (D₁ + 1) × Fin (D₂ + 1) // pq.1.1 + pq.2.1 = r} ↦
      TensorProduct.map (θ₁ pq.1.1.1) (θ₂ pq.1.2.1))).trans
      (Finset.sum_congr rfl fun _ _ ↦ LinearMap.trace_tensorProduct' _ _)
  have hstep : ∀ r ∈ Finset.range (D₁ + D₂ + 1),
      (-1 : K) ^ r * LinearMap.trace K (gradedTensorSpace K H₁ H₂ D₁ D₂ r)
          (gradedTensorEndo D₁ D₂ θ₁ θ₂ r) =
      ∑ pq ∈ Finset.univ.filter (fun pq : Fin (D₁ + 1) × Fin (D₂ + 1) ↦ pq.1.1 + pq.2.1 = r),
        (-1 : K) ^ (pq.1.1 + pq.2.1) * (LinearMap.trace K (H₁ pq.1.1) (θ₁ pq.1.1) *
          LinearMap.trace K (H₂ pq.2.1) (θ₂ pq.2.1)) := fun r _ ↦ by
    rw [htr r, Finset.mul_sum]
    exact Finset.sum_bij (fun pq _ ↦ pq.1) (fun pq _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      pq.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun pq hpq ↦ ⟨⟨pq, (Finset.mem_filter.mp hpq).2⟩,
      Finset.mem_univ _, rfl⟩) (fun pq _ ↦ by rw [pq.2])
  rw [Finset.sum_congr rfl hstep, Finset.sum_fiberwise_of_maps_to (fun pq _ ↦
      Finset.mem_range.mpr (by have := pq.1.2; have := pq.2.2; omega)), Fintype.sum_prod_type]
  symm; rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_add]; ring
/-- **Multi-Place Archimedean Künneth Product Formula** across a finite set of places $V$. -/
theorem gradedLefschetzNumber_archimedean_prod {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    (D : V → ℕ) (H : V → ℕ → Type*) [∀ v q, AddCommGroup (H v q)] [∀ v q, Module K (H v q)]
    (θ : ∀ v q, H v q →ₗ[K] H v q) :
    (∑ q : ∀ v : V, Fin (D v + 1),
        (-1 : K) ^ (∑ v : V, (q v).1) * ∏ v : V, LinearMap.trace K (H v (q v).1) (θ v (q v).1)) =
      ∏ v : V, gradedLefschetzNumber (D v) (H v) (θ v) := by
  simp_rw [show ∀ q : ∀ v : V, Fin (D v + 1),
      (-1 : K) ^ (∑ v : V, (q v).1) * ∏ v : V, LinearMap.trace K (H v (q v).1) (θ v (q v).1) =
        ∏ v : V, ((-1 : K) ^ (q v).1 * LinearMap.trace K (H v (q v).1) (θ v (q v).1)) from
      fun _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]]
  have hpi := (Finset.prod_univ_sum (t := fun v : V ↦ (Finset.univ : Finset (Fin (D v + 1))))
    (f := fun v j ↦ (-1 : K) ^ j.1 * LinearMap.trace K (H v j.1) (θ v j.1))).symm
  rw [Fintype.piFinset_univ] at hpi; rw [hpi]
  exact Finset.prod_congr rfl fun v _ ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : K) ^ j * LinearMap.trace K (H v j) (θ v j)) _
/-- $j$-th exterior-power coordinate space $\Lambda^j(K^m)$ indexed by $j$-element subsets. -/
abbrev extPowerSpace (K : Type*) (m j : ℕ) : Type _ := {S : Finset (Fin m) // S.card = j} → K
/-- Diagonal exterior-power endomorphism $\Lambda^j(\mathrm{diag}(\sigma))$ on $\Lambda^j(K^m)$. -/
def extPowerDiagEndo {K : Type*} [Field K] {m : ℕ} (σ : Fin m → K) (j : ℕ) :
    extPowerSpace K m j →ₗ[K] extPowerSpace K m j where
  toFun v S := (∏ i ∈ S.1, σ i) * v S
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]
/-- **Exterior-Algebra Trace & Twisted Lefschetz Determinant Identity**:
$\mathrm{Tr}(\Lambda^j(\mathrm{diag}(\sigma))) = e_j(\sigma)$ and
$\mathrm{Lef}_{\Lambda^\bullet(\mathrm{diag}(\sigma))}(\Lambda^\bullet(K^m)) =
\prod_{i = 0}^{m - 1} (1 - \sigma_i)$. -/
theorem gradedLefschetzNumber_extPowerDiagEndo {K : Type*} [Field K] {m : ℕ} (σ : Fin m → K) :
    (∀ j : ℕ, LinearMap.trace K (extPowerSpace K m j) (extPowerDiagEndo σ j) =
        ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ∏ i ∈ S, σ i) ∧
      gradedLefschetzNumber m (extPowerSpace K m) (extPowerDiagEndo σ) =
        ∏ i : Fin m, (1 - σ i) := by
  classical
  have htr : ∀ j : ℕ, LinearMap.trace K (extPowerSpace K m j) (extPowerDiagEndo σ j) =
      ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ∏ i ∈ S, σ i := fun j ↦ by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K {S : Finset (Fin m) // S.card = j}),
      Matrix.trace]
    exact Finset.sum_bij (fun S _ ↦ S.1) (fun S _ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, S.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ by simp [Matrix.diag_apply, extPowerDiagEndo])
  refine ⟨htr, ?_⟩
  unfold gradedLefschetzNumber; simp_rw [htr, Finset.mul_sum]
  have hcongr : ∀ j ∈ Finset.range (m + 1),
      (∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), (-1 : K) ^ j * ∏ i ∈ S, σ i) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ S.card = j),
        ∏ i ∈ S, (-σ i) := fun j _ ↦ by
    rw [← Finset.powersetCard_eq_filter]
    exact Finset.sum_congr rfl fun S hS ↦ by
      rw [← (Finset.mem_powersetCard.mp hS).2, Finset.prod_neg]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_fiberwise_of_maps_to (fun S _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  have hprod := Finset.prod_add (fun i : Fin m ↦ -σ i) (fun _ : Fin m ↦ (1 : K)) Finset.univ
  simp only [Finset.prod_const_one, mul_one] at hprod
  rw [← hprod]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
/-- **Cohomological Collapse on Conjugate-Self-Dual Regular $C$-Algebraic Weights** (Clozel 1990,
§3.5; Labesse 1999, Prop. 3.3.3; Labesse 2011, Ch. `[L.IV.A]` §3.3). -/
theorem glArchCohomologyLefschetz_collapse (n q₀ : ℕ) (ε : ℤˣ) :
    gradedLefschetzNumber (n - 1) (extPowerSpace ℂ (n - 1))
        (extPowerDiagEndo (fun _ : Fin (n - 1) ↦ (1 : ℂ))) = (if n ≤ 1 then 1 else 0) ∧
      (∀ (σ : Fin (n - 1) → ℂ), (∃ i : Fin (n - 1), σ i = 1) →
        gradedLefschetzNumber (n - 1) (extPowerSpace ℂ (n - 1)) (extPowerDiagEndo σ) = 0) ∧
      ((-1 : ℂ) ^ q₀ * ((ε : ℤ) : ℂ) * gradedLefschetzNumber (n - 1) (extPowerSpace ℂ (n - 1))
          (extPowerDiagEndo (fun _ : Fin (n - 1) ↦ (-1 : ℂ))) =
        (-1 : ℂ) ^ q₀ * ((ε : ℤ) : ℂ) * (2 : ℂ) ^ (n - 1)) ∧
      ((2 : ℂ) ^ (n - 1))⁻¹ * ((-1 : ℂ) ^ q₀ * ((ε : ℤ) : ℂ) *
        gradedLefschetzNumber (n - 1) (extPowerSpace ℂ (n - 1))
          (extPowerDiagEndo (fun _ : Fin (n - 1) ↦ (-1 : ℂ)))) = (-1 : ℂ) ^ q₀ * ((ε : ℤ) : ℂ) := by
  have h3 : gradedLefschetzNumber (n - 1) (extPowerSpace ℂ (n - 1))
      (extPowerDiagEndo (fun _ : Fin (n - 1) ↦ (-1 : ℂ))) = (2 : ℂ) ^ (n - 1) := by
    rw [(gradedLefschetzNumber_extPowerDiagEndo _).2]
    simp only [sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨by rw [(gradedLefschetzNumber_extPowerDiagEndo _).2]
             simp only [sub_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
             by_cases hn : n ≤ 1
             · rw [ite_eq_left hn, show n - 1 = 0 by omega, pow_zero]
             · rw [ite_eq_right hn, zero_pow (by omega)],
    fun σ ⟨i, hi⟩ ↦ by
      rw [(gradedLefschetzNumber_extPowerDiagEndo _).2]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self]),
    by rw [h3], by
      rw [h3, mul_comm ((-1 : ℂ) ^ q₀ * ((ε : ℤ) : ℂ)), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero (n - 1) (by norm_num)), one_mul]⟩

end TwistedCohomologyLefschetz

/-! ### 2. Clozel–Delorme Lefschetz Pseudocoefficients & Infinitesimal-Character Selection -/

section ClozelDelormeSelection

/-- Finite-support archimedean twisted spectral character
$\Theta_{S, m}(\theta_1, \theta_2) = \sum_{d \in S} m(d)\,\Theta_d^{\mathrm{BC}}(\theta_1,
\theta_2)$. -/
@[expose] def twistedSpectralChar {n : ℕ} (S : Finset (TauCeti.DominantWeight n))
    (m : TauCeti.DominantWeight n → ℂ) (θ₁ θ₂ : Fin n → ℝ) : ℂ :=
  ∑ d ∈ S, m d * twistedBaseChangeChar d θ₁ θ₂
/-- **Clozel–Delorme Twisted Lefschetz Function** $\phi_{d, \varepsilon} = \varepsilon \cdot
f_d^{\mathrm{GL}}$ normalized by $\varepsilon \in \mathbb{Z}^\times = \{\pm 1\}$. -/
@[expose] def clozelDelormeLefschetzFunc (n : ℕ) (d : TauCeti.DominantWeight n) (ε : ℤˣ)
    (θ₁ θ₂ : Fin n → ℝ) : ℂ :=
  kottwitzRescale ε (twistedLefschetzPseudocoeff d θ₁ θ₂)
/-- Regular $C$-algebraic Clozel–Delorme Lefschetz function attached to $(a, \tau, \varepsilon)$. -/
@[expose] def cAlgebraicLefschetzFunc {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (ε : ℤˣ) (θ₁ θ₂ : Fin n → ℝ) : ℂ :=
  clozelDelormeLefschetzFunc n (dominantWeightOfCAlgebraic a ha τ) ε θ₁ θ₂
/-- Finite-support span of Clozel–Delorme Lefschetz functions
$\sum_{d \in S} c(d)\,f_d^{\mathrm{GL}}(\theta_1, \theta_2)$. -/
@[expose] def clozelDelormeLefschetzSpan {n : ℕ} (S : Finset (TauCeti.DominantWeight n))
    (c : TauCeti.DominantWeight n → ℂ) (θ₁ θ₂ : Fin n → ℝ) : ℂ :=
  ∑ d ∈ S, c d * twistedLefschetzPseudocoeff d θ₁ θ₂
/-- Continuity of finite-support archimedean twisted spectral characters. -/
@[fun_prop] theorem continuous_twistedSpectralChar {n : ℕ} (S : Finset (TauCeti.DominantWeight n))
    (m : TauCeti.DominantWeight n → ℂ) : Continuous (Function.uncurry (twistedSpectralChar S m)) :=
  continuous_finset_sum_alt S fun d _ ↦ continuous_const.mul (continuous_twistedBaseChangeChar d)
/-- Continuity of Clozel–Delorme twisted Lefschetz functions and finite-support spans. -/
theorem continuous_clozelDelormeLefschetzFunc_and_span (n : ℕ) (d : TauCeti.DominantWeight n)
    (ε : ℤˣ) (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ) :
    Continuous (Function.uncurry (clozelDelormeLefschetzFunc n d ε)) ∧
      Continuous (Function.uncurry (clozelDelormeLefschetzSpan S c)) :=
  ⟨by rw [show Function.uncurry (clozelDelormeLefschetzFunc n d ε) =
          fun p ↦ ((ε : ℤ) : ℂ) * Function.uncurry (twistedLefschetzPseudocoeff d) p from
        funext fun ⟨_, _⟩ ↦ kottwitzRescale_eq_mul_alt ε _]
      exact continuous_const.mul (continuous_twistedLefschetzPseudocoeff d),
    continuous_finset_sum_alt S fun x _ ↦
      continuous_const.mul (continuous_twistedLefschetzPseudocoeff x)⟩
/-- Contragredient and complex-conjugate embedding duality for Clozel–Delorme Lefschetz functions.
-/
theorem clozelDelormeLefschetzFunc_dual_and_conj {E : Type*} [Field E] {n : ℕ}
    (d : TauCeti.DominantWeight n) (a : (E →+* ℂ) → Fin n → ℤ)
    (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) (ε : ℤˣ)
    (θ₁ θ₂ : Fin n → ℝ) :
    clozelDelormeLefschetzFunc n d.dual ε θ₁ θ₂ = star (clozelDelormeLefschetzFunc n d ε θ₁ θ₂) ∧
      cAlgebraicLefschetzFunc a ha ((starRingEnd ℂ).comp τ) ε θ₁ θ₂ =
        star (cAlgebraicLefschetzFunc a ha τ ε θ₁ θ₂) := by
  have hdual : ∀ u : TauCeti.DominantWeight n, clozelDelormeLefschetzFunc n u.dual ε θ₁ θ₂ =
      star (clozelDelormeLefschetzFunc n u ε θ₁ θ₂) := fun u ↦ by
    unfold clozelDelormeLefschetzFunc
    rw [kottwitzRescale_eq_mul_alt, kottwitzRescale_eq_mul_alt,
      twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm,
      twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm,
      compactMatrixPseudocoeff_eq_char_dual, TauCeti.DominantWeight.dual_dual,
      compactMatrixPseudocoeff_eq_star_char, star_mul', star_intCast, star_star, mul_comm]
  exact ⟨hdual d, by unfold cAlgebraicLefschetzFunc; rw [dominantWeightOfCAlgebraic_conj, hdual]⟩
/-- **Clozel–Delorme Infinitesimal-Character Selection & $\pm 1$ Normalization** (Clozel–Delorme
1990; Labesse 1999, Ch. 3; Labesse 2011, Ch. `[L.IV.A]` §3). -/
theorem twistedArchTrace_clozelDelormeLefschetz_infChar_orthog {n : ℕ}
    (d₀ d : TauCeti.DominantWeight n) (ε : ℤˣ) :
    twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (twistedBaseChangeChar d) =
        (if hcInfChar d = hcInfChar d₀ then ((ε : ℤ) : ℂ) else 0) ∧
      (hcInfChar d ≠ hcInfChar d₀ →
        twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (twistedBaseChangeChar d) = 0) ∧
      (hcInfChar d = hcInfChar d₀ →
        twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (twistedBaseChangeChar d) = 1 ∨
          twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (twistedBaseChangeChar d) = -1) := by
  have heval : twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (twistedBaseChangeChar d) =
      if hcInfChar d = hcInfChar d₀ then ((ε : ℤ) : ℂ) else 0 := by
    rw [show clozelDelormeLefschetzFunc n d₀ ε =
        fun θ₁ θ₂ ↦ ((ε : ℤ) : ℂ) * twistedLefschetzPseudocoeff d₀ θ₁ θ₂ from
        funext fun _ ↦ funext fun _ ↦ kottwitzRescale_eq_mul_alt ε _,
      twistedArchTrace_const_mul_left, twistedArchTrace_lefschetz_baseChange]
    by_cases h : d₀ = d
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun heq ↦ h (injective_hcInfChar n heq).symm), mul_zero]
  refine ⟨heval, fun hne ↦ by rw [heval, ite_eq_right hne], fun heq ↦ ?_⟩
  rw [heval, ite_eq_left heq]; rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)
/-- **Regular $C$-Algebraic Infinitesimal-Character Selection** via doubled Harish-Chandra
parameters $\lambda^{\mathrm{HC}}_{a, \tau}$. -/
theorem twistedArchTrace_cAlgebraicLefschetz_selection {E : Type*} [Field E] {n : ℕ}
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ} (ha₁ : IsRegularCAlgebraicWeight a₁)
    (ha₂ : IsRegularCAlgebraicWeight a₂) (τ : E →+* ℂ) (ε : ℤˣ) :
    (harishChandraDoubledParam a₁ τ ≠ harishChandraDoubledParam a₂ τ →
        twistedArchTrace (cAlgebraicLefschetzFunc a₁ ha₁ τ ε)
          (twistedBaseChangeChar (dominantWeightOfCAlgebraic a₂ ha₂ τ)) = 0) ∧
      (harishChandraDoubledParam a₁ τ = harishChandraDoubledParam a₂ τ →
        twistedArchTrace (cAlgebraicLefschetzFunc a₁ ha₁ τ ε)
          (twistedBaseChangeChar (dominantWeightOfCAlgebraic a₂ ha₂ τ)) = ((ε : ℤ) : ℂ)) := by
  have hiff := (cAlgebraicWeight_eq_iff_harishChandraDoubledParam_and_char ha₁ ha₂ τ).1
  have hdom : dominantWeightOfCAlgebraic a₁ ha₁ τ = dominantWeightOfCAlgebraic a₂ ha₂ τ ↔
      a₁ τ = a₂ τ := ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  have htr := (twistedArchTrace_clozelDelormeLefschetz_infChar_orthog
    (dominantWeightOfCAlgebraic a₁ ha₁ τ) (dominantWeightOfCAlgebraic a₂ ha₂ τ) ε).1
  refine ⟨fun hne ↦ by unfold cAlgebraicLefschetzFunc; rw [htr, ite_eq_right]
                       exact fun hhc ↦ hne (hiff.mp (hdom.mp (injective_hcInfChar n hhc).symm)),
    fun heq ↦ by unfold cAlgebraicLefschetzFunc; rw [htr, ite_eq_left]
                 exact congrArg hcInfChar (hdom.mpr (hiff.mpr heq)).symm⟩
/-- **Annihilation of Non-Tempered / Non-Cohomological & Non-Conjugate-Self-Dual Packets**. -/
theorem twistedArchTrace_clozelDelormeLefschetz_nonTempered_vanish {n : ℕ}
    (d₀ : TauCeti.DominantWeight n) (ε : ℤˣ) :
    (∀ {ν : Fin n → ℤ} {Θ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ}, ¬ Function.Injective ν →
        (∀ θ₁ θ₂, Θ θ₁ θ₂ * compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂) =
          compactWeylNumerator ν (θ₁ - θ₂)) →
        twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) Θ = 0) ∧
      (∀ {ν : Fin n → ℤ} {Θ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ},
        (∀ σ : Equiv.Perm (Fin n), ν ∘ σ ≠ fun k ↦ d₀.1 k + compactWeylShift n k) →
        (∀ θ₁ θ₂, Θ θ₁ θ₂ * compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂) =
          compactWeylNumerator ν (θ₁ - θ₂)) →
        twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) Θ = 0) ∧
      (∀ d₁ d₂ : TauCeti.DominantWeight n,
        let ρ₁₂ := outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂))
        let ρ₂₁ := outerTensorProdRep (weylTorusRep d₂) (contragredientLinearRep (weylTorusRep d₁))
        twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (fun θ₁ θ₂ ↦
          twistedTraceChar (directSumRep ρ₁₂ ρ₂₁) (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap
            (fun k ↦ Circle.exp (θ₁ k), fun k ↦ Circle.exp (θ₂ k))) = 0) ∧
      (∀ {μ₁ μ₂ : Fin n → ℤ}, μ₁ + μ₂ ≠ 0 →
        twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε)
          (fun θ₁ θ₂ ↦ torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) = 0) := by
  have hfun : clozelDelormeLefschetzFunc n d₀ ε =
      fun θ₁ θ₂ ↦ ((ε : ℤ) : ℂ) * twistedLefschetzPseudocoeff d₀ θ₁ θ₂ :=
    funext fun _ ↦ funext fun _ ↦ kottwitzRescale_eq_mul_alt ε _
  refine ⟨fun hsing hΘ ↦ by rw [hfun, twistedArchTrace_const_mul_left,
      twistedArchTrace_lefschetz_singular_eq_zero d₀ hsing hΘ, mul_zero],
    fun horbit hΘ ↦ by rw [hfun, twistedArchTrace_const_mul_left,
      twistedArchTrace_lefschetz_nonCohomological_eq_zero d₀ hΘ horbit, mul_zero],
    fun d₁ d₂ ↦ twistedArchTrace_nonSelfDual_induced_eq_zero _ d₁ d₂,
    fun hnsd ↦ by rw [hfun, twistedArchTrace_const_mul_left,
      twistedArchTrace_lefschetz_nonNormFourier_eq_zero d₀ hnsd, mul_zero]⟩
/-- **Linearity, Coefficient Extraction & Mixed Tempered/Non-Tempered Packet Isolation**. -/
theorem twistedArchTrace_clozelDelormeLefschetz_spectralChar {n : ℕ}
    (S : Finset (TauCeti.DominantWeight n)) (m : TauCeti.DominantWeight n → ℂ)
    (d₀ : TauCeti.DominantWeight n) (ε : ℤˣ) :
    twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (twistedSpectralChar S m) =
        (if d₀ ∈ S then ((ε : ℤ) : ℂ) * m d₀ else 0) ∧
      (∀ {ν : Fin n → ℤ} {Θsing : (Fin n → ℝ) → (Fin n → ℝ) → ℂ} {μ₁ μ₂ : Fin n → ℤ},
        Continuous (Function.uncurry Θsing) → ¬ Function.Injective ν →
        (∀ θ₁ θ₂, Θsing θ₁ θ₂ * compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂) =
          compactWeylNumerator ν (θ₁ - θ₂)) → μ₁ + μ₂ ≠ 0 →
        twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (fun θ₁ θ₂ ↦
            twistedSpectralChar S m θ₁ θ₂ + Θsing θ₁ θ₂ +
              torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) =
          if d₀ ∈ S then ((ε : ℤ) : ℂ) * m d₀ else 0) := by
  have hpure : twistedArchTrace (clozelDelormeLefschetzFunc n d₀ ε) (twistedSpectralChar S m) =
      if d₀ ∈ S then ((ε : ℤ) : ℂ) * m d₀ else 0 := by
    unfold twistedSpectralChar
    rw [twistedArchTrace_finset_sum_right S (Θ := fun d θ₁ θ₂ ↦ m d * twistedBaseChangeChar d θ₁ θ₂)
      (continuous_clozelDelormeLefschetzFunc_and_span n d₀ ε ∅ 0).1
      (fun d _ ↦ continuous_const.mul (continuous_twistedBaseChangeChar d))]
    simp_rw [twistedArchTrace_const_mul_right,
      (twistedArchTrace_clozelDelormeLefschetz_infChar_orthog d₀ _ ε).1]
    by_cases hmem : d₀ ∈ S
    · rw [ite_eq_left hmem, Finset.sum_eq_single d₀ (fun d _ hne ↦ by
        rw [ite_eq_right (fun h ↦ hne (injective_hcInfChar n h)), mul_zero])
        (fun h ↦ absurd hmem h), ite_eq_left rfl, mul_comm]
    · rw [ite_eq_right hmem]; refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hne : hcInfChar d ≠ hcInfChar d₀ := fun h ↦ by
        have heq := injective_hcInfChar n h; subst heq; exact hmem hd
      rw [ite_eq_right hne, mul_zero]
  refine ⟨hpure, fun {ν} {Θsing} {μ₁ μ₂} hcont hsing hΘ hnsd ↦ ?_⟩
  let P : Fin 3 → (Fin n → ℝ) → (Fin n → ℝ) → ℂ :=
    ![twistedSpectralChar S m, Θsing, fun θ₁ θ₂ ↦ torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂]
  rw [show (fun θ₁ θ₂ ↦ twistedSpectralChar S m θ₁ θ₂ + Θsing θ₁ θ₂ +
        torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) =
        fun θ₁ θ₂ ↦ ∑ j : Fin 3, P j θ₁ θ₂ from funext fun _ ↦ funext fun _ ↦ by
      rw [Fin.sum_univ_three]; rfl,
    twistedArchTrace_finset_sum_right Finset.univ
      (continuous_clozelDelormeLefschetzFunc_and_span n d₀ ε ∅ 0).1 (fun j _ ↦ by
        fin_cases j
        · exact continuous_twistedSpectralChar S m
        · exact hcont
        · exact ((continuous_torusFourierChar μ₁).comp continuous_fst).mul
            ((continuous_torusFourierChar μ₂).comp continuous_snd)), Fin.sum_univ_three]
  change twistedArchTrace _ (twistedSpectralChar S m) + twistedArchTrace _ Θsing +
    twistedArchTrace _ (fun θ₁ θ₂ ↦ torusFourierChar μ₁ θ₁ * torusFourierChar μ₂ θ₂) = _
  rw [hpure, (twistedArchTrace_clozelDelormeLefschetz_nonTempered_vanish d₀ ε).1 hsing hΘ,
    (twistedArchTrace_clozelDelormeLefschetz_nonTempered_vanish d₀ ε).2.2.2 hnsd,
    add_zero, add_zero]
/-- **Bilinear Pairing & Spectral Uniqueness of Clozel–Delorme Lefschetz Spans**. -/
theorem clozelDelormeLefschetzSpan_pairing_and_unique {n : ℕ}
    (S T : Finset (TauCeti.DominantWeight n)) (c c₁ c₂ m : TauCeti.DominantWeight n → ℂ) :
    twistedWeylInner (fun θ₁ θ₂ ↦ star (clozelDelormeLefschetzSpan S c θ₁ θ₂))
        (twistedSpectralChar T m) = (∑ d ∈ S, if d ∈ T then c d * m d else 0) ∧
      ((∀ d ∈ S, twistedWeylInner (fun θ₁ θ₂ ↦ star (clozelDelormeLefschetzSpan S c₁ θ₁ θ₂))
          (twistedBaseChangeChar d) =
        twistedWeylInner (fun θ₁ θ₂ ↦ star (clozelDelormeLefschetzSpan S c₂ θ₁ θ₂))
          (twistedBaseChangeChar d)) →
        (∀ d ∈ S, c₁ d = c₂ d) ∧
          clozelDelormeLefschetzSpan S c₁ = clozelDelormeLefschetzSpan S c₂) := by
  have hpair : ∀ u v U, twistedWeylInner (fun θ₁ θ₂ ↦ star (clozelDelormeLefschetzSpan S u θ₁ θ₂))
      (twistedSpectralChar U v) = ∑ d ∈ S, if d ∈ U then u d * v d else 0 := fun u v U ↦ by
    rw [show (fun θ₁ θ₂ ↦ star (clozelDelormeLefschetzSpan S u θ₁ θ₂)) =
          fun θ₁ θ₂ ↦ ∑ d ∈ S, star (u d) * twistedBaseChangeChar d θ₁ θ₂ from funext fun _ ↦
        funext fun _ ↦ by unfold clozelDelormeLefschetzSpan; rw [star_sum]
                          exact Finset.sum_congr rfl fun d _ ↦ by
                            rw [star_mul', star_twistedLefschetzPseudocoeff_alt, mul_comm],
      ← star_star (twistedWeylInner _ _), ← twistedWeylInner_conj_symm,
      twistedWeylInner_finset_sum_right S (G := fun d θ₁ θ₂ ↦ star (u d) *
        twistedBaseChangeChar d θ₁ θ₂) (continuous_twistedSpectralChar U v)
        (fun d _ ↦ continuous_const.mul (continuous_twistedBaseChangeChar d)), star_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [twistedWeylInner_const_mul_right, star_mul', star_star, ← twistedWeylInner_conj_symm]
    unfold twistedSpectralChar; rw [twistedWeylInner_twistedBaseChangeChar_sum]
    by_cases hmem : d ∈ U <;> simp [hmem]
  refine ⟨hpair c m T, fun htr ↦ ?_⟩
  have hc : ∀ d ∈ S, c₁ d = c₂ d := fun d hd ↦ by
    have hev : ∀ u, twistedWeylInner (fun θ₁ θ₂ ↦ star (clozelDelormeLefschetzSpan S u θ₁ θ₂))
        (twistedBaseChangeChar d) = u d := fun u ↦ by
      have h := hpair u (fun _ ↦ 1) {d}
      rw [show twistedSpectralChar {d} (fun _ ↦ (1 : ℂ)) = twistedBaseChangeChar d from
        funext fun _ ↦ funext fun _ ↦ by unfold twistedSpectralChar; simp] at h
      rw [h, Finset.sum_eq_single d (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hd h)]; simp
    have h := htr d hd; rwa [hev c₁, hev c₂] at h
  exact ⟨hc, funext fun _ ↦ funext fun _ ↦ Finset.sum_congr rfl fun d hd ↦ by rw [hc d hd]⟩

end ClozelDelormeSelection

/-! ### 3. Archimedean Stable Transfer & Kottwitz–Shelstad Sign Matching -/

section ArchimedeanStableTransfer

/-- **Kottwitz Archimedean Sign vs. Longest-Weyl Sign Parity Law**: for even $n$,
$e(\mathrm{U}(n)) = (-1)^{n(n - 1)/2} = \mathrm{sgn}(w_0)$; across all $n \in \mathbb{N}$,
$e(\mathrm{U}(n)) \cdot (-1)^{n(n - 1)/2} = -1 \iff n \equiv 3 \pmod 4$. -/
theorem kottwitzSignDefinite_longWeylSign_parity (n : ℕ) :
    (Even n → kottwitzSignDefinite n = (-1 : ℤˣ) ^ (n * (n - 1) / 2) ∧
        kottwitzSignDefinite n = Equiv.Perm.sign (Fin.revPerm (n := n))) ∧
      kottwitzSignDefinite n * (-1 : ℤˣ) ^ (n * (n - 1) / 2) = (if n % 4 = 3 then -1 else 1) ∧
      (kottwitzSignDefinite n = (-1 : ℤˣ) ^ (n * (n - 1) / 2) ↔ n % 4 ≠ 3) := by
  have hprod : kottwitzSignDefinite n * (-1 : ℤˣ) ^ (n * (n - 1) / 2) =
      if n % 4 = 3 then -1 else 1 := by
    rw [kottwitzSignDefinite_mod_four, neg_one_pow_tri_mod_four_alt]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    interval_cases n % 4
    · simp [kottwitzSignDefinite_zero]
    · simp [kottwitzSignDefinite_one]
    · simp [kottwitzSignDefinite_two]
    · simp only [kottwitzSignDefinite_three, one_mul, ↓reduceIte]; exact Units.ext (by norm_num)
  have hiff : kottwitzSignDefinite n = (-1 : ℤˣ) ^ (n * (n - 1) / 2) ↔ n % 4 ≠ 3 :=
    ⟨fun heq h3 ↦ by rw [heq, units_int_sq_alt, ite_eq_left h3] at hprod
                     exact absurd (congrArg Units.val hprod) (by norm_num),
    fun hne ↦ by
      rw [ite_eq_right hne] at hprod
      have hmul := congrArg (· * (-1 : ℤˣ) ^ (n * (n - 1) / 2)) hprod
      rwa [mul_assoc, units_int_sq_alt, mul_one, one_mul] at hmul⟩
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, hprod, hiff⟩
  have h1 := hiff.mpr (by omega)
  exact ⟨h1, h1.trans (by rw [sign_revPerm, Nat.choose_two_right])⟩
/-- **Canonical Kottwitz-Signed Definite Base-Change Lefschetz Function**
$\phi_d^{\mathrm{def}}(\theta_1, \theta_2) = e(\mathrm{U}(n))\,f_d^{\mathrm{GL}}(\theta_1,
\theta_2)$. -/
@[expose] def definiteBaseChangeLefschetz (n : ℕ) (d : TauCeti.DominantWeight n)
    (θ₁ θ₂ : Fin n → ℝ) : ℂ :=
  clozelDelormeLefschetzFunc n d (kottwitzSignDefinite n) θ₁ θ₂
/-- **Pointwise Norm Descent, Weyl Denominator & Weyl-Measure Product Identities** for
$\phi_d^{\mathrm{def}}$. -/
theorem definiteBaseChangeLefschetz_norm_and_weylDenom {n : ℕ} (d₀ d : TauCeti.DominantWeight n)
    (θ₁ θ₂ : Fin n → ℝ) :
    definiteBaseChangeLefschetz n d₀ θ₁ θ₂ =
        kottwitzRescale (kottwitzSignDefinite n) (compactMatrixPseudocoeff d₀ (θ₁ - θ₂)) ∧
      definiteBaseChangeLefschetz n d₀ θ₁ θ₂ *
          star (compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂)) =
        kottwitzRescale (kottwitzSignDefinite n)
          (star (compactWeylNumerator (fun k ↦ d₀.1 k + compactWeylShift n k) (θ₁ - θ₂))) ∧
      (compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂) ≠ 0 →
        definiteBaseChangeLefschetz n d₀ θ₁ θ₂ = kottwitzRescale (kottwitzSignDefinite n)
            (star (compactWeylNumerator (fun k ↦ d₀.1 k + compactWeylShift n k) (θ₁ - θ₂)) /
              star (compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂))) ∧
        twistedBaseChangeChar d₀ θ₁ θ₂ =
          compactWeylNumerator (fun k ↦ d₀.1 k + compactWeylShift n k) (θ₁ - θ₂) /
            compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂)) ∧
      definiteBaseChangeLefschetz n d₀ θ₁ θ₂ * twistedBaseChangeChar d θ₁ θ₂ *
          (weylIntegrationWeight n (θ₁ - θ₂) : ℂ) =
        kottwitzRescale (kottwitzSignDefinite n)
          (star (compactWeylNumerator (fun k ↦ d₀.1 k + compactWeylShift n k) (θ₁ - θ₂)) *
            compactWeylNumerator (fun k ↦ d.1 k + compactWeylShift n k) (θ₁ - θ₂)) := by
  have hnorm : definiteBaseChangeLefschetz n d₀ θ₁ θ₂ =
      kottwitzRescale (kottwitzSignDefinite n) (compactMatrixPseudocoeff d₀ (θ₁ - θ₂)) := by
    unfold definiteBaseChangeLefschetz clozelDelormeLefschetzFunc
    rw [twistedLefschetzPseudocoeff_eq_compactMatrixPseudocoeff_norm]
  have hnum : definiteBaseChangeLefschetz n d₀ θ₁ θ₂ *
      star (compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂)) =
      kottwitzRescale (kottwitzSignDefinite n)
        (star (compactWeylNumerator (fun k ↦ d₀.1 k + compactWeylShift n k) (θ₁ - θ₂))) := by
    rw [hnorm, kottwitzRescale_eq_mul_alt, kottwitzRescale_eq_mul_alt, mul_assoc,
      compactMatrixPseudocoeff_eq_star_char, ← star_mul', compactWeylCharacter_mul_denom]
  refine ⟨hnorm, hnum, fun hreg ↦ ⟨by
      rw [kottwitzRescale_eq_mul_alt, ← mul_div_assoc, ← kottwitzRescale_eq_mul_alt]
      exact eq_div_of_mul_eq (by simpa [star_eq_zero] using hreg) hnum,
    by rw [twistedBaseChangeChar_eq_compactWeylCharacter]
       exact compactWeylCharacter_eq_div_of_denom_ne_zero d₀ hreg⟩, ?_⟩
  have h2 : twistedBaseChangeChar d θ₁ θ₂ * compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂) =
      compactWeylNumerator (fun k ↦ d.1 k + compactWeylShift n k) (θ₁ - θ₂) := by
    rw [twistedBaseChangeChar_eq_compactWeylCharacter]; exact compactWeylCharacter_mul_denom d _
  rw [ofReal_weylIntegrationWeight, kottwitzRescale_eq_mul_alt, ← h2]
  rw [kottwitzRescale_eq_mul_alt] at hnum
  linear_combination (twistedBaseChangeChar d θ₁ θ₂ *
    compactWeylNumerator (compactWeylShift n) (θ₁ - θ₂)) * hnum
/-- **Archimedean Stable Base-Change & Inner-Form Kottwitz–Shelstad Matching** (Kottwitz 1983;
Shelstad 1982; Labesse 2011, Ch. `[L.IV.A]` §3; Clozel–Harris–Labesse 2011, Ch. `[CHL.IV.C]` §4).
-/
theorem definiteBaseChangeLefschetz_stable_and_innerForm_match {p q : ℕ}
    (S : Finset (TauCeti.DominantWeight (p + q))) (m : TauCeti.DominantWeight (p + q) → ℂ)
    (d₀ d : TauCeti.DominantWeight (p + q)) :
    twistedArchTrace (definiteBaseChangeLefschetz (p + q) d₀) (twistedBaseChangeChar d) =
        kottwitzRescale (kottwitzSignDefinite (p + q))
          (compactSpectralTrace (compactMatrixPseudocoeff d₀) d) ∧
      twistedArchTrace (definiteBaseChangeLefschetz (p + q) d₀) (twistedBaseChangeChar d) =
        kottwitzRescale (kottwitzSignArch p q) (stablePseudocoeffTrace d₀ d) ∧
      twistedArchTrace (definiteBaseChangeLefschetz (p + q) d₀) (twistedBaseChangeChar d) =
        kottwitzRescale (twistedLefschetzSign (p + q)) (definitePseudocoeffTrace d₀ d) ∧
      twistedArchTrace (definiteBaseChangeLefschetz (p + q) d₀) (twistedSpectralChar S m) =
        kottwitzRescale (kottwitzSignDefinite (p + q))
          (∑ x ∈ S, m x * compactSpectralTrace (compactMatrixPseudocoeff d₀) x) := by
  have hbase : twistedArchTrace (definiteBaseChangeLefschetz (p + q) d₀) (twistedBaseChangeChar d) =
      kottwitzRescale (kottwitzSignDefinite (p + q))
        (compactSpectralTrace (compactMatrixPseudocoeff d₀) d) := by
    unfold definiteBaseChangeLefschetz
    rw [(twistedArchTrace_clozelDelormeLefschetz_infChar_orthog d₀ d _).1,
      compactSpectralTrace_compactMatrixPseudocoeff, kottwitzRescale_eq_mul_alt]
    by_cases h : d₀ = d
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun heq ↦ h (injective_hcInfChar _ heq).symm), mul_zero]
  have hdef_eq : compactSpectralTrace (compactMatrixPseudocoeff d₀) d =
      definitePseudocoeffTrace d₀ d := by
    rw [compactSpectralTrace_compactMatrixPseudocoeff, definitePseudocoeffTrace_eq_ite]
    by_cases h : d₀ = d <;> simp [h, Ne.symm]
  refine ⟨hbase, by rw [hbase, hdef_eq, kottwitzRescale_stablePseudocoeffTrace_eq_definite],
    by rw [hbase, hdef_eq, twistedLefschetzSign_eq_kottwitzSignDefinite], ?_⟩
  unfold definiteBaseChangeLefschetz
  rw [(twistedArchTrace_clozelDelormeLefschetz_spectralChar S m d₀ _).1, kottwitzRescale_eq_mul_alt]
  simp_rw [compactSpectralTrace_compactMatrixPseudocoeff]
  by_cases hmem : d₀ ∈ S
  · rw [ite_eq_left hmem, Finset.sum_eq_single d₀
      (fun _ _ hne ↦ by rw [ite_eq_right hne.symm, mul_zero]) (fun h ↦ absurd hmem h),
      ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hmem, Finset.sum_eq_zero fun x hx ↦ by
      rw [ite_eq_right (fun h : d₀ = x ↦ hmem (h ▸ hx)), mul_zero], mul_zero]
/-- **Global Archimedean Lefschetz Transfer Product** across all archimedean places $v \in V$. -/
@[expose] def globalArchLefschetzTransfer {V : Type*} [Fintype V] {n : ℕ}
    (d : V → TauCeti.DominantWeight n) (θ₁ θ₂ : V → Fin n → ℝ) : ℂ :=
  ∏ v : V, definiteBaseChangeLefschetz n (d v) (θ₁ v) (θ₂ v)
/-- **Global Archimedean Product Factorization, Automorphic Trace Matching & CM Specialization**. -/
theorem globalArchLefschetzTransfer_factorization_and_automorphic {V ι : Type*} [Fintype V] {n : ℕ}
    (S : Finset ι) (m : ι → ℕ) (ds : ι → V → TauCeti.DominantWeight n) (h_fin : ι → ℂ)
    (d₀ d : V → TauCeti.DominantWeight n) (θ₁ θ₂ : V → Fin n → ℝ) [Decidable (d₀ = d)] :
    let G := GlobalUnitaryInvariants.definite V n (∅ : Finset ℕ)
    globalArchLefschetzTransfer d₀ θ₁ θ₂ = kottwitzRescale (archKottwitzSignProd G)
        (∏ v : V, compactMatrixPseudocoeff (d₀ v) (θ₁ v - θ₂ v)) ∧
      (∏ v : V, twistedArchTrace (definiteBaseChangeLefschetz n (d₀ v))
        (twistedBaseChangeChar (d v))) =
        kottwitzRescale (archKottwitzSignProd G) (if d₀ = d then 1 else 0) ∧
      (∑ i ∈ S, (m i : ℂ) * (∏ v : V, twistedArchTrace (definiteBaseChangeLefschetz n (d₀ v))
        (twistedBaseChangeChar (ds i v))) * h_fin i) =
        kottwitzRescale (archKottwitzSignProd G) (globalDefiniteArchTrace S m ds h_fin d₀) ∧
      archKottwitzSignProd G = (-1 : ℤˣ) ^ (Fintype.card V * (n ^ 2 / 4)) ∧
      ((Odd n ∨ 4 ∣ n ∨ 2 ∣ Fintype.card V) → (∏ v : V, twistedArchTrace
        (definiteBaseChangeLefschetz n (d₀ v)) (twistedBaseChangeChar (d v))) =
        if d₀ = d then 1 else 0) := by
  intro G
  have harch : archKottwitzSignProd G = (-1 : ℤˣ) ^ (Fintype.card V * (n ^ 2 / 4)) := by
    have h := archKottwitzSignProd_of_isDefinite (GlobalUnitaryInvariants.isDefinite_definite V n
      (∅ : Finset ℕ)); rwa [GlobalUnitaryInvariants.definite_rank] at h
  have hks : (∏ _v : V, kottwitzSignDefinite n) = archKottwitzSignProd G := by
    rw [harch, Finset.prod_const, Finset.card_univ, kottwitzSignDefinite_eq, ← pow_mul, mul_comm]
  have htr_all : ∀ (u : V → TauCeti.DominantWeight n) [Decidable (d₀ = u)],
      (∏ v : V, twistedArchTrace (definiteBaseChangeLefschetz n (d₀ v))
          (twistedBaseChangeChar (u v))) =
        kottwitzRescale (archKottwitzSignProd G) (if d₀ = u then 1 else 0) := fun u _ ↦ by
    have hloc : ∀ a b : TauCeti.DominantWeight n, twistedArchTrace (definiteBaseChangeLefschetz n a)
        (twistedBaseChangeChar b) = kottwitzRescale (kottwitzSignDefinite n)
        (compactSpectralTrace (compactMatrixPseudocoeff a) b) := fun a b ↦
      (definiteBaseChangeLefschetz_stable_and_innerForm_match (p := n) (q := 0) ∅ (fun _ ↦ 0) a b).1
    simp_rw [hloc]; rw [prod_kottwitzRescale, hks, (globalArch_trace_and_endoscopic_factorization
      (n₁ := 0) (n₂ := 0) d₀ u (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)).1]
  refine ⟨by unfold globalArchLefschetzTransfer
             simp_rw [(definiteBaseChangeLefschetz_norm_and_weylDenom _ 0 _ _).1]
             rw [prod_kottwitzRescale, hks], htr_all d, ?_, harch, fun hunob ↦ ?_⟩
  · classical
    rw [(globalDefiniteArchTrace_eq_filter_and_twisted S m ds h_fin d₀).1,
      kottwitzRescale_eq_mul_alt, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [htr_all (ds i), kottwitzRescale_eq_mul_alt]
    by_cases hi : ds i = d₀
    · rw [ite_eq_left hi, ite_eq_left hi.symm]; ring
    · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi)]; ring
  · have hsq : (-1 : ℤˣ) ^ 2 = 1 := Units.ext (by norm_num)
    have h1 : archKottwitzSignProd G = 1 := by
      rcases hunob with hodd | ⟨k, rfl⟩ | ⟨r, hr⟩
      · exact (globalKottwitzSignProd_of_odd G
          (by rw [GlobalUnitaryInvariants.definite_rank]; exact hodd)).1
      · rw [harch, show (4 * k) ^ 2 / 4 = 4 * k ^ 2 by
            rw [show (4 * k) ^ 2 = 4 * (4 * k ^ 2) by ring, Nat.mul_div_right _ (by norm_num)],
          show Fintype.card V * (4 * k ^ 2) = 2 * (Fintype.card V * (2 * k ^ 2)) by ring,
          pow_mul, hsq, one_pow]
      · rw [harch, hr, show 2 * r * (n ^ 2 / 4) = 2 * (r * (n ^ 2 / 4)) by ring,
          pow_mul, hsq, one_pow]
    rw [htr_all d, h1, kottwitzRescale_one]

end ArchimedeanStableTransfer

/-! ### 4. Archimedean Endoscopic Transfer to $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$ -/

section ArchimedeanEndoscopicLefschetzTransfer

/-- Coxeter inversion-length parity sign $(-1)^{\ell(w)} \in \mathbb{Z}^\times$ on $S_n$. -/
@[expose] def shuffleParitySign {n : ℕ} (w : Equiv.Perm (Fin n)) : ℤˣ :=
  (-1 : ℤˣ) ^ permInversionCount w
/-- Identification of the inversion-length parity sign $(-1)^{\ell(w)}$ with `Equiv.Perm.sign w`. -/
theorem shuffleParitySign_eq_perm_sign {n : ℕ} (w : Equiv.Perm (Fin n)) :
    shuffleParitySign w = Equiv.Perm.sign w :=
  (sign_eq_neg_one_pow_permInversionCount w).symm
/-- **Binomial Shuffle Count, Strict Dominance Preservation & Harish-Chandra Weight Splitting**
(Shelstad 1982; Labesse 1999, Ch. 3–4; Labesse 2011, Ch. `[L.IV.A]` §3). -/
theorem endoscopicShuffle_count_strictDominance_and_hcSplit {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) :
    (shufflePermFinset n₁ n₂).card = Nat.choose (n₁ + n₂) n₁ ∧
      (shufflePermFinset n₁ n₂).card = Nat.choose (n₁ + n₂) n₂ ∧
      StrictAnti (hcInfChar (endoscopicWeightLeft d w hw)) ∧
      StrictAnti (hcInfChar (endoscopicWeightRight d w hw)) ∧
      (∀ (i : Fin n₁) (j : Fin n₂), (endoscopicWeightLeft d w hw).1 i + compactWeylShift n₁ i ≠
        (endoscopicWeightRight d w hw).1 j + compactWeylShift n₂ j) ∧
      (∀ i : Fin n₁, hcInfChar (endoscopicWeightLeft d w hw) i =
        hcInfChar d (w (Fin.castAdd n₂ i)) + (n₂ : ℚ) / 2) ∧
      (∀ j : Fin n₂, hcInfChar (endoscopicWeightRight d w hw) j =
        hcInfChar d (w (Fin.natAdd n₁ j)) + (n₁ : ℚ) / 2) ∧
      centralCharExp (endoscopicWeightLeft d w hw) +
          centralCharExp (endoscopicWeightRight d w hw) =
        centralCharExp d + (n₁ : ℤ) * (n₂ : ℤ) := by
  have hsh := endoscopicWeight_shifted_append d w hw
  have hL : ∀ i, (endoscopicWeightLeft d w hw).1 i + compactWeylShift n₁ i =
      d.1 (w (Fin.castAdd n₂ i)) + compactWeylShift (n₁ + n₂) (w (Fin.castAdd n₂ i)) := fun i ↦ by
    simpa [Fin.append_left] using congrFun hsh (Fin.castAdd n₂ i)
  have hR : ∀ j, (endoscopicWeightRight d w hw).1 j + compactWeylShift n₂ j =
      d.1 (w (Fin.natAdd n₁ j)) + compactWeylShift (n₁ + n₂) (w (Fin.natAdd n₁ j)) := fun j ↦ by
    simpa [Fin.append_right] using congrFun hsh (Fin.natAdd n₁ j)
  refine ⟨card_shufflePermFinset n₁ n₂,
    (card_shufflePermFinset n₁ n₂).trans (by rw [← Nat.choose_symm_add]),
    strictAnti_hcInfChar _, strictAnti_hcInfChar _, fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hbad := congrArg Fin.val (w.injective ((strictAnti_add_compactWeylShift
      d.antitone).injective ((hL i).symm.trans (hij.trans (hR j)))))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hbad; have := i.2; omega
  · rw [hcInfChar_eq_compactWeylShift, hcInfChar_eq_compactWeylShift]
    have hi : ((endoscopicWeightLeft d w hw).1 i + compactWeylShift n₁ i : ℚ) =
        (d.1 (w (Fin.castAdd n₂ i)) + compactWeylShift (n₁ + n₂) (w (Fin.castAdd n₂ i)) : ℚ) := by
      exact_mod_cast hL i
    push_cast at hi ⊢; linarith
  · rw [hcInfChar_eq_compactWeylShift, hcInfChar_eq_compactWeylShift]
    have hj : ((endoscopicWeightRight d w hw).1 j + compactWeylShift n₂ j : ℚ) =
        (d.1 (w (Fin.natAdd n₁ j)) + compactWeylShift (n₁ + n₂) (w (Fin.natAdd n₁ j)) : ℚ) := by
      exact_mod_cast hR j
    push_cast at hj ⊢; linarith
  · have hsum : (∑ i : Fin n₁, ((endoscopicWeightLeft d w hw).1 i + compactWeylShift n₁ i)) +
        (∑ j : Fin n₂, ((endoscopicWeightRight d w hw).1 j + compactWeylShift n₂ j)) =
        ∑ k : Fin (n₁ + n₂), (d.1 k + compactWeylShift (n₁ + n₂) k) := by
      rw [← Equiv.sum_comp w (fun k ↦ d.1 k + compactWeylShift (n₁ + n₂) k),
        ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ hL i)
        (Finset.sum_congr rfl fun j _ ↦ hR j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have h1 := two_mul_sum_shift_alt n₁; have h2 := two_mul_sum_shift_alt n₂
    have h12 := two_mul_sum_shift_alt (n₁ + n₂); push_cast at h12
    change centralCharExp (endoscopicWeightLeft d w hw) + _ +
      (centralCharExp (endoscopicWeightRight d w hw) + _) = centralCharExp d + _ at hsum; linarith
/-- **Archimedean Endoscopic Lefschetz Transfer Function** to $\mathrm{U}(n_1) \times
\mathrm{U}(n_2)$ parametrized by $(n_1, n_2)$-shuffles with Coxeter sign $(-1)^{\ell(w)}$ and
endoscopic definite Kottwitz sign ratio (Labesse 1999, Ch. 3–4; Labesse 2011, Ch. `[L.IV.A]` §3).
-/
@[expose] def endoscopicLefschetzTransfer {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ) : ℂ :=
  kottwitzRescale (endoscopicDefiniteSignRatio n₁ n₂)
    (∑ w ∈ (shufflePermFinset n₁ n₂).attach, ((shuffleParitySign w.1 : ℤ) : ℂ) *
      (definiteBaseChangeLefschetz n₁
          (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2)) α₁ α₂ *
        definiteBaseChangeLefschetz n₂
          (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2)) β₁ β₂))
/-- **Cross-Vandermonde & Pseudocoefficient Endoscopic Transfer Identity**:
$\phi_d^H$ equals $e(\mathrm{U}(n_1 + n_2))\,\overline{\Theta_d^{\mathrm{endo}}}$, matches
$\overline{\Delta_{\mathrm{cross}}} \cdot \phi_d^{\mathrm{def}}$ pointwise, and agrees with
$e(\mathrm{U}(n_1)) e(\mathrm{U}(n_2))\,f_d^{\mathrm{GL}, H}$. -/
theorem endoscopicLefschetzTransfer_eq_crossVandermonde_and_pseudocoeff {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ) :
    endoscopicLefschetzTransfer d α₁ α₂ β₁ β₂ = kottwitzRescale (kottwitzSignDefinite (n₁ + n₂))
        (star (twistedEndoscopicTransfer d α₁ α₂ β₁ β₂)) ∧
      endoscopicLefschetzTransfer d α₁ α₂ β₁ β₂ =
        star (endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂)) *
          definiteBaseChangeLefschetz (n₁ + n₂) d (Fin.append α₁ β₁) (Fin.append α₂ β₂) ∧
      endoscopicLefschetzTransfer d α₁ α₂ β₁ β₂ =
        kottwitzRescale (kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂)
          (twistedEndoscopicPseudocoeffTransfer d α₁ α₂ β₁ β₂) := by
  have h1 : endoscopicLefschetzTransfer d α₁ α₂ β₁ β₂ =
      kottwitzRescale (kottwitzSignDefinite (n₁ + n₂))
        (star (twistedEndoscopicTransfer d α₁ α₂ β₁ β₂)) := by
    unfold endoscopicLefschetzTransfer
    rw [show (∑ w ∈ (shufflePermFinset n₁ n₂).attach, ((shuffleParitySign w.1 : ℤ) : ℂ) *
            (definiteBaseChangeLefschetz n₁
                (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2)) α₁ α₂ *
              definiteBaseChangeLefschetz n₂
                (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2)) β₁ β₂)) =
          kottwitzRescale (kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂)
            (star (endoscopicCharacterTransfer d (α₁ - α₂) (β₁ - β₂))) from by
        rw [endoscopicCharacterTransfer_eq_sum_shuffle, star_sum, kottwitzRescale_eq_mul_alt,
          Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [(definiteBaseChangeLefschetz_norm_and_weylDenom _ 0 _ _).1,
          (definiteBaseChangeLefschetz_norm_and_weylDenom _ 0 _ _).1,
          compactMatrixPseudocoeff_eq_star_char, compactMatrixPseudocoeff_eq_star_char,
          kottwitzRescale_mul_kottwitzRescale, kottwitzRescale_eq_mul_alt,
          shuffleParitySign_eq_perm_sign, star_mul', star_mul', star_intCast]; ring,
      kottwitzRescale_mul, kottwitzSignDefinite_mul_ratio_alt,
      twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer]
  refine ⟨h1, h1.trans ?_, h1.trans ?_⟩
  · rw [twistedEndoscopicTransfer_eq_crossVandermonde_mul, star_mul', kottwitzRescale_eq_mul_alt,
      show definiteBaseChangeLefschetz (n₁ + n₂) d (Fin.append α₁ β₁) (Fin.append α₂ β₂) =
        ((kottwitzSignDefinite (n₁ + n₂) : ℤ) : ℂ) *
          star (twistedBaseChangeChar d (Fin.append α₁ β₁) (Fin.append α₂ β₂)) from by
        rw [(definiteBaseChangeLefschetz_norm_and_weylDenom _ 0 _ _).1, kottwitzRescale_eq_mul_alt,
          compactMatrixPseudocoeff_eq_star_char, twistedBaseChangeChar_eq_compactWeylCharacter]
        congr 2]; ring
  · rw [(twistedEndoscopicPseudocoeffTransfer_eq_norm_and_star d α₁ α₂ β₁ β₂).2,
      kottwitzRescale_mul, mul_comm (kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂),
      kottwitzSignDefinite_mul_ratio_alt]
/-- Spectral pairing of `endoscopicLefschetzTransfer d` against $\chi_{d_1} \boxtimes \chi_{d_2}$
on $H = \mathrm{U}(n_1) \times \mathrm{U}(n_2)$. -/
@[expose] def endoscopicLefschetzSpectralEval {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂) : ℂ :=
  star (weylProductInner (fun φ₁ φ₂ ↦ compactWeylCharacter d₁ φ₁ * compactWeylCharacter d₂ φ₂)
    (fun φ₁ φ₂ ↦ star (endoscopicLefschetzTransfer d φ₁ 0 φ₂ 0)))
/-- **Signed Euler–Poincaré Endoscopic Character Identity** (Shelstad 1982; Labesse 1999, Ch. 3–4;
Labesse 2011, Ch. `[L.IV.A]` §3). -/
theorem endoscopicLefschetzSpectralEval_character_identity {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (d₁ : TauCeti.DominantWeight n₁)
    (d₂ : TauCeti.DominantWeight n₂) :
    (∀ (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w),
        endoscopicLefschetzSpectralEval d (endoscopicWeightLeft d w hw)
          (endoscopicWeightRight d w hw) =
          kottwitzRescale (kottwitzSignDefinite (n₁ + n₂)) ((shuffleParitySign w : ℤ) : ℂ)) ∧
      ((∀ (u : Equiv.Perm (Fin (n₁ + n₂))) (hu : IsShufflePerm n₁ n₂ u),
          ¬ (d₁ = endoscopicWeightLeft d u hu ∧ d₂ = endoscopicWeightRight d u hu)) →
        endoscopicLefschetzSpectralEval d d₁ d₂ = 0) ∧
      endoscopicLefschetzSpectralEval d d₁ d₂ = kottwitzRescale (kottwitzSignDefinite (n₁ + n₂))
        (weylInner (compactWeylCharacter d) (endoscopicCharacterLift d₁ d₂)) ∧
      endoscopicLefschetzSpectralEval d d₁ d₂ =
        kottwitzRescale (kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂)
          (endoscopicTwistedTrace (twistedEndoscopicPseudocoeffTransfer d) d₁ d₂) := by
  have hrew : ∀ u₁ u₂, endoscopicLefschetzSpectralEval d u₁ u₂ =
      kottwitzRescale (kottwitzSignDefinite (n₁ + n₂)) (star (weylProductInner
        (fun φ₁ φ₂ ↦ compactWeylCharacter u₁ φ₁ * compactWeylCharacter u₂ φ₂)
        (endoscopicCharacterTransfer d))) := fun u₁ u₂ ↦ by
    unfold endoscopicLefschetzSpectralEval
    rw [show (fun φ₁ φ₂ ↦ star (endoscopicLefschetzTransfer d φ₁ 0 φ₂ 0)) =
        fun φ₁ φ₂ ↦ ((kottwitzSignDefinite (n₁ + n₂) : ℤ) : ℂ) *
          endoscopicCharacterTransfer d φ₁ φ₂ from funext fun φ₁ ↦ funext fun φ₂ ↦ by
        rw [(endoscopicLefschetzTransfer_eq_crossVandermonde_and_pseudocoeff d φ₁ 0 φ₂ 0).1,
          kottwitzRescale_eq_mul_alt, star_mul', star_intCast, star_star,
          twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer, sub_zero, sub_zero, mul_comm],
      weylProductInner_const_mul_right, star_mul', star_intCast, kottwitzRescale_eq_mul_alt]
  have hsh : ∀ w (hw : IsShufflePerm n₁ n₂ w), endoscopicLefschetzSpectralEval d
      (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) =
      kottwitzRescale (kottwitzSignDefinite (n₁ + n₂)) ((shuffleParitySign w : ℤ) : ℂ) :=
    fun w hw ↦ by rw [hrew, weylProductInner_endoscopicCharacterTransfer_of_shuffle d w hw,
      star_intCast, shuffleParitySign_eq_perm_sign]
  have hvan : (∀ u (hu : IsShufflePerm n₁ n₂ u),
      ¬ (d₁ = endoscopicWeightLeft d u hu ∧ d₂ = endoscopicWeightRight d u hu)) →
      endoscopicLefschetzSpectralEval d d₁ d₂ = 0 := fun hnot ↦ by
    rw [hrew, weylProductInner_endoscopicCharacterTransfer_eq_zero_of_not_mem d d₁ d₂ hnot,
      star_zero, kottwitzRescale_eq_mul_alt, mul_zero]
  have hgeom : endoscopicLefschetzSpectralEval d d₁ d₂ = kottwitzRescale
      (kottwitzSignDefinite (n₁ + n₂))
      (weylInner (compactWeylCharacter d) (endoscopicCharacterLift d₁ d₂)) := by
    by_cases hmem : ∃ (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w),
        d₁ = endoscopicWeightLeft d w hw ∧ d₂ = endoscopicWeightRight d w hw
    · rcases hmem with ⟨w, hw, rfl, rfl⟩
      rw [hsh w hw, shuffleParitySign_eq_perm_sign,
        show endoscopicCharacterLift (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) =
          fun θ ↦ ((Equiv.Perm.sign w : ℤ) : ℂ) * compactWeylCharacter d θ from funext fun θ ↦ by
          rw [endoscopicCharacterLift_of_endoscopicWeight d w hw θ, Units.smul_def, zsmul_eq_mul],
        weylInner_const_mul_right, weylInner_compactWeylCharacter, ite_eq_left rfl, mul_one]
    · push Not at hmem
      have hnot : ∀ u (hu : IsShufflePerm n₁ n₂ u),
          ¬ (d₁ = endoscopicWeightLeft d u hu ∧ d₂ = endoscopicWeightRight d u hu) :=
        fun u hu ⟨h1, h2⟩ ↦ hmem u hu h1 h2
      have h0 := (endoscopicPseudocoeffTransfer_spectral_eval d 1 (isShufflePerm_one n₁ n₂)
        d₁ d₂ hnot).2.1
      have hm := (endoscopicPseudocoeffTransfer_spectral_geometric_match d d₁ d₂).1
      rw [h0, kottwitzRescale_eq_mul_alt, mul_zero] at hm; exact (hvan hnot).trans hm
  exact ⟨hsh, hvan, hgeom, by rw [hgeom, (endoscopicPseudocoeffTransfer_spectral_geometric_match d
    d₁ d₂).2, (endoscopicPseudocoeffTransfer_spectral_geometric_match d d₁ d₂).1]⟩
/-- **Signed Binomial Sum, Odd Cross-Dimension Cancellation & Global Endoscopic Product**. -/
theorem endoscopicLefschetzSpectralEval_sums_and_global_prod {V : Type*} [Fintype V] {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (dv : V → TauCeti.DominantWeight (n₁ + n₂))
    (d₁v : V → TauCeti.DominantWeight n₁) (d₂v : V → TauCeti.DominantWeight n₂) :
    (∑ w ∈ (shufflePermFinset n₁ n₂).attach, ((shuffleParitySign w.1 : ℤ) : ℂ) *
          endoscopicLefschetzSpectralEval d
            (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2))
            (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2))) =
        kottwitzRescale (kottwitzSignDefinite (n₁ + n₂)) ((Nat.choose (n₁ + n₂) n₁ : ℕ) : ℂ) ∧
      (Odd (n₁ * n₂) → (∑ w ∈ (shufflePermFinset n₁ n₂).attach,
          endoscopicLefschetzSpectralEval d
            (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2))
            (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2))) = 0) ∧
      (∏ v : V, endoscopicLefschetzSpectralEval (dv v) (d₁v v) (d₂v v)) =
        kottwitzRescale ((-1 : ℤˣ) ^ (Fintype.card V * ((n₁ + n₂) ^ 2 / 4)))
          (∏ v : V, weylInner (compactWeylCharacter (dv v))
            (endoscopicCharacterLift (d₁v v) (d₂v v))) := by
  refine ⟨by rw [Finset.sum_congr rfl fun w _ ↦ by
        rw [(endoscopicLefschetzSpectralEval_character_identity d 0 0).1 w.1 _,
          kottwitzRescale_eq_mul_alt, mul_left_comm, ← Int.cast_mul, ← Units.val_mul,
          units_int_sq_alt, Units.val_one, Int.cast_one, mul_one], Finset.sum_const,
        Finset.card_attach, card_shufflePermFinset, nsmul_eq_mul, kottwitzRescale_eq_mul_alt,
        mul_comm], fun hodd ↦ ?_, by
    simp_rw [(endoscopicLefschetzSpectralEval_character_identity _ _ _).2.2.1]
    rw [prod_kottwitzRescale, Finset.prod_const, Finset.card_univ, kottwitzSignDefinite_eq,
      ← pow_mul, mul_comm]⟩
  let inv : {w // w ∈ shufflePermFinset n₁ n₂} → {w // w ∈ shufflePermFinset n₁ n₂} := fun w ↦
    ⟨shuffleDual w.1, (mem_shufflePermFinset _).mpr
      (isShufflePerm_shuffleDual ((mem_shufflePermFinset w.1).mp w.2))⟩
  let F : {w // w ∈ shufflePermFinset n₁ n₂} → ℂ := fun w ↦ endoscopicLefschetzSpectralEval d
    (endoscopicWeightLeft d w.1 ((mem_shufflePermFinset w.1).mp w.2))
    (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2))
  have hbij : ∑ w ∈ (shufflePermFinset n₁ n₂).attach, F (inv w) =
      ∑ w ∈ (shufflePermFinset n₁ n₂).attach, F w :=
    Finset.sum_nbij' inv inv (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun w _ ↦ Subtype.ext (shuffleDual_involutive n₁ n₂ w.1))
      (fun w _ ↦ Subtype.ext (shuffleDual_involutive n₁ n₂ w.1)) (fun _ _ ↦ rfl)
  have hneg : ∑ w ∈ (shufflePermFinset n₁ n₂).attach, F (inv w) =
      -(∑ w ∈ (shufflePermFinset n₁ n₂).attach, F w) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [F, inv]
    rw [(endoscopicLefschetzSpectralEval_character_identity d 0 0).1 _ _,
      (endoscopicLefschetzSpectralEval_character_identity d 0 0).1 _ _,
      shuffleParitySign_eq_perm_sign, shuffleParitySign_eq_perm_sign, sign_shuffleDual,
      hodd.neg_one_pow, kottwitzRescale_eq_mul_alt, kottwitzRescale_eq_mul_alt,
      Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]; ring
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∑ w ∈ (shufflePermFinset n₁ n₂).attach, F w = 0 by
    linear_combination hneg - hbij)).resolve_left (by norm_num)

end ArchimedeanEndoscopicLefschetzTransfer

/-! ### 5. Concrete Low-Rank Realizations ($n = 1, 2, 3$) & Sharpness Counterexamples -/

section LowRankRealizationsAndSharpness

private lemma endoscopicWeight_coord_alt {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) :
    (∀ i : Fin n₁, (endoscopicWeightLeft d w hw).1 i =
      d.1 (w (Fin.castAdd n₂ i)) + ((n₂ : ℤ) + (i.1 : ℤ) - ((w (Fin.castAdd n₂ i)).1 : ℤ))) ∧
    (∀ j : Fin n₂, (endoscopicWeightRight d w hw).1 j =
      d.1 (w (Fin.natAdd n₁ j)) + ((n₁ : ℤ) + (j.1 : ℤ) - ((w (Fin.natAdd n₁ j)).1 : ℤ))) := by
  have hsh := endoscopicWeight_shifted_append d w hw
  refine ⟨fun i ↦ by have h := congrFun hsh (Fin.castAdd n₂ i)
                     simp only [Fin.append_left, Function.comp_apply, compactWeylShift_eq_alt] at h
                     push_cast at h; omega,
    fun j ↦ by have h := congrFun hsh (Fin.natAdd n₁ j)
               simp only [Fin.append_right, Function.comp_apply, compactWeylShift_eq_alt] at h
               push_cast at h; omega⟩
/-- **Low-Rank Realization ($n = 1$)**: degree-$0$ cohomology Lefschetz number, $e(\mathrm{U}(1))
= +1$, explicit $\phi_k^{\mathrm{def}}(\theta_1, \theta_2) = e^{-i k (\theta_1 - \theta_2)}$,
exact selection $\delta_{k_0, k}$, and trivial global archimedean sign across $d$ places. -/
theorem archLefschetz_lowRank_n1_realization (k₀ k : ℤ) (d : ℕ) (θ₁ θ₂ : Fin 1 → ℝ) :
    let w₀ : TauCeti.DominantWeight 1 := ⟨fun _ ↦ k₀, antitone_const⟩
    let w : TauCeti.DominantWeight 1 := ⟨fun _ ↦ k, antitone_const⟩
    gradedLefschetzNumber 0 (extPowerSpace ℂ 0) (extPowerDiagEndo (fun i : Fin 0 ↦ Fin.elim0 i)) =
        1 ∧ kottwitzSignDefinite 1 = 1 ∧
      definiteBaseChangeLefschetz 1 w₀ θ₁ θ₂ =
        Complex.exp (Complex.I * (-k₀ : ℂ) * ((θ₁ 0 - θ₂ 0 : ℝ) : ℂ)) ∧
      twistedArchTrace (definiteBaseChangeLefschetz 1 w₀) (twistedBaseChangeChar w) =
        (if k = k₀ then 1 else 0) ∧ (∏ _v : Fin d, kottwitzSignDefinite 1) = 1 := by
  intro w₀ w
  refine ⟨by rw [(gradedLefschetzNumber_extPowerDiagEndo _).2]; simp, kottwitzSignDefinite_one,
    by rw [(definiteBaseChangeLefschetz_norm_and_weylDenom w₀ 0 θ₁ θ₂).1, kottwitzSignDefinite_one,
         kottwitzRescale_one, (lowRank_n1_pseudocoeff_realization k₀ (θ₁ - θ₂)).2.2.2.1]; rfl,
    ?_, by simp [kottwitzSignDefinite_one]⟩
  rw [(definiteBaseChangeLefschetz_stable_and_innerForm_match (p := 1) (q := 0) ∅ (fun _ ↦ 0)
    w₀ w).1, kottwitzSignDefinite_one, kottwitzRescale_one,
    compactSpectralTrace_compactMatrixPseudocoeff]
  by_cases hk : k = k₀
  · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (fun h ↦ hk (congrFun (congrArg Subtype.val h) 0).symm), ite_eq_right hk]
/-- **Low-Rank Endoscopic Decomposition ($n = 2$, $\mathrm{U}(2) \to \mathrm{U}(1) \times
\mathrm{U}(1)$)**: the `2` shuffles $w_0 = 1, w_1 = (0\ 1)$ carry parity signs $+1, -1$, produce
split weights $((k_1 + 1), (k_2))$ and $((k_2), (k_1 + 1))$, yield endoscopic Lefschetz traces
$-1, +1$, and witness $\mathrm{Lef}_{-I}(\Lambda^\bullet(\mathbb{C})) = 2$. -/
theorem archLefschetz_lowRank_u2_endoscopic_decomposition {k₁ k₂ : ℤ} (hk : k₂ ≤ k₁) :
    let d : TauCeti.DominantWeight (1 + 1) :=
      ⟨![k₁, k₂], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [hk] at hij ⊢⟩
    let hw₀ : IsShufflePerm 1 1 (1 : Equiv.Perm (Fin (1 + 1))) := isShufflePerm_one 1 1
    let hw₁ : IsShufflePerm 1 1 (Equiv.swap 0 1) :=
      (mem_shufflePermFinset _).mp (by rw [shufflePermFinset_one_one.1]; simp)
    (shufflePermFinset 1 1).card = 2 ∧ shuffleParitySign (1 : Equiv.Perm (Fin 2)) = 1 ∧
      shuffleParitySign (Equiv.swap (0 : Fin 2) 1) = -1 ∧
      (endoscopicWeightLeft d 1 hw₀).1 0 = k₁ + 1 ∧ (endoscopicWeightRight d 1 hw₀).1 0 = k₂ ∧
      (endoscopicWeightLeft d _ hw₁).1 0 = k₂ ∧ (endoscopicWeightRight d _ hw₁).1 0 = k₁ + 1 ∧
      endoscopicLefschetzSpectralEval d (endoscopicWeightLeft d 1 hw₀)
        (endoscopicWeightRight d 1 hw₀) = -1 ∧
      endoscopicLefschetzSpectralEval d (endoscopicWeightLeft d _ hw₁)
        (endoscopicWeightRight d _ hw₁) = 1 ∧
      gradedLefschetzNumber 1 (extPowerSpace ℂ 1) (extPowerDiagEndo (fun _ : Fin 1 ↦ (-1 : ℂ))) =
        2 := by
  intro d hw₀ hw₁
  have hs0 : shuffleParitySign (1 : Equiv.Perm (Fin 2)) = 1 :=
    (shuffleParitySign_eq_perm_sign _).trans shufflePermFinset_one_one.2.2.1
  have hs1 : shuffleParitySign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    (shuffleParitySign_eq_perm_sign _).trans shufflePermFinset_one_one.2.2.2
  have hev : ∀ (w : Equiv.Perm (Fin (1 + 1))) (hw : IsShufflePerm 1 1 w),
      endoscopicLefschetzSpectralEval d (endoscopicWeightLeft d w hw)
        (endoscopicWeightRight d w hw) = -((shuffleParitySign w : ℤ) : ℂ) := fun w hw ↦ by
    rw [(endoscopicLefschetzSpectralEval_character_identity d 0 0).1 w hw,
      show kottwitzSignDefinite (1 + 1) = -1 from kottwitzSignDefinite_two, kottwitzRescale_neg_one]
  refine ⟨shufflePermFinset_one_one.2.1, hs0, hs1,
    by rw [(endoscopicWeight_coord_alt d 1 hw₀).1 0]; change d.1 0 + (1 + 0 - 0) = _; simp [d],
    by rw [(endoscopicWeight_coord_alt d 1 hw₀).2 0]; change d.1 1 + (1 + 0 - 1) = _; simp [d],
    by rw [(endoscopicWeight_coord_alt d _ hw₁).1 0]; change d.1 1 + (1 + 0 - 1) = _; simp [d],
    by rw [(endoscopicWeight_coord_alt d _ hw₁).2 0]; change d.1 0 + (1 + 0 - 0) = _; simp [d],
    by rw [hev _ hw₀, hs0]; norm_num, by rw [hev _ hw₁, hs1]; norm_num,
    by rw [(gradedLefschetzNumber_extPowerDiagEndo _).2]; norm_num⟩
/-- **Low-Rank Rogawski Endoscopic Decomposition ($n = 3$, $\mathrm{U}(3) \to \mathrm{U}(2) \times
\mathrm{U}(1)$)**: the `3` shuffles $w_0 = 1, w_1 = (1\ 2), w_2 = (0\ 1)(1\ 2)$ carry signs
$+1, -1, +1$, produce split weights $((k_0 + 1, k_1 + 1), (k_2))$, $((k_0 + 1, k_2), (k_1 + 1))$,
$((k_1, k_2), (k_0 + 2))$, and yield endoscopic Lefschetz traces $+1, -1, +1$. -/
theorem archLefschetz_lowRank_u3_rogawski_decomposition (d : TauCeti.DominantWeight (2 + 1)) :
    let hw₀ : IsShufflePerm 2 1 (1 : Equiv.Perm (Fin (2 + 1))) := isShufflePerm_one 2 1
    let hw₁ : IsShufflePerm 2 1 (Equiv.swap 1 2) :=
      (mem_shufflePermFinset _).mp (by rw [shufflePermFinset_two_one.1]; simp)
    let hw₂ : IsShufflePerm 2 1 (Equiv.swap 0 1 * Equiv.swap 1 2) :=
      (mem_shufflePermFinset _).mp (by rw [shufflePermFinset_two_one.1]; simp)
    (shufflePermFinset 2 1).card = 3 ∧ shuffleParitySign (1 : Equiv.Perm (Fin 3)) = 1 ∧
      shuffleParitySign (Equiv.swap (1 : Fin 3) 2) = -1 ∧
      shuffleParitySign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 ∧
      ((endoscopicWeightLeft d 1 hw₀).1 0 = d.1 0 + 1 ∧
        (endoscopicWeightLeft d 1 hw₀).1 1 = d.1 1 + 1 ∧
        (endoscopicWeightRight d 1 hw₀).1 0 = d.1 2) ∧
      ((endoscopicWeightLeft d _ hw₁).1 0 = d.1 0 + 1 ∧ (endoscopicWeightLeft d _ hw₁).1 1 = d.1 2 ∧
        (endoscopicWeightRight d _ hw₁).1 0 = d.1 1 + 1) ∧
      ((endoscopicWeightLeft d _ hw₂).1 0 = d.1 1 ∧ (endoscopicWeightLeft d _ hw₂).1 1 = d.1 2 ∧
        (endoscopicWeightRight d _ hw₂).1 0 = d.1 0 + 2) ∧
      endoscopicLefschetzSpectralEval d (endoscopicWeightLeft d 1 hw₀)
        (endoscopicWeightRight d 1 hw₀) = 1 ∧
      endoscopicLefschetzSpectralEval d (endoscopicWeightLeft d _ hw₁)
        (endoscopicWeightRight d _ hw₁) = -1 ∧
      endoscopicLefschetzSpectralEval d (endoscopicWeightLeft d _ hw₂)
        (endoscopicWeightRight d _ hw₂) = 1 := by
  intro hw₀ hw₁ hw₂
  have hs := shufflePermFinset_two_one.2.2
  have hs0 : shuffleParitySign (1 : Equiv.Perm (Fin 3)) = 1 :=
    (shuffleParitySign_eq_perm_sign _).trans hs.1
  have hs1 : shuffleParitySign (Equiv.swap (1 : Fin 3) 2) = -1 :=
    (shuffleParitySign_eq_perm_sign _).trans hs.2.1
  have hs2 : shuffleParitySign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 :=
    (shuffleParitySign_eq_perm_sign _).trans hs.2.2
  have hev : ∀ (w : Equiv.Perm (Fin (2 + 1))) (hw : IsShufflePerm 2 1 w),
      endoscopicLefschetzSpectralEval d (endoscopicWeightLeft d w hw)
        (endoscopicWeightRight d w hw) = ((shuffleParitySign w : ℤ) : ℂ) := fun w hw ↦ by
    rw [(endoscopicLefschetzSpectralEval_character_identity d 0 0).1 w hw,
      show kottwitzSignDefinite (2 + 1) = 1 from kottwitzSignDefinite_three, kottwitzRescale_one]
  refine ⟨shufflePermFinset_two_one.2.1, hs0, hs1, hs2,
    ⟨by rw [(endoscopicWeight_coord_alt d 1 hw₀).1 0]; change d.1 0 + (1 + 0 - 0) = _; omega,
     by rw [(endoscopicWeight_coord_alt d 1 hw₀).1 1]; change d.1 1 + (1 + 1 - 1) = _; omega,
     by rw [(endoscopicWeight_coord_alt d 1 hw₀).2 0]; change d.1 2 + (2 + 0 - 2) = _; omega⟩,
    ⟨by rw [(endoscopicWeight_coord_alt d _ hw₁).1 0]; change d.1 0 + (1 + 0 - 0) = _; omega,
     by rw [(endoscopicWeight_coord_alt d _ hw₁).1 1]; change d.1 2 + (1 + 1 - 2) = _; omega,
     by rw [(endoscopicWeight_coord_alt d _ hw₁).2 0]; change d.1 1 + (2 + 0 - 1) = _; omega⟩,
    ⟨by rw [(endoscopicWeight_coord_alt d _ hw₂).1 0]; change d.1 1 + (1 + 0 - 1) = _; omega,
     by rw [(endoscopicWeight_coord_alt d _ hw₂).1 1]; change d.1 2 + (1 + 1 - 2) = _; omega,
     by rw [(endoscopicWeight_coord_alt d _ hw₂).2 0]; change d.1 0 + (2 + 0 - 0) = _; omega⟩,
    by rw [hev _ hw₀, hs0]; norm_num, by rw [hev _ hw₁, hs1]; norm_num,
    by rw [hev _ hw₂, hs2]; norm_num⟩
/-- **Global Archimedean Kottwitz Sign Matching Across $[E^+ : \mathbb{Q}] = d$ Places**:
for $n = 1, 3, 4$ the product over $d$ real places is $+1$; for $n = 2$ it equals $(-1)^d$. -/
theorem archLefschetz_global_kottwitz_degree_matching (d : ℕ) :
    (∏ _v : Fin d, kottwitzSignDefinite 1) = 1 ∧
      (∏ _v : Fin d, kottwitzSignDefinite 2) = (-1 : ℤˣ) ^ d ∧
      (∏ _v : Fin d, kottwitzSignDefinite 3) = 1 ∧ (∏ _v : Fin d, kottwitzSignDefinite 4) = 1 ∧
      (∏ _v : Fin 1, twistedArchTrace (definiteBaseChangeLefschetz 2 (0 : TauCeti.DominantWeight 2))
        (twistedBaseChangeChar (0 : TauCeti.DominantWeight 2))) = -1 ∧
      (∏ _v : Fin 2, twistedArchTrace (definiteBaseChangeLefschetz 2 (0 : TauCeti.DominantWeight 2))
        (twistedBaseChangeChar (0 : TauCeti.DominantWeight 2))) = 1 := by
  have h1 := globalArchLefschetzTransfer_factorization_and_automorphic (V := Fin 1) (n := 2)
    (∅ : Finset ℕ) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0)
  have h2 := globalArchLefschetzTransfer_factorization_and_automorphic (V := Fin 2) (n := 2)
    (∅ : Finset ℕ) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0)
  refine ⟨by simp [kottwitzSignDefinite_one], by simp [kottwitzSignDefinite_two],
    by simp [kottwitzSignDefinite_three], by simp,
    by simpa [h1.2.2.2.1, kottwitzRescale_neg_one] using h1.2.1,
    by simpa using h2.2.2.2.2 (Or.inr (Or.inr dvd_rfl))⟩
/-- **Sharpness Counterexample 1 (Non-Regular / Singular Weight Breaks Lefschetz Transfer)**:
a singular infinitesimal character $\nu = (0, 0)$ yields zero twisted Lefschetz trace, and the
non-antitone weight $(0, 1)$ causes a doubled Harish-Chandra collision (`¬ Injective`). -/
theorem sharpness_nonRegularWeight_breaks_lefschetz :
    let ν : Fin 2 → ℤ := ![0, 0]
    let a : (ℚ →+* ℂ) → Fin 2 → ℤ := fun _ ↦ ![0, 1]
    ¬ Function.Injective ν ∧ (∀ θ : Fin 2 → ℝ, compactWeylNumerator ν θ = 0) ∧
      twistedArchTrace (definiteBaseChangeLefschetz 2 0) (fun _ _ ↦ 0) = 0 ∧
      twistedArchTrace (definiteBaseChangeLefschetz 2 0) (twistedBaseChangeChar 0) = -1 ∧
      ¬ Function.Injective (harishChandraDoubledParam a (algebraMap ℚ ℂ)) := by
  intro ν a
  have hni : ¬ Function.Injective ν := fun h ↦ Fin.zero_ne_one (h rfl)
  have hnum : ∀ θ : Fin 2 → ℝ, compactWeylNumerator ν θ = 0 :=
    fun θ ↦ compactWeylNumerator_eq_zero_of_not_injective hni θ
  refine ⟨hni, hnum,
    (twistedArchTrace_clozelDelormeLefschetz_nonTempered_vanish 0 (kottwitzSignDefinite 2)).1 hni
      (fun θ₁ θ₂ ↦ by rw [zero_mul, hnum]),
    by rw [(definiteBaseChangeLefschetz_stable_and_innerForm_match (p := 2) (q := 0) ∅
         (fun _ ↦ 0) 0 0).1, compactSpectralTrace_compactMatrixPseudocoeff, ite_eq_left rfl,
         kottwitzSignDefinite_two, kottwitzRescale_neg_one],
    fun hinj ↦ Fin.zero_ne_one (hinj (by
      have h0 : harishChandraDoubledParam a (algebraMap ℚ ℂ) 0 = 1 := by
        rw [← two_mul_add_compactWeylShift_sub_eq_harishChandraDoubledParam,
          compactWeylShift_eq_alt]; norm_num [a]
      have h1 : harishChandraDoubledParam a (algebraMap ℚ ℂ) 1 = 1 := by
        rw [← two_mul_add_compactWeylShift_sub_eq_harishChandraDoubledParam,
          compactWeylShift_eq_alt]; norm_num [a]
      exact h0.trans h1.symm))⟩
/-- **Sharpness Counterexample 2 (Dropped Shuffle Signs Break Endoscopic Lefschetz Transfer)**:
dropping $(-1)^{\ell(w)}$ in $\mathrm{U}(2) \to \mathrm{U}(1) \times \mathrm{U}(1)$ for $d = 0$
at $(\alpha_1, \alpha_2) = (0, 0)$ and $(\beta_1, \beta_2) = (\pi, 0)$ yields $0 \neq -2$. -/
theorem sharpness_droppedShuffleSign_breaks_endoscopicLefschetz :
    let d : TauCeti.DominantWeight (1 + 1) := 0
    let unsignedTransfer : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℂ :=
      fun α₁ α₂ β₁ β₂ ↦ kottwitzRescale (endoscopicDefiniteSignRatio 1 1)
        (∑ w ∈ (shufflePermFinset 1 1).attach,
          definiteBaseChangeLefschetz 1 (endoscopicWeightLeft d w.1
            ((mem_shufflePermFinset w.1).mp w.2)) α₁ α₂ * definiteBaseChangeLefschetz 1
            (endoscopicWeightRight d w.1 ((mem_shufflePermFinset w.1).mp w.2)) β₁ β₂)
    unsignedTransfer (fun _ ↦ 0) 0 (fun _ ↦ Real.pi) 0 = 0 ∧
      endoscopicLefschetzTransfer d (fun _ ↦ 0) 0 (fun _ ↦ Real.pi) 0 = -2 ∧
      unsignedTransfer (fun _ ↦ 0) 0 (fun _ ↦ Real.pi) 0 ≠
        endoscopicLefschetzTransfer d (fun _ ↦ 0) 0 (fun _ ↦ Real.pi) 0 := by
  intro d unsignedTransfer
  let w₀ : {w // w ∈ shufflePermFinset 1 1} := ⟨1, (mem_shufflePermFinset 1).mpr
    (isShufflePerm_one 1 1)⟩
  let w₁ : {w // w ∈ shufflePermFinset 1 1} := ⟨Equiv.swap 0 1,
    by rw [shufflePermFinset_one_one.1]; simp⟩
  have huns : unsignedTransfer (fun _ ↦ 0) 0 (fun _ ↦ Real.pi) 0 = 0 := by
    have hne : w₀ ≠ w₁ := fun h ↦ Fin.zero_ne_one (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0)
      (congrArg Subtype.val h))
    have hatt : (shufflePermFinset 1 1).attach = {w₀, w₁} := by
      ext ⟨w, hw⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, true_iff, w₀, w₁]
      have hw' := hw; rw [shufflePermFinset_one_one.1] at hw'
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw'
    have hev : ∀ (u : TauCeti.DominantWeight 1) (α β : Fin 1 → ℝ),
        definiteBaseChangeLefschetz 1 u α β =
          Complex.exp (Complex.I * (-(u.1 0) : ℂ) * ((α 0 - β 0 : ℝ) : ℂ)) := fun u α β ↦ by
      have hu : u = ⟨fun _ ↦ u.1 0, antitone_const⟩ :=
        Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      conv_lhs => rw [hu]
      exact (archLefschetz_lowRank_n1_realization (u.1 0) 0 0 α β).2.2.1
    dsimp only [unsignedTransfer]; rw [hatt, Finset.sum_pair hne, kottwitzRescale_eq_mul_alt,
      hev, hev, hev, hev, show (endoscopicWeightLeft d w₀.1 _).1 0 = 1 by
        rw [(endoscopicWeight_coord_alt d w₀.1 _).1 0]; change d.1 0 + (1 + 0 - 0) = 1; simp [d],
      show (endoscopicWeightRight d w₀.1 _).1 0 = 0 by
        rw [(endoscopicWeight_coord_alt d w₀.1 _).2 0]; change d.1 1 + (1 + 0 - 1) = 0; simp [d],
      show (endoscopicWeightLeft d w₁.1 _).1 0 = 0 by
        rw [(endoscopicWeight_coord_alt d w₁.1 _).1 0]; change d.1 1 + (1 + 0 - 1) = 0; simp [d],
      show (endoscopicWeightRight d w₁.1 _).1 0 = 1 by
        rw [(endoscopicWeight_coord_alt d w₁.1 _).2 0]; change d.1 0 + (1 + 0 - 0) = 1; simp [d]]
    simp [show Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 by
      rw [mul_comm, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num]
  have hsgn : endoscopicLefschetzTransfer d (fun _ ↦ 0) 0 (fun _ ↦ Real.pi) 0 = -2 := by
    rw [(endoscopicLefschetzTransfer_eq_crossVandermonde_and_pseudocoeff d _ _ _ _).1,
      show kottwitzSignDefinite (1 + 1) = -1 from kottwitzSignDefinite_two, kottwitzRescale_neg_one,
      twistedEndoscopicTransfer_eq_endoscopicCharacterTransfer, sub_zero, sub_zero,
      (endoscopicCharacterTransfer_one_one d _ _).1]
    simp only [d, TauCeti.DominantWeight.zero_apply, zero_add, Int.cast_one, Int.cast_zero,
      Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one]
    rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
    norm_num
  exact ⟨huns, hsgn, by rw [huns, hsgn]; norm_num⟩
/-- **Sharpness Counterexample 3 (Twisting Essential & Wrong Kottwitz Sign Failure)**:
for $n = 2$, untwisted exterior Lefschetz vanishes while twisted gives $2$ and $e(\mathrm{U}(2))
\neq 1$; for $n = 3$, substituting $(-1)^{3(3-1)/2} = -1$ disagrees with $e(\mathrm{U}(3)) = +1$. -/
theorem sharpness_twisting_and_kottwitzSign_essential :
    gradedLefschetzNumber 1 (extPowerSpace ℂ 1) (extPowerDiagEndo (fun _ : Fin 1 ↦ (1 : ℂ))) = 0 ∧
      gradedLefschetzNumber 1 (extPowerSpace ℂ 1) (extPowerDiagEndo (fun _ : Fin 1 ↦ (-1 : ℂ))) =
        2 ∧ kottwitzSignDefinite 2 ≠ 1 ∧
      kottwitzSignDefinite 3 ≠ (-1 : ℤˣ) ^ (3 * (3 - 1) / 2) := by
  have hc := glArchCohomologyLefschetz_collapse 2 0 1
  have h3 := (kottwitzSignDefinite_longWeylSign_parity 3).2.2
  refine ⟨by simpa using hc.1, by rw [(gradedLefschetzNumber_extPowerDiagEndo _).2]; norm_num,
    fun h ↦ by
      rw [kottwitzSignDefinite_two] at h; exact absurd (congrArg Units.val h) (by norm_num),
    fun h ↦ h3.mp h (by norm_num)⟩
end LowRankRealizationsAndSharpness
end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
