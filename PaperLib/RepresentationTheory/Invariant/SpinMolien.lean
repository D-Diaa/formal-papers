module

public import PaperLib.Algebra.Polynomial.ReciprocalSeries
public import PaperLib.RepresentationTheory.SymmetricAlgebra.FakeDegree
public import Mathlib.Algebra.Group.Conj

import PaperLib.RepresentationTheory.Rep.CoinvariantSplitting
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.SymmetricAlgebra.HilbertSeries
import TauCeti.LinearAlgebra.SymmetricAlgebra.Trace
import TauCeti.RepresentationTheory.SymmetricAlgebra.Coinvariant.HilbertSeries
import TauCeti.RepresentationTheory.SymmetricAlgebra.RegularRepresentation

/-!
# Spin Fake-Degree Polynomials, Spin Molien's Formula, and Uniform Palindromicity

For a finite group $G$ acting linearly on finite-dimensional $K$-vector spaces $V$, $B$, and $W$
via representations $\rho$, $\beta$, and $\sigma$, this module develops the graded multiplicities
of $\sigma$ inside the twisted symmetric algebra $B \otimes_K \mathrm{Sym}_K(V)$ and the twisted
coinvariant algebra $B \otimes_K \mathrm{Coinv}_K(\rho)$:

* the **spin fake-degree polynomial**
  $P_{\rho,\beta,\sigma}(t) = \sum_j \dim_K \mathrm{Hom}_G(\sigma, B \otimes_K
  \mathrm{Coinv}_{K,j}(\rho))\, t^j \in \mathbb{N}[t]$,
* the **spin Molien series**
  $H_{\rho,\beta,\sigma}(t) = \sum_{j \ge 0} \dim_K \mathrm{Hom}_G(\sigma, B \otimes_K
  \mathrm{Sym}_K^j(V))\, t^j \in \mathbb{N}[\![t]\!]$.

By tensor–Hom adjunction $\mathrm{Hom}_G(\sigma, \beta \otimes \tau) \simeq_K
\mathrm{Hom}_G(\beta^* \otimes \sigma, \tau)$, the spin fake-degree polynomial coincides with the
ordinary Lusztig–Stanley fake-degree polynomial of $\beta^* \otimes \sigma$. When $|G|$ is
invertible in $K$, character orthogonality and the graded trace formula yield the spin Molien
formula in group-sum form, the factorization $P_{\rho,\beta,\sigma}^K(t) =
H_{\rho,\beta,\sigma}^K(t) \prod_{i=1}^n (1 - t^{d_i})$ for any weakly regular homogeneous
invariant generating sequence of positive degrees $d_1, \dots, d_n$, and the conjugacy-class
reduction for double covers $1 \to \{1, z\} \to G \xrightarrow{\theta} H \to 1$ on which $\sigma$
and $\beta$ both change sign under $z$.

Clearing denominators in $K[t]$ and applying polynomial reflection yields a purely algebraic
**uniform palindromicity theorem** valid in every rank (even or odd): whenever every active element
$g \in G$ (meaning $\chi_\sigma(g^{-1})\chi_\beta(g) \ne 0$) is even ($\det \rho(g) = 1$) and
has inverse-invariant characteristic polynomial ($\mathrm{charpoly}(\rho(g^{-1})) =
\mathrm{charpoly}(\rho(g))$), the spin fake-degree polynomial $P_{\rho,\beta,\sigma}(t)$ is
palindromic at formal degree $N = \sum_{i=1}^n (d_i - 1)$.

## Main declarations

* `PaperLib.Polynomial.isReciprocalAt_of_map_injective`,
  `PaperLib.Polynomial.isReciprocalAt_of_mul_reverse_charpoly_sum`: standalone denominator-clearing
  palindromicity criterion over $K[t]$ and $K[\![t]\!]$.
* `PaperLib.LinearEquiv.reflect_charpoly_reverse_of_det_eq_one`,
  `PaperLib.Representation.reflect_charpoly_reverse_of_det_eq_one`: reflection symmetry
  $\mathrm{reflect}_n(\det(1 - t T)) = (-1)^n \det(1 - t T)$ for automorphisms of determinant $1$
  with inverse-invariant characteristic polynomial.
* `PaperLib.Representation.intertwiningMapTprodEquivDualTprod`: $K$-linear tensor–Hom adjunction
  $\mathrm{Hom}_G(\sigma, \beta \otimes \tau) \simeq_K \mathrm{Hom}_G(\beta^* \otimes \sigma,
  \tau)$ for finite-dimensional $\beta$.
* `PaperLib.Representation.spinFakeDegreePoly`, `PaperLib.Representation.spinMolienSeries`: spin
  fake-degree polynomials and spin Molien series with `_def`, `@[simp, grind =]` coefficient lemmas,
  degree bounds, and reduction
  `PaperLib.Representation.spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod`.
* `PaperLib.Representation.map_spinMolienSeries_eq_sum_inv_reverse_charpoly`,
  `PaperLib.Representation.map_spinFakeDegreePoly_eq_sum_character`,
  `PaperLib.Representation.coe_map_spinFakeDegreePoly_eq_sum_inv_reverse_charpoly_mul_prod`,
  `PaperLib.Representation.coe_map_spinFakeDegreePoly_eq_spinMolienSeries_mul_prod`,
  `PaperLib.Representation.map_spinMolienSeries_eq_sum_conjClasses`,
  `PaperLib.Representation.coe_map_spinFakeDegreePoly_eq_sum_conjClasses`: spin Molien formulas in
  group-sum and double-cover conjugacy-class forms.
* `PaperLib.Representation.isReciprocalAt_map_spinFakeDegreePoly`,
  `PaperLib.Representation.isReciprocalAt_spinFakeDegreePoly`: uniform palindromicity of spin fake
  degrees.
* `PaperLib.Representation.intertwiningMapLeftRegularEquivDual`,
  `PaperLib.Representation.finrank_intertwiningMap_leftRegular`,
  `PaperLib.Representation.eval_one_spinFakeDegreePoly_eq_mul_finrank`,
  `PaperLib.Representation.eval_one_spinFakeDegreePoly_comp_doubleCover`, and
  `eval_one_spinFakeDegreePoly_eq_finrank_intertwiningMap_coinvariantAlgebra` (under
  `PaperLib.Representation`): Hilbert sum rules at $t = 1$.
* Concrete $C_2$ and odd/even-rank palindromicity witnesses and a $\det = -1$ sharpness
  counterexample over $\mathbb{Q}$.
-/

public section

open TauCeti.SymmetricAlgebra TauCeti.GradedAlgebra
open scoped DirectSum MonoidAlgebra Polynomial TensorProduct

/-! ### Algebraic Reflection and Palindromicity Criteria -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Fixed-degree reciprocity descends along any injective ring homomorphism `φ : R →+* S`. -/
theorem isReciprocalAt_of_map_injective {R S : Type*} [Semiring R] [Semiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) {f : R[X]} {d : ℕ}
    (hf : (f.map φ).IsReciprocalAt d) : f.IsReciprocalAt d := by
  refine ⟨?_, fun k hk ↦ hφ (by simpa [coeff_map] using hf.coeff_sub hk)⟩
  have hdeg := hf.natDegree_le; rwa [natDegree_map_eq_of_injective hφ] at hdeg

private lemma reflect_smul {R : Type*} [CommRing R] (N : ℕ) (r : R) (p : R[X]) :
    (r • p).reflect N = r • p.reflect N := by
  rw [smul_eq_C_mul, smul_eq_C_mul, reflect_C_mul]

private lemma reflect_sum {R ι : Type*} [CommRing R] (N : ℕ) (s : Finset ι) (F : ι → R[X]) :
    (∑ i ∈ s, F i).reflect N = ∑ i ∈ s, (F i).reflect N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

private lemma reflect_one_sub_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) :
    (1 - X ^ k : R[X]).reflect k = (-1 : R) • (1 - X ^ k : R[X]) := by
  rw [neg_one_smul]; ext j
  rw [coeff_reflect, coeff_neg, coeff_sub, coeff_sub, coeff_one, coeff_one, coeff_X_pow,
    coeff_X_pow]
  by_cases hj : j ≤ k
  · rw [revAt_le hj]
    by_cases hj0 : j = 0
    · subst hj0; simp [hk.ne, hk.ne']
    · by_cases hjk : j = k
      · subst hjk; simp [hk.ne, hk.ne']
      · simp [hj0, hjk, show k - j ≠ 0 by omega, show k - j ≠ k by omega]
  · rw [revAt_eq_self_of_lt (not_le.mp hj)]
    simp [show j ≠ 0 by omega, show j ≠ k by omega]

private lemma natDegree_and_reflect_prod_one_sub_X_pow {R ι : Type*} [CommRing R]
    (s : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ s, 0 < d i) :
    (∏ i ∈ s, (1 - X ^ d i : R[X])).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, (1 - X ^ d i : R[X])).reflect (∑ i ∈ s, d i) =
        (-1 : R) ^ s.card • ∏ i ∈ s, (1 - X ^ d i : R[X]) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hdeg_s, href_s⟩ := ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have hdeg_a : (1 - X ^ d a : R[X]).natDegree ≤ d a :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_X_pow_le (d a)))
    have href_a := reflect_one_sub_X_pow (R := R) (hd a (Finset.mem_insert_self a s))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact ⟨natDegree_mul_le.trans (add_le_add hdeg_a hdeg_s), by
      rw [reflect_mul _ _ hdeg_a hdeg_s, href_a, href_s, smul_mul_smul_comm, pow_succ']⟩

private lemma natDegree_and_reflect_prod_of_reflect {R α : Type*} [CommRing R]
    (s : Finset α) (n : ℕ) (f : α → R[X])
    (hdeg : ∀ a ∈ s, (f a).natDegree ≤ n)
    (href : ∀ a ∈ s, (f a).reflect n = (-1 : R) ^ n • f a) :
    (∏ a ∈ s, f a).natDegree ≤ s.card * n ∧
      (∏ a ∈ s, f a).reflect (s.card * n) = ((-1 : R) ^ n) ^ s.card • ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hdeg_s, href_s⟩ := ih (fun b hb ↦ hdeg b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ href b (Finset.mem_insert_of_mem hb))
    have hdeg_a := hdeg a (Finset.mem_insert_self a s)
    have href_a := href a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      show (s.card + 1) * n = n + s.card * n by ring]
    exact ⟨natDegree_mul_le.trans (add_le_add hdeg_a hdeg_s), by
      rw [reflect_mul _ _ hdeg_a hdeg_s, href_a, href_s, smul_mul_smul_comm, pow_succ']⟩

/-- **Denominator-clearing palindromicity theorem.** Over a field `K`, suppose `P : K[X]` has
`P.natDegree ≤ N` where `N = ∑ i : Fin n, (d i - 1)` for positive degrees `d : Fin n → ℕ`, and
satisfies in `PowerSeries K`
`(P : PowerSeries K) = (∑ a ∈ s, c a • (f a : PowerSeries K)⁻¹) * ∏ i, (1 - X ^ d i)`
where every active denominator `f a` (`a ∈ s`) has `natDegree ≤ n`, nonzero constant term, and
reflection symmetry `(f a).reflect n = (-1) ^ n • f a`. Then `P` is reciprocal at formal degree `N`,
in both even and odd rank `n`. -/
theorem isReciprocalAt_of_mul_reverse_charpoly_sum {K α : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (s : Finset α) (c : α → K) (f : α → K[X])
    (hdeg : ∀ a ∈ s, (f a).natDegree ≤ n)
    (h0 : ∀ a ∈ s, (f a).coeff 0 ≠ 0)
    (href : ∀ a ∈ s, (f a).reflect n = (-1 : K) ^ n • f a)
    {P : K[X]} (hPdeg : P.natDegree ≤ ∑ i, (d i - 1))
    (hP : (P : PowerSeries K) =
      (∑ a ∈ s, c a • (f a : PowerSeries K)⁻¹) * ∏ i : Fin n, (1 - PowerSeries.X ^ d i)) :
    P.IsReciprocalAt (∑ i, (d i - 1)) := by
  classical
  set N := ∑ i : Fin n, (d i - 1)
  set R : K[X] := ∏ i : Fin n, (1 - X ^ d i)
  set D : K[X] := ∏ a ∈ s, f a
  have hsum_d : ∑ i : Fin n, d i = N + n := by
    calc ∑ i : Fin n, d i
        = ∑ i : Fin n, ((d i - 1) + 1) := Finset.sum_congr rfl fun i _ ↦ by have := hd i; omega
      _ = (∑ i : Fin n, (d i - 1)) + ∑ _i : Fin n, 1 := Finset.sum_add_distrib
      _ = N + n := by simp [N]
  have hR_ps : (R : PowerSeries K) = ∏ i : Fin n, (1 - PowerSeries.X ^ d i) := by
    rw [← coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
  have hD_ps : (D : PowerSeries K) = ∏ a ∈ s, (f a : PowerSeries K) := by
    simp only [D, ← coeToPowerSeries.ringHom_apply, map_prod]
  have hpoly : P * D = ∑ a ∈ s, c a • (R * ∏ b ∈ s.erase a, f b) := by
    apply coe_injective K
    have hmul : (P : PowerSeries K) * (D : PowerSeries K) =
        ((∑ a ∈ s, c a • (f a : PowerSeries K)⁻¹) * (D : PowerSeries K)) * (R : PowerSeries K) := by
      rw [hP, ← hR_ps]; ring
    have hclear : (∑ a ∈ s, c a • (f a : PowerSeries K)⁻¹) * (D : PowerSeries K) =
        ∑ a ∈ s, c a • ∏ b ∈ s.erase a, (f b : PowerSeries K) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [smul_mul_assoc, hD_ps, ← Finset.mul_prod_erase s (fun b ↦ (f b : PowerSeries K)) ha,
        ← mul_assoc]
      have hc0 : PowerSeries.constantCoeff (f a : PowerSeries K) ≠ 0 := by
        simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0 a ha
      rw [PowerSeries.inv_mul_cancel _ hc0, one_mul]
    rw [← coeToPowerSeries.ringHom_apply, map_mul, coeToPowerSeries.ringHom_apply,
      coeToPowerSeries.ringHom_apply, hmul, hclear, Finset.sum_mul]
    let ιPS : K[X] →ₐ[K] PowerSeries K := coeToPowerSeries.algHom K
    change _ = ιPS (∑ a ∈ s, c a • (R * ∏ b ∈ s.erase a, f b))
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, map_mul, smul_mul_assoc, mul_comm (ιPS R)]
    have hEa : ιPS (∏ b ∈ s.erase a, f b) = ∏ b ∈ s.erase a, (f b : PowerSeries K) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp [ιPS, coeToPowerSeries.algHom_apply]
    rw [hEa]
    simp [ιPS, coeToPowerSeries.algHom_apply]
  obtain ⟨hRdeg, hRref⟩ := natDegree_and_reflect_prod_one_sub_X_pow (R := K) Finset.univ d
    fun i _ ↦ hd i
  rw [hsum_d] at hRdeg hRref
  rw [Finset.card_univ, Fintype.card_fin] at hRref
  obtain ⟨hDdeg, hDref⟩ := natDegree_and_reflect_prod_of_reflect s n f hdeg href
  have hLHS : (P * D).reflect (N + s.card * n) = ((-1 : K) ^ n) ^ s.card • (P.reflect N * D) := by
    rw [reflect_mul P D hPdeg hDdeg, hDref, mul_smul_comm]
  have hRHS : (∑ a ∈ s, c a • (R * ∏ b ∈ s.erase a, f b)).reflect (N + s.card * n) =
      ((-1 : K) ^ n) ^ s.card • (∑ a ∈ s, c a • (R * ∏ b ∈ s.erase a, f b)) := by
    rw [reflect_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [reflect_smul, smul_comm]; congr 1
    obtain ⟨hEdeg, hEref⟩ := natDegree_and_reflect_prod_of_reflect (s.erase a) n f
      (fun b hb ↦ hdeg b (Finset.mem_of_mem_erase hb))
      (fun b hb ↦ href b (Finset.mem_of_mem_erase hb))
    have hcard_pos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨a, ha⟩
    have hcard_erase : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
    have hdeg_eq : N + s.card * n = (N + n) + (s.erase a).card * n := by
      rw [hcard_erase]
      have hsc : s.card = (s.card - 1) + 1 := by omega
      calc N + s.card * n = N + ((s.card - 1) + 1) * n := by rw [← hsc]
        _ = (N + n) + (s.card - 1) * n := by ring
    rw [hdeg_eq, reflect_mul R _ hRdeg hEdeg, hRref, hEref, smul_mul_smul_comm, hcard_erase,
      ← pow_succ', show s.card - 1 + 1 = s.card by omega]
  have hsign : ((-1 : K) ^ n) ^ s.card ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha hfa ↦
    h0 a ha (by rw [hfa, coeff_zero])
  have heq : ((-1 : K) ^ n) ^ s.card • (P.reflect N * D) =
      ((-1 : K) ^ n) ^ s.card • (P * D) := by
    rw [← hLHS, hpoly, hRHS, ← hpoly]
  exact isReciprocalAt_iff_reflect.mpr
    ⟨hPdeg, mul_right_cancel₀ hDne ((smul_right_injective K[X] hsign) heq)⟩

end PaperLib.Polynomial

namespace PaperLib.LinearEquiv

open _root_.LinearEquiv

/-- For an automorphism `T : V ≃ₗ[R] V` of a finite free `R`-module with `det T = 1` and
`T⁻¹.charpoly = T.charpoly`, the reversed characteristic polynomial `det(1 - X T)` satisfies
`T.charpoly.reverse.reflect (finrank R V) = (-1) ^ finrank R V • T.charpoly.reverse`. -/
theorem reflect_charpoly_reverse_of_det_eq_one
    {R V : Type*} [CommRing R] [StrongRankCondition R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (T : V ≃ₗ[R] V) (hdet : LinearMap.det T.toLinearMap = 1)
    (hinv : T.symm.toLinearMap.charpoly = T.toLinearMap.charpoly) :
    T.toLinearMap.charpoly.reverse.reflect (Module.finrank R V) =
      (-1 : R) ^ Module.finrank R V • T.toLinearMap.charpoly.reverse := by
  classical
  let b := Module.Free.chooseBasis R V
  let A := LinearMap.toMatrix b b T.toLinearMap
  let B := LinearMap.toMatrix b b T.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix_comp]; convert LinearMap.toMatrix_id (v₁ := b)
    ext x; simp
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix_comp]; convert LinearMap.toMatrix_id (v₁ := b)
    ext x; simp
  have hAcp : A.charpoly = T.toLinearMap.charpoly := LinearMap.charpoly_toMatrix T.toLinearMap b
  have hcp_inv := Matrix.charpoly_inv A ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  rw [Matrix.inv_eq_right_inv hAB, LinearMap.charpoly_toMatrix T.symm.toLinearMap b, hinv,
    ← hAcp, LinearMap.det_toMatrix b T.toLinearMap, hdet, Ring.inverse_one, map_one, mul_one,
    ← Matrix.reverse_charpoly, ← Module.finrank_eq_card_chooseBasisIndex, hAcp] at hcp_inv
  have hcp_eq : T.toLinearMap.charpoly =
      (-1 : R) ^ Module.finrank R V • T.toLinearMap.charpoly.reverse := by
    simpa [Polynomial.smul_eq_C_mul] using hcp_inv
  calc T.toLinearMap.charpoly.reverse.reflect (Module.finrank R V)
      = (T.toLinearMap.charpoly.reflect T.toLinearMap.charpoly.natDegree).reflect
          (Module.finrank R V) := rfl
    _ = T.toLinearMap.charpoly := by
        rw [LinearMap.charpoly_natDegree, Polynomial.reflect_reflect]
    _ = (-1 : R) ^ Module.finrank R V • T.toLinearMap.charpoly.reverse := hcp_eq

end PaperLib.LinearEquiv

/-! ### Spin Fake-Degree Polynomials and Spin Molien Series -/

namespace PaperLib.Representation

open _root_.Representation

section TensorHomAdjunction

variable {K G V B W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup W] [Module K W]

omit [FiniteDimensional K B] in
private lemma sum_dualBasis_smul_self (b : Module.Basis (Fin (Module.finrank K B)) K B) (x : B) :
    ∑ i, b.dualBasis i x • b i = x := by
  simp_rw [b.dualBasis_apply]; exact b.sum_repr x

omit [FiniteDimensional K B] in
private lemma dualBasis_tprod_invariance (β : Representation K G B)
    (b : Module.Basis (Fin (Module.finrank K B)) K B) (g : G) (j : Fin (Module.finrank K B)) :
    ∑ i, b.repr (β g (b i)) j • β.dual g (b.dualBasis i) = b.dualBasis j := by
  apply b.ext; intro k
  rw [LinearMap.sum_apply]
  have hterm : ∀ i, (b.repr (β g (b i)) j • β.dual g (b.dualBasis i)) (b k) =
      b.dualBasis j (b.dualBasis i (β g⁻¹ (b k)) • β g (b i)) := fun i ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul, dual_apply, Module.Dual.transpose_apply,
      LinearMap.comp_apply, map_smul, smul_eq_mul, b.dualBasis_apply, b.dualBasis_apply, mul_comm]
  simp_rw [hterm, ← map_sum, ← map_smul, ← map_sum, sum_dualBasis_smul_self]
  have hgg : β g (β g⁻¹ (b k)) = b k := by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  rw [hgg]

private noncomputable def tprodToDualTprodMap
    (β : Representation K G B) (σ : Representation K G W) (τ : Representation K G V)
    (f : IntertwiningMap σ (β.tprod τ)) : IntertwiningMap (β.dual.tprod σ) τ :=
  (_root_.TensorProduct.lift
    { toFun := fun φ ↦
        (_root_.TensorProduct.lid K V).toLinearMap ∘ₗ LinearMap.rTensor V φ ∘ₗ f.toLinearMap
      map_add' := fun _ _ ↦ by ext w; simp [LinearMap.rTensor_add]
      map_smul' := fun _ _ ↦ by ext w; simp [LinearMap.rTensor_smul] }
    ).intertwiningMap_of_isIntertwiningMap (β.dual.tprod σ) τ fun g x ↦ by
      induction x using _root_.TensorProduct.inductionOn with
      | tmul φ w =>
        have hf := IntertwiningMap.isIntertwining σ (β.tprod τ) f g w
        change (_root_.TensorProduct.lid K V) (LinearMap.rTensor V (β.dual g φ) (f (σ g w))) =
          τ g ((_root_.TensorProduct.lid K V) (LinearMap.rTensor V φ (f w)))
        rw [hf]
        suffices h : (_root_.TensorProduct.lid K V).toLinearMap ∘ₗ
            LinearMap.rTensor V (β.dual g φ) ∘ₗ _root_.TensorProduct.map (β g) (τ g) =
            τ g ∘ₗ (_root_.TensorProduct.lid K V).toLinearMap ∘ₗ LinearMap.rTensor V φ from
          LinearMap.congr_fun h (f w)
        apply _root_.TensorProduct.ext'; intro b' v
        simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
          LinearEquiv.coe_coe, _root_.TensorProduct.lid_tmul, dual_apply,
          Module.Dual.transpose_apply]
        have hgg : β g⁻¹ (β g b') = b' := by
          rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
            map_one, one_apply_eq_self]
        rw [hgg, map_smul]
      | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable def dualTprodToTprodMap
    (β : Representation K G B) (σ : Representation K G W) (τ : Representation K G V)
    (h : IntertwiningMap (β.dual.tprod σ) τ) : IntertwiningMap σ (β.tprod τ) :=
  (∑ i, (_root_.TensorProduct.mk K B V (Module.finBasis K B i)) ∘ₗ h.toLinearMap ∘ₗ
    (_root_.TensorProduct.mk K (Module.Dual K B) W ((Module.finBasis K B).dualBasis i))
    ).intertwiningMap_of_isIntertwiningMap σ (β.tprod τ) fun g w ↦ by
      let b := Module.finBasis K B
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, _root_.TensorProduct.mk_apply,
        IntertwiningMap.toLinearMap_apply, map_sum, tprod_apply, _root_.TensorProduct.map_tmul]
      have hstep : ∀ i, β g (b i) ⊗ₜ[K] τ g (h (b.dualBasis i ⊗ₜ[K] w)) =
          ∑ j, b j ⊗ₜ[K] h ((b.repr (β g (b i)) j • β.dual g (b.dualBasis i)) ⊗ₜ[K] σ g w) :=
        fun i ↦ by
          have hh := (IntertwiningMap.isIntertwining (β.dual.tprod σ) τ h g
            (b.dualBasis i ⊗ₜ[K] w)).symm
          simp only [tprod_apply, _root_.TensorProduct.map_tmul] at hh
          rw [hh]; conv_lhs => rw [← b.sum_repr (β g (b i))]
          rw [_root_.TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [_root_.TensorProduct.smul_tmul, ← map_smul, ← _root_.TensorProduct.smul_tmul']
      rw [Finset.sum_congr rfl fun i _ ↦ hstep i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← _root_.TensorProduct.tmul_sum, ← map_sum, ← _root_.TensorProduct.sum_tmul,
        dualBasis_tprod_invariance β b g j]

/-- **Tensor–Hom adjunction for $G$-intertwining maps.** For a finite-dimensional representation
`β : Representation K G B`, there is a canonical $K$-linear isomorphism
$\mathrm{Hom}_G(\sigma, \beta \otimes \tau) \simeq_K \mathrm{Hom}_G(\beta^* \otimes \sigma,
\tau)$ for arbitrary representations `σ` and `τ`. -/
noncomputable def intertwiningMapTprodEquivDualTprod
    (β : Representation K G B) (σ : Representation K G W) (τ : Representation K G V) :
    IntertwiningMap σ (β.tprod τ) ≃ₗ[K] IntertwiningMap (β.dual.tprod σ) τ := by
  classical
  let toFun := tprodToDualTprodMap β σ τ
  let invFun := dualTprodToTprodMap β σ τ
  have hto (f : IntertwiningMap σ (β.tprod τ)) (φ : Module.Dual K B) (w : W) :
      toFun f (φ ⊗ₜ[K] w) = _root_.TensorProduct.lid K V (LinearMap.rTensor V φ (f w)) := rfl
  have hinv (h : IntertwiningMap (β.dual.tprod σ) τ) (w : W) :
      invFun h w =
        ∑ i, Module.finBasis K B i ⊗ₜ[K] h ((Module.finBasis K B).dualBasis i ⊗ₜ[K] w) := by
    simp only [invFun, dualTprodToTprodMap, LinearMap.toIntertwiningMap, LinearMap.sum_apply,
      LinearMap.comp_apply, _root_.TensorProduct.mk_apply]
    rfl
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun f ↦ by
        apply IntertwiningMap.ext; ext w
        rw [IntertwiningMap.toLinearMap_apply, hinv]
        simp_rw [hto]
        induction f w using _root_.TensorProduct.inductionOn with
        | tmul x v =>
          simp only [LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul,
            _root_.TensorProduct.tmul_smul]
          have hswap : ∀ i, (Module.finBasis K B).dualBasis i x •
              (Module.finBasis K B i ⊗ₜ[K] v) =
              ((Module.finBasis K B).dualBasis i x • Module.finBasis K B i) ⊗ₜ[K] v := fun i ↦
            (_root_.TensorProduct.smul_tmul' _ _ _).symm
          rw [Finset.sum_congr rfl fun i _ ↦ hswap i, ← _root_.TensorProduct.sum_tmul,
            sum_dualBasis_smul_self]
        | add x y hx hy =>
          simp only [map_add, _root_.TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
      right_inv := fun h ↦ by
        apply IntertwiningMap.ext; apply _root_.TensorProduct.ext'; intro φ w
        rw [IntertwiningMap.toLinearMap_apply, hto, hinv]
        simp only [map_sum, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul]
        have hsum : ∑ i, (φ (Module.finBasis K B i) •
              h ((Module.finBasis K B).dualBasis i ⊗ₜ[K] w)) =
            h ((∑ i, φ (Module.finBasis K B i) • (Module.finBasis K B).dualBasis i) ⊗ₜ[K] w) := by
          rw [_root_.TensorProduct.sum_tmul, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← map_smul, ← _root_.TensorProduct.smul_tmul']
        rw [hsum]; change h _ = h _
        conv_rhs => rw [← (Module.finBasis K B).dualBasis.sum_repr φ]
        simp only [Module.Basis.dualBasis_repr]
      map_add' := fun f₁ f₂ ↦ by
        apply IntertwiningMap.ext; apply _root_.TensorProduct.ext'; intro φ w
        change (toFun (f₁ + f₂)) (φ ⊗ₜ[K] w) = (toFun f₁) (φ ⊗ₜ[K] w) + (toFun f₂) (φ ⊗ₜ[K] w)
        simp only [hto, IntertwiningMap.coe_add, Pi.add_apply, map_add]
      map_smul' := fun r f ↦ by
        apply IntertwiningMap.ext; apply _root_.TensorProduct.ext'; intro φ w
        change (toFun (r • f)) (φ ⊗ₜ[K] w) = r • (toFun f) (φ ⊗ₜ[K] w)
        simp only [hto, IntertwiningMap.coe_smul, Pi.smul_apply, map_smul] }

@[simp]
theorem intertwiningMapTprodEquivDualTprod_apply
    (β : Representation K G B) (σ : Representation K G W) (τ : Representation K G V)
    (f : IntertwiningMap σ (β.tprod τ)) (φ : Module.Dual K B) (w : W) :
    intertwiningMapTprodEquivDualTprod β σ τ f (φ ⊗ₜ[K] w) =
      _root_.TensorProduct.lid K V (LinearMap.rTensor V φ (f w)) := by rfl

@[simp]
theorem intertwiningMapTprodEquivDualTprod_symm_apply
    (β : Representation K G B) (σ : Representation K G W) (τ : Representation K G V)
    (h : IntertwiningMap (β.dual.tprod σ) τ) (w : W) :
    (intertwiningMapTprodEquivDualTprod β σ τ).symm h w =
      ∑ i, Module.finBasis K B i ⊗ₜ[K] h ((Module.finBasis K B).dualBasis i ⊗ₜ[K] w) := by
  change (∑ i, (_root_.TensorProduct.mk K B V (Module.finBasis K B i)) ∘ₗ h.toLinearMap ∘ₗ
    (_root_.TensorProduct.mk K (Module.Dual K B) W ((Module.finBasis K B).dualBasis i))) w = _
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, _root_.TensorProduct.mk_apply,
    IntertwiningMap.toLinearMap_apply]

end TensorHomAdjunction

section SpinFakeDegreeDef

private theorem sum_range_monomial_coeff_spin {R : Type*} [Semiring R] {N j : ℕ} (c : ℕ → R)
    (hvan : ∀ k, N ≤ k → c k = 0) :
    (∑ k ∈ Finset.range N, Polynomial.monomial k (c k)).coeff j = c j := by
  rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
  by_cases hj : j < N
  · exact (Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hm ↦ False.elim (hm (Finset.mem_range.mpr hj)))).trans (by simp)
  · rw [Finset.sum_eq_zero (fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk; simp [show k ≠ j by omega]), hvan j (by omega)]

/-- The **spin fake-degree polynomial** $P_{\rho, \beta, \sigma}(t) \in \mathbb{N}[t]$ of a
representation $\sigma$ relative to a representation $\rho$ on $V$ and a basic spin module
$(\beta, B)$, whose degree-$j$ coefficient (for finite $G$ and finite-dimensional $V$) equals
$\dim_K \mathrm{Hom}_G(\sigma, B \otimes_K \mathrm{Coinv}_{K,j}(\rho))$. -/
noncomputable def spinFakeDegreePoly {K G V B W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) :
    Polynomial ℕ :=
  ∑ j ∈ Finset.range (Module.finrank K V * (Nat.card G - 1) + 1),
    Polynomial.monomial j
      (Module.finrank K (IntertwiningMap σ (β.tprod (ρ.coinvariantAlgebraHomogeneous j))))

/-- Defining sum of `PaperLib.Representation.spinFakeDegreePoly` up to degree
$(\dim_K V)(|G| - 1)$. -/
theorem spinFakeDegreePoly_def {K G V B W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) :
    spinFakeDegreePoly ρ β σ =
      ∑ j ∈ Finset.range (Module.finrank K V * (Nat.card G - 1) + 1),
        Polynomial.monomial j
          (Module.finrank K (IntertwiningMap σ (β.tprod (ρ.coinvariantAlgebraHomogeneous j)))) :=
  (rfl)

/-- Every degree-$j$ coefficient of `spinFakeDegreePoly ρ β σ` equals the intertwining multiplicity
$\dim_K \mathrm{Hom}_G(\sigma, B \otimes_K \mathrm{Coinv}_{K,j}(\rho))$. -/
@[simp, grind =]
theorem coeff_spinFakeDegreePoly {K G V B W : Type*} [Field K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) (j : ℕ) :
    (spinFakeDegreePoly ρ β σ).coeff j =
      Module.finrank K (IntertwiningMap σ (β.tprod (ρ.coinvariantAlgebraHomogeneous j))) := by
  rw [spinFakeDegreePoly_def]
  refine sum_range_monomial_coeff_spin _ fun k hk ↦ ?_
  have hQ : Subsingleton
      (quotientPiece (homogeneousSubmodule K V) ρ.symmetricAlgebraHilbertIdeal k) :=
    ρ.subsingleton_quotientPiece_symmetricAlgebraHilbertIdeal_of_gt (Module.finBasis K V)
      (Module.finBasis K V).span_eq (by omega)
  have hT : Subsingleton
      (B ⊗[K] quotientPiece (homogeneousSubmodule K V) ρ.symmetricAlgebraHilbertIdeal k) :=
    ⟨fun x y ↦ by
      have hzero : ∀ z : B ⊗[K]
          quotientPiece (homogeneousSubmodule K V) ρ.symmetricAlgebraHilbertIdeal k, z = 0 := by
        intro z
        induction z using _root_.TensorProduct.inductionOn with
        | tmul b q => rw [Subsingleton.elim q 0, _root_.TensorProduct.tmul_zero]
        | add x y hx hy => rw [hx, hy, add_zero]
      rw [hzero x, hzero y]⟩
  have : Subsingleton (IntertwiningMap σ (β.tprod (ρ.coinvariantAlgebraHomogeneous k))) :=
    DFunLike.coe_injective.subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- Reduction of the spin fake-degree polynomial to the ordinary fake-degree polynomial via
tensor–Hom adjunction: $P_{\rho, \beta, \sigma}(t) = P_{\rho, \beta^* \otimes \sigma}(t)$. -/
theorem spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod {K G V B W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) :
    spinFakeDegreePoly ρ β σ = ρ.fakeDegreePoly (β.dual.tprod σ) := by
  rw [spinFakeDegreePoly_def, fakeDegreePoly_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [(intertwiningMapTprodEquivDualTprod β σ (ρ.coinvariantAlgebraHomogeneous j)).finrank_eq]

/-- Universal degree bound: the degree of `spinFakeDegreePoly ρ β σ` is at most
$(\dim_K V)(|G| - 1)$ in $\mathbb{N} \cup \{-\infty\}$. -/
theorem degree_spinFakeDegreePoly_le {K G V B W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) :
    (spinFakeDegreePoly ρ β σ).degree ≤ (Module.finrank K V * (Nat.card G - 1) : ℕ) := by
  rw [spinFakeDegreePoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  exact (Polynomial.degree_monomial_le _ _).trans
    (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

/-- Weakly-regular-sequence degree bound for the spin fake-degree polynomial:
$\deg P_{\rho, \beta, \sigma} \le \sum_{i=1}^n (d_i - 1)$ in $\mathbb{N} \cup \{-\infty\}$. -/
theorem degree_spinFakeDegreePoly_le_sum_sub_one {K G V B W : Type*} [Field K] [Group G]
    [Finite G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) {n : ℕ}
    (f : Fin n → ρ.symmetricAlgebraInvariants) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V (d i))
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra K V)
      (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V))) :
    (spinFakeDegreePoly ρ β σ).degree ≤ (∑ i, (d i - 1) : ℕ) := by
  rw [spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod ρ β σ]
  exact ρ.degree_fakeDegreePoly_le_sum_sub_one (β.dual.tprod σ) f d hd hf hsurj hreg

/-- Natural-degree form of the weakly-regular-sequence bound for `spinFakeDegreePoly`. -/
theorem natDegree_spinFakeDegreePoly_le_sum_sub_one {K G V B W : Type*} [Field K] [Group G]
    [Finite G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) {n : ℕ}
    (f : Fin n → ρ.symmetricAlgebraInvariants) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V (d i))
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra K V)
      (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V))) :
    (spinFakeDegreePoly ρ β σ).natDegree ≤ ∑ i, (d i - 1) :=
  Polynomial.natDegree_le_of_degree_le
    (degree_spinFakeDegreePoly_le_sum_sub_one ρ β σ f d hd hf hsurj hreg)

/-- Taking `β` to be the trivial $1$-dimensional representation recovers the ordinary
fake-degree polynomial. -/
@[simp]
theorem spinFakeDegreePoly_trivial_left {K G V W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (σ : Representation K G W) :
    spinFakeDegreePoly ρ (Representation.trivial K G K) σ = ρ.fakeDegreePoly σ := by
  rw [spinFakeDegreePoly_def, fakeDegreePoly_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [(IntertwiningMap.congrLinearEquiv (Representation.Equiv.refl σ)
      (Representation.TensorProduct.lid K (ρ.coinvariantAlgebraHomogeneous j))).finrank_eq]

/-- The **spin Molien series** $H_{\rho, \beta, \sigma}(t) \in \mathbb{N}[\![t]\!]$ of a
representation $\sigma$ relative to $\rho$ on $V$ and $(\beta, B)$, whose degree-$j$ coefficient is
$\dim_K \mathrm{Hom}_G(\sigma, B \otimes_K \mathrm{Sym}_K^j(V))$. -/
noncomputable def spinMolienSeries {K G V B W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) :
    PowerSeries ℕ :=
  PowerSeries.mk fun j ↦
    Module.finrank K (IntertwiningMap σ (β.tprod (ρ.symmetricAlgebraHomogeneous j)))

/-- Defining power series of `PaperLib.Representation.spinMolienSeries`. -/
theorem spinMolienSeries_def {K G V B W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) :
    spinMolienSeries ρ β σ =
      PowerSeries.mk fun j ↦
        Module.finrank K (IntertwiningMap σ (β.tprod (ρ.symmetricAlgebraHomogeneous j))) := by rfl

/-- Every degree-$j$ coefficient of `spinMolienSeries ρ β σ` equals
$\dim_K \mathrm{Hom}_G(\sigma, B \otimes_K \mathrm{Sym}_K^j(V))$. -/
@[simp, grind =]
theorem coeff_spinMolienSeries {K G V B W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B]
    [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) (j : ℕ) :
    PowerSeries.coeff j (spinMolienSeries ρ β σ) =
      Module.finrank K (IntertwiningMap σ (β.tprod (ρ.symmetricAlgebraHomogeneous j))) :=
  PowerSeries.coeff_mk j _

end SpinFakeDegreeDef

/-! ### Spin Molien's Formula and Double-Cover Class Reduction -/

section SpinMolienFormula

variable {K G V B W : Type*} [Field K] [Group G] [Fintype G] [Invertible (Fintype.card G : K)]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W)

private theorem mk_character_symmetricAlgebraHomogeneous_eq_inv (g : G) :
    PowerSeries.mk (fun j ↦ (ρ.symmetricAlgebraHomogeneous j).character g) =
      ((ρ g).charpoly.reverse : PowerSeries K)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · have htrace := Module.End.mk_trace_homogeneousSubmoduleMapₛₗ_mul_reverse_charpoly_of_pow_eq_one
      (Invertible.ne_zero (Fintype.card G : K)) (f := ρ g)
      (by rw [← map_pow, pow_card_eq_one, map_one])
    simpa only [character, symmetricAlgebraHomogeneous_apply] using htrace
  · simp [Polynomial.coeff_zero_reverse, (LinearMap.charpoly_monic (ρ g)).leadingCoeff]

/-- **Spin Molien's formula (group-sum form).** When $|G|$ is invertible in $K$, the image of the
spin Molien series in $K[\![X]\!]$ equals
$|G|^{-1} \sum_{g \in G} \chi_\sigma(g^{-1}) \chi_\beta(g)\, \det(1 - X \rho(g))^{-1}$. -/
theorem map_spinMolienSeries_eq_sum_inv_reverse_charpoly :
    (spinMolienSeries ρ β σ).map (Nat.castRingHom K) =
      ⅟(Fintype.card G : K) • ∑ g : G,
        (σ.character g⁻¹ * β.character g) • ((ρ g).charpoly.reverse : PowerSeries K)⁻¹ := by
  have : Invertible (Nat.card G : K) := by rwa [Nat.card_eq_fintype_card]
  have hrhs : ∑ g : G, (σ.character g⁻¹ * β.character g) •
        ((ρ g).charpoly.reverse : PowerSeries K)⁻¹ =
      ∑ g : G, (σ.character g⁻¹ * β.character g) •
        PowerSeries.mk (fun j ↦ (ρ.symmetricAlgebraHomogeneous j).character g) :=
    Finset.sum_congr rfl fun g _ ↦ by
      rw [mk_character_symmetricAlgebraHomogeneous_eq_inv ρ g]
  rw [hrhs]
  ext j
  rw [PowerSeries.coeff_map, coeff_spinMolienSeries, Nat.coe_castRingHom, PowerSeries.coeff_smul,
    map_sum, smul_eq_mul, ← card_inv_mul_sum_char_mul_char_eq_finrank
      (ρ := σ) (σ := β.tprod (ρ.symmetricAlgebraHomogeneous j)), ← invOf_eq_inv]
  simp_rw [Nat.card_eq_fintype_card]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul, char_tensor, Pi.mul_apply]; ring

/-- **Character formula for spin fake degrees in $K[X]$.** When $|G|$ is invertible in $K$, the
image of $P_{\rho, \beta, \sigma}$ in $K[X]$ equals $|G|^{-1} \sum_{g \in G} \chi_\sigma(g^{-1})
\chi_\beta(g) \sum_j \chi_{\mathrm{Coinv}_{K,j}(\rho)}(g) X^j$. -/
theorem map_spinFakeDegreePoly_eq_sum_character :
    (spinFakeDegreePoly ρ β σ).map (Nat.castRingHom K) =
      ⅟(Fintype.card G : K) • ∑ g : G, (σ.character g⁻¹ * β.character g) •
        ∑ j ∈ Finset.range (Module.finrank K V * (Nat.card G - 1) + 1),
          Polynomial.monomial j ((ρ.coinvariantAlgebraHomogeneous j).character g) := by
  rw [spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod ρ β σ,
    ρ.map_fakeDegreePoly_eq_sum_character (β.dual.tprod σ)]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [char_tensor, Pi.mul_apply, char_dual, inv_inv, mul_comm]

/-- **Spin fake-degree rational formula (group-sum form).** When $|G|$ is invertible in $K$ and
$\mathrm{Sym}_K(V)^G$ is generated by homogeneous invariants $f_1, \dots, f_n$ of positive degrees
$d_1, \dots, d_n$ forming a weakly regular sequence in $\mathrm{Sym}_K(V)$,
$P_{\rho, \beta, \sigma}^K(X) = (|G|^{-1} \sum_{g \in G} \chi_\sigma(g^{-1}) \chi_\beta(g)
\det(1 - X \rho(g))^{-1}) \prod_{i=1}^n (1 - X^{d_i})$ in $K[\![X]\!]$. -/
theorem coe_map_spinFakeDegreePoly_eq_sum_inv_reverse_charpoly_mul_prod {n : ℕ}
    (f : Fin n → ρ.symmetricAlgebraInvariants) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V (d i))
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra K V)
      (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V))) :
    (((spinFakeDegreePoly ρ β σ).map (Nat.castRingHom K) : Polynomial K) : PowerSeries K) =
      (⅟(Fintype.card G : K) • ∑ g : G,
        (σ.character g⁻¹ * β.character g) • ((ρ g).charpoly.reverse : PowerSeries K)⁻¹) *
          ∏ i, (1 - PowerSeries.X ^ d i) := by
  rw [spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod ρ β σ,
    ρ.coe_map_fakeDegreePoly_eq_sum_inv_reverse_charpoly_mul_prod (β.dual.tprod σ)
      f d hd hf hsurj hreg]
  congr 2
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [char_tensor, Pi.mul_apply, char_dual, inv_inv, mul_comm]

/-- **Relation between spin fake-degree polynomials and spin Molien series.** Under a weakly
regular homogeneous invariant generating sequence of positive degrees $d_1, \dots, d_n$,
$P_{\rho, \beta, \sigma}^K(X) = H_{\rho, \beta, \sigma}^K(X) \prod_{i=1}^n (1 - X^{d_i})$ in
$K[\![X]\!]$. -/
theorem coe_map_spinFakeDegreePoly_eq_spinMolienSeries_mul_prod {n : ℕ}
    (f : Fin n → ρ.symmetricAlgebraInvariants) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V (d i))
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra K V)
      (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V))) :
    (((spinFakeDegreePoly ρ β σ).map (Nat.castRingHom K) : Polynomial K) : PowerSeries K) =
      (spinMolienSeries ρ β σ).map (Nat.castRingHom K) * ∏ i, (1 - PowerSeries.X ^ d i) := by
  rw [coe_map_spinFakeDegreePoly_eq_sum_inv_reverse_charpoly_mul_prod ρ β σ f d hd hf hsurj hreg,
    map_spinMolienSeries_eq_sum_inv_reverse_charpoly ρ β σ]

end SpinMolienFormula

section DoubleCoverClassSum

private lemma doubleCover_mul_self_eq_one {G H : Type*} [Group G] [Group H]
    (θ : G →* H) {z : G} (hz1 : z ≠ 1) (hθz : θ z = 1)
    (hker : ∀ g : G, θ g = 1 → g = 1 ∨ g = z) : z * z = 1 :=
  (hker (z * z) (by rw [map_mul, hθz, mul_one])).elim id fun h ↦
    False.elim (hz1 (mul_left_cancel (h.trans (mul_one z).symm)))

private noncomputable def doubleCoverEquivProd {G H : Type*} [Group G] [Group H]
    (θ : G →* H) (hθ : Function.Surjective θ) {z : G} (hz1 : z ≠ 1) (hθz : θ z = 1)
    (hker : ∀ g : G, θ g = 1 → g = 1 ∨ g = z) :
    Bool × H ≃ G := by
  let s : H → G := fun h ↦ (hθ h).choose
  have hs : ∀ h, θ (s h) = h := fun h ↦ (hθ h).choose_spec
  refine _root_.Equiv.ofBijective (fun p ↦ if p.1 then z * s p.2 else s p.2) ⟨?_, ?_⟩
  · rintro ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ heq
    have hθ_eq : h₁ = h₂ := by
      have := congrArg θ heq; cases b₁ <;> cases b₂ <;> simpa [hs, hθz] using this
    subst hθ_eq
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact False.elim (hz1 (mul_right_cancel (b := s h₁) (by rw [one_mul]; exact heq)).symm)
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact False.elim (hz1 (mul_right_cancel (b := s h₁) (by rw [one_mul]; exact heq)))
    · rfl
  · intro g
    rcases hker (g * (s (θ g))⁻¹) (by rw [map_mul, map_inv, hs, mul_inv_cancel]) with h1 | hz
    · exact ⟨(false, θ g), (mul_inv_eq_one.mp h1).symm⟩
    · exact ⟨(true, θ g), (mul_inv_eq_iff_eq_mul.mp hz).symm⟩

private lemma card_doubleCover_eq_two_mul {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (θ : G →* H) (hθ : Function.Surjective θ) {z : G}
    (hz1 : z ≠ 1) (hθz : θ z = 1) (hker : ∀ g : G, θ g = 1 → g = 1 ∨ g = z) :
    Fintype.card G = 2 * Fintype.card H := by
  rw [← Fintype.card_congr (doubleCoverEquivProd θ hθ hz1 hθz hker), Fintype.card_prod,
    Fintype.card_bool]

private lemma card_conjClasses_mul_card_centralizer {H : Type*} [Group H] [Fintype H] (x : H) :
    Nat.card (ConjClasses.mk x).carrier *
        Nat.card (Subgroup.centralizer ({x} : Set H)) = Fintype.card H := by
  classical
  have heq_stab : MulAction.stabilizer (ConjAct H) x ≃ Subgroup.centralizer ({x} : Set H) :=
    { toFun := fun g ↦ ⟨ConjAct.ofConjAct g.1, fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        have hg : ConjAct.ofConjAct g.1 * x * (ConjAct.ofConjAct g.1)⁻¹ = x := g.2
        exact eq_mul_inv_iff_mul_eq.mp hg.symm⟩
      invFun := fun g ↦ ⟨ConjAct.toConjAct g.1, by
        change g.1 * x * g.1⁻¹ = x
        rw [← g.2 x (Set.mem_singleton x), mul_inv_cancel_right]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : Nat.card (ConjClasses.mk x).carrier = Fintype.card (MulAction.orbit (ConjAct H) x) := by
    rw [← ConjAct.orbit_eq_carrier_conjClasses, Nat.card_eq_fintype_card]
  have h2 : Nat.card (Subgroup.centralizer ({x} : Set H)) =
      Fintype.card (MulAction.stabilizer (ConjAct H) x) := by
    rw [← Nat.card_congr heq_stab, Nat.card_eq_fintype_card]
  rw [h1, h2, MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct H) x,
    Fintype.card_congr (ConjAct.toConjAct (G := H)).toEquiv.symm]

/-- **Spin Molien's formula (double-cover conjugacy-class form).** Let `θ : G →* H` be a double
cover with kernel `{1, z}` (`z ≠ 1`), let `ρ₀` be a representation of `H`, and let `β` and `σ` be
spin representations of `G` changing sign under `z`. For any finite set `S` of conjugacy classes of
`H` containing the support of `g ↦ σ.character g⁻¹ * β.character g` and any choice of preimage
representatives `lift : ConjClasses H → G` with `ConjClasses.mk (θ (lift c)) = c` on `S`,
$H_{\rho_0 \circ \theta, \beta, \sigma}^K(X) = \sum_{c \in S} |C_{\theta(\mathrm{lift}(c))}|^{-1}
\chi_\sigma(\mathrm{lift}(c)^{-1}) \chi_\beta(\mathrm{lift}(c))\,
\det(1 - X \rho_0(\theta(\mathrm{lift}(c))))^{-1}$. -/
theorem map_spinMolienSeries_eq_sum_conjClasses
    {K G H V B W : Type*} [Field K] [Group G] [Fintype G] [Invertible (Fintype.card G : K)]
    [Group H] [Finite H]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (θ : G →* H) (hθ : Function.Surjective θ) (z : G) (hz1 : z ≠ 1) (hθz : θ z = 1)
    (hker : ∀ g : G, θ g = 1 → g = 1 ∨ g = z)
    (ρ₀ : Representation K H V) (β : Representation K G B) (σ : Representation K G W)
    (hσz : ∀ g : G, σ.character (z * g) = -σ.character g)
    (hβz : ∀ g : G, β.character (z * g) = -β.character g)
    (S : Finset (ConjClasses H)) (lift : ConjClasses H → G)
    (hlift : ∀ c ∈ S, ConjClasses.mk (θ (lift c)) = c)
    (hsupp : ∀ g : G, ConjClasses.mk (θ g) ∉ S → σ.character g⁻¹ * β.character g = 0) :
    (spinMolienSeries (ρ₀.comp θ) β σ).map (Nat.castRingHom K) =
      ∑ c ∈ S,
        ((Nat.card (Subgroup.centralizer ({θ (lift c)} : Set H)) : K)⁻¹ *
          (σ.character (lift c)⁻¹ * β.character (lift c))) •
          ((ρ₀ (θ (lift c))).charpoly.reverse : PowerSeries K)⁻¹ := by
  classical
  have := Fintype.ofFinite H
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (doubleCover_mul_self_eq_one θ hz1 hθz hker)
  let F : G → PowerSeries K := fun g ↦
    (σ.character g⁻¹ * β.character g) • ((ρ₀ (θ g)).charpoly.reverse : PowerSeries K)⁻¹
  have hFz (g : G) : F (z * g) = F g := by
    simp only [F, mul_inv_rev, hzinv, map_mul, hθz, one_mul]
    rw [σ.char_mul_comm z g⁻¹, hσz, hβz, neg_mul_neg]
  have hFconj (g u : G) : F (u * g * u⁻¹) = F g := by
    simp only [F]
    have h1 : σ.character ((u * g * u⁻¹)⁻¹) = σ.character g⁻¹ := by
      rw [show (u * g * u⁻¹)⁻¹ = u * g⁻¹ * u⁻¹ by group, σ.char_conj]
    have h3 : (ρ₀ (θ (u * g * u⁻¹))).charpoly = (ρ₀ (θ g)).charpoly := by
      rw [map_mul, map_mul, map_inv, map_mul, map_mul]
      let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap (ρ₀ (θ u)) (ρ₀ (θ u)⁻¹)
        (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
        (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
      have hconj : ρ₀ (θ u) * ρ₀ (θ g) * ρ₀ (θ u)⁻¹ = e.conj (ρ₀ (θ g)) := by ext v; rfl
      rw [hconj, LinearEquiv.charpoly_conj]
    rw [h1, β.char_conj, h3]
  have hF_const {g₁ g₂ : G} (hconj : ConjClasses.mk (θ g₁) = ConjClasses.mk (θ g₂)) :
      F g₁ = F g₂ := by
    obtain ⟨u, hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hconj.symm
    obtain ⟨ũ, hũ⟩ := hθ u
    have hθ_eq : θ (g₁ * (ũ * g₂ * ũ⁻¹)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, hũ]
      have hu' : (u : H) * θ g₂ * (u : H)⁻¹ = θ g₁ := by
        rw [mul_inv_eq_iff_eq_mul]; exact hu
      rw [hu', mul_inv_cancel]
    rcases hker _ hθ_eq with h1 | hz
    · rw [mul_inv_eq_one.mp h1, hFconj]
    · rw [mul_inv_eq_iff_eq_mul.mp hz, hFz, hFconj]
  have hcardG : (Fintype.card G : K) = 2 * (Fintype.card H : K) := by
    rw [card_doubleCover_eq_two_mul θ hθ hz1 hθz hker, Nat.cast_mul, Nat.cast_ofNat]
  have hGne : (Fintype.card G : K) ≠ 0 := Invertible.ne_zero _
  have h2ne : (2 : K) ≠ 0 := fun h2 ↦ hGne (by rw [hcardG, h2, zero_mul])
  have hHne : (Fintype.card H : K) ≠ 0 := fun hH ↦ hGne (by rw [hcardG, hH, mul_zero])
  rw [map_spinMolienSeries_eq_sum_inv_reverse_charpoly (ρ₀.comp θ) β σ]
  change ⅟(Fintype.card G : K) • ∑ g : G, F g = _
  let e := doubleCoverEquivProd θ hθ hz1 hθz hker
  have hsum_G : ∑ g : G, F g = (2 : K) • ∑ h : H, F (e (false, h)) := by
    rw [← Fintype.sum_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl), Fintype.sum_prod_type,
      Fintype.sum_bool]
    have htrue : ∀ h : H, F (e (true, h)) = F (e (false, h)) := fun h ↦ hFz _
    simp_rw [htrue, ← two_smul K]
  rw [hsum_G, smul_smul, invOf_eq_inv, hcardG, mul_inv, mul_comm (2 : K)⁻¹, mul_assoc,
    inv_mul_cancel₀ h2ne, mul_one]
  have hθe (h : H) : θ (e (false, h)) = h := (hθ h).choose_spec
  have hsum_H : ∑ h : H, F (e (false, h)) =
      ∑ c : ConjClasses H, ∑ h ∈ c.carrier.toFinset, F (e (false, h)) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext h; simp [ConjClasses.mem_carrier_iff_mk_eq]
    · intro c₁ _ c₂ _ hne
      change Disjoint c₁.carrier.toFinset c₂.carrier.toFinset
      rw [Finset.disjoint_left]; intro h h₁ h₂
      exact hne ((ConjClasses.mem_carrier_iff_mk_eq.mp (Set.mem_toFinset.mp h₁)).symm.trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp (Set.mem_toFinset.mp h₂)))
  rw [hsum_H, Finset.smul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hconst : ∀ h ∈ c.carrier.toFinset, F (e (false, h)) = F (lift c) := fun h hh ↦
      hF_const (by
        rw [hθe, hlift c hc]
        exact ConjClasses.mem_carrier_iff_mk_eq.mp (Set.mem_toFinset.mp hh))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul]
    have hcard_nat : c.carrier.toFinset.card *
        Nat.card (Subgroup.centralizer ({θ (lift c)} : Set H)) = Fintype.card H := by
      have hnat := card_conjClasses_mul_card_centralizer (θ (lift c))
      rw [hlift c hc, Nat.card_eq_fintype_card, ← Set.toFinset_card c.carrier] at hnat
      exact hnat
    have hcard_eq : (c.carrier.toFinset.card : K) *
        (Nat.card (Subgroup.centralizer ({θ (lift c)} : Set H)) : K) = (Fintype.card H : K) := by
      rw [← Nat.cast_mul, hcard_nat]
    have hCne : (Nat.card (Subgroup.centralizer ({θ (lift c)} : Set H)) : K) ≠ 0 := fun h0 ↦
      hHne (by rw [← hcard_eq, h0, mul_zero])
    have hratio : (Fintype.card H : K)⁻¹ * (c.carrier.toFinset.card : K) =
        (Nat.card (Subgroup.centralizer ({θ (lift c)} : Set H)) : K)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul₀ hHne, eq_mul_inv_iff_mul_eq₀ hCne, hcard_eq]
    rw [hratio, smul_smul]
  · intro c _ hcS
    rw [Finset.sum_eq_zero (fun h hh ↦ ?_), smul_zero]
    have hmk : ConjClasses.mk (θ (e (false, h))) = c := by
      rw [hθe]; exact ConjClasses.mem_carrier_iff_mk_eq.mp (Set.mem_toFinset.mp hh)
    simp only [F, hsupp _ (hmk.symm ▸ hcS), zero_smul]

/-- **Spin fake-degree formula (double-cover conjugacy-class form).** Under a weakly regular
homogeneous invariant generating sequence of positive degrees $d_1, \dots, d_n$ for
$\rho_0 \circ \theta$, the spin fake-degree polynomial equals the double-cover class sum
multiplied by $\prod_{i=1}^n (1 - X^{d_i})$ in $K[\![X]\!]$. -/
theorem coe_map_spinFakeDegreePoly_eq_sum_conjClasses
    {K G H V B W : Type*} [Field K] [Group G] [Fintype G] [Invertible (Fintype.card G : K)]
    [Group H] [Finite H]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (θ : G →* H) (hθ : Function.Surjective θ) (z : G) (hz1 : z ≠ 1) (hθz : θ z = 1)
    (hker : ∀ g : G, θ g = 1 → g = 1 ∨ g = z)
    (ρ₀ : Representation K H V) (β : Representation K G B) (σ : Representation K G W)
    (hσz : ∀ g : G, σ.character (z * g) = -σ.character g)
    (hβz : ∀ g : G, β.character (z * g) = -β.character g)
    (S : Finset (ConjClasses H)) (lift : ConjClasses H → G)
    (hlift : ∀ c ∈ S, ConjClasses.mk (θ (lift c)) = c)
    (hsupp : ∀ g : G, ConjClasses.mk (θ g) ∉ S → σ.character g⁻¹ * β.character g = 0)
    {n : ℕ} (f : Fin n → symmetricAlgebraInvariants (ρ₀.comp θ)) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V (d i))
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra K V)
      (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V))) :
    (((spinFakeDegreePoly (ρ₀.comp θ) β σ).map (Nat.castRingHom K) : Polynomial K) :
        PowerSeries K) =
      (∑ c ∈ S,
        ((Nat.card (Subgroup.centralizer ({θ (lift c)} : Set H)) : K)⁻¹ *
          (σ.character (lift c)⁻¹ * β.character (lift c))) •
          ((ρ₀ (θ (lift c))).charpoly.reverse : PowerSeries K)⁻¹) *
        ∏ i, (1 - PowerSeries.X ^ d i) := by
  have := Fintype.ofFinite H
  rw [coe_map_spinFakeDegreePoly_eq_spinMolienSeries_mul_prod (ρ₀.comp θ) β σ f d hd hf hsurj hreg,
    map_spinMolienSeries_eq_sum_conjClasses θ hθ z hz1 hθz hker ρ₀ β σ hσz hβz S lift hlift hsupp]

end DoubleCoverClassSum

/-! ### Uniform Palindromicity Theorem for Spin Fake Degrees -/

section SpinPalindromicity

/-- For a finite-dimensional representation `ρ : Representation K G V` and an element `g : G`
with `det (ρ g) = 1` and `(ρ g⁻¹).charpoly = (ρ g).charpoly`, the reversed characteristic
polynomial `det(1 - X ρ(g))` satisfies
`((ρ g).charpoly.reverse).reflect (finrank K V) = (-1) ^ finrank K V • (ρ g).charpoly.reverse`. -/
theorem reflect_charpoly_reverse_of_det_eq_one
    {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (g : G) (hdet : LinearMap.det (ρ g) = 1)
    (hinv : (ρ g⁻¹).charpoly = (ρ g).charpoly) :
    (ρ g).charpoly.reverse.reflect (Module.finrank K V) =
      (-1 : K) ^ Module.finrank K V • (ρ g).charpoly.reverse := by
  let T : V ≃ₗ[K] V := LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  exact PaperLib.LinearEquiv.reflect_charpoly_reverse_of_det_eq_one T hdet hinv

private theorem finrank_eq_of_isWeaklyRegular_invariants {K G V : Type*} [Field K] [Group G]
    [Finite G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) {n : ℕ} (f : Fin n → ρ.symmetricAlgebraInvariants)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V (d i))
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra K V)
      (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V))) :
    Module.finrank K V = n := by
  let N := Module.finrank K V * (Nat.card G - 1) + 1
  let c : ℕ → ℤ := fun k ↦
    (Module.finrank K
      (quotientPiece (homogeneousSubmodule K V) ρ.symmetricAlgebraHilbertIdeal k) : ℤ)
  let C : Polynomial ℤ := ∑ k ∈ Finset.range N, Polynomial.monomial k (c k)
  let P : Polynomial ℤ := ∏ i : Fin n, ∑ k ∈ Finset.range (d i), (Polynomial.X : Polynomial ℤ) ^ k
  have hC_coeff (k : ℕ) : C.coeff k = c k := sum_range_monomial_coeff_spin c fun m hm ↦ by
    have hgt : Module.finrank K V * (Nat.card G - 1) < m := by omega
    simp [c, ρ.finrank_quotientPiece_eq_zero_of_finrank_mul_lt hgt]
  have hC_ps : (C : PowerSeries ℤ) = PowerSeries.mk c := by
    ext k; rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, hC_coeff]
  have hps : (C : PowerSeries ℤ) * (1 - PowerSeries.X) ^ Module.finrank K V =
      ∏ i : Fin n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ d i) := by
    rw [hC_ps]
    exact (congrArg (· * (1 - PowerSeries.X) ^ Module.finrank K V)
      (ρ.mk_finrank_quotientPiece_symmetricAlgebraHilbertIdeal (S := ℤ) f d hd hf hsurj hreg)).trans
      (by rw [mul_right_comm, mk_finrank_mul_one_sub_X_pow K V ℤ, one_mul])
  have hP_mul : P * (1 - Polynomial.X) ^ n =
      ∏ i : Fin n, (1 - (Polynomial.X : Polynomial ℤ) ^ d i) := by
    have hpow : ((1 - Polynomial.X : Polynomial ℤ) ^ n) =
        ∏ _i : Fin n, (1 - Polynomial.X : Polynomial ℤ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ geom_sum_mul_neg Polynomial.X (d i)
  have hpoly : C * (1 - Polynomial.X) ^ Module.finrank K V = P * (1 - Polynomial.X) ^ n := by
    apply Polynomial.coe_injective ℤ
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, hP_mul, map_mul, map_pow, map_sub,
      map_one, map_prod]
    simpa [Polynomial.coeToPowerSeries.ringHom_apply] using hps
  have h1ne0 : (1 : SymmetricAlgebra K V ⧸ ρ.symmetricAlgebraHilbertIdeal) ≠ 0 := fun h0 ↦ by
    have hirr := ρ.symmetricAlgebraHilbertIdeal_le_irrelevant (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    rw [toIdeal_irrelevant_eq_ker_algebraMapInv, RingHom.mem_ker, map_one] at hirr
    exact one_ne_zero hirr
  have hq0_pos : 0 < Module.finrank K
      (quotientPiece (homogeneousSubmodule K V) ρ.symmetricAlgebraHilbertIdeal 0) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨1, mk_mem_quotientPiece _ _ SetLike.GradedOne.one_mem⟩, 0,
      fun heq ↦ h1ne0 (congrArg Subtype.val heq)⟩⟩
  have hC1 : C.eval 1 ≠ 0 := by
    have heval : C.eval 1 = ∑ k ∈ Finset.range N, c k := by simp [C, Polynomial.eval_finsetSum]
    have hle : c 0 ≤ ∑ k ∈ Finset.range N, c k :=
      Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos _))
    have hc0 : 0 < c 0 := Int.natCast_pos.mpr hq0_pos
    omega
  have hP1 : P.eval 1 ≠ 0 := by
    have heval : P.eval 1 = ∏ i : Fin n, (d i : ℤ) := by
      simp [P, Polynomial.eval_prod, Polynomial.eval_finsetSum]
    rw [heval]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hd i).ne'
  let φ : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ := Polynomial.aeval (1 - Polynomial.X)
  have hφ : φ C * Polynomial.X ^ Module.finrank K V = φ P * Polynomial.X ^ n := by
    simpa [φ] using congrArg φ hpoly
  have hφ0 (Q : Polynomial ℤ) : (φ Q).coeff 0 = Q.eval 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.aeval 0 (Polynomial.aeval (1 - Polynomial.X) Q) : ℤ) = Q.eval 1
    rw [← Polynomial.aeval_algHom_apply]; simp
  rcases lt_trichotomy (Module.finrank K V) n with hlt | heq | hgt
  · have hcm := congrArg (fun q : Polynomial ℤ ↦ q.coeff (Module.finrank K V)) hφ
    have hmn' : ¬ n ≤ Module.finrank K V := not_le.mpr hlt
    simp only [Polynomial.coeff_mul_X_pow', le_refl, ↓reduceIte, Nat.sub_self, hmn'] at hcm
    exact False.elim (((hφ0 C).symm ▸ hC1) hcm)
  · exact heq
  · have hcn := congrArg (fun q : Polynomial ℤ ↦ q.coeff n) hφ
    have hnm' : ¬ Module.finrank K V ≤ n := not_le.mpr hgt
    simp only [Polynomial.coeff_mul_X_pow', le_refl, ↓reduceIte, Nat.sub_self, hnm'] at hcn
    exact False.elim (((hφ0 P).symm ▸ hP1) hcn.symm)

/-- **Uniform Palindromicity Theorem for Spin Fake Degrees (over $K[X]$).** Let a finite group $G$
of order invertible in $K$ act on finite-dimensional spaces $V$, $B$, $W$ via $\rho$, $\beta$,
$\sigma$, and suppose $\mathrm{Sym}_K(V)^G$ is generated by homogeneous invariants $f_1, \dots,
f_n$ of positive degrees $d_1, \dots, d_n$ forming a weakly regular sequence. If every active
element $g \in G$ (with $\chi_\sigma(g^{-1}) \chi_\beta(g) \ne 0$) satisfies $\det(\rho(g)) = 1$
and $\mathrm{charpoly}(\rho(g^{-1})) = \mathrm{charpoly}(\rho(g))$, then
$P_{\rho, \beta, \sigma}^K(X)$ is reciprocal at formal degree $\sum_{i=1}^n (d_i - 1)$. -/
theorem isReciprocalAt_map_spinFakeDegreePoly
    {K G V B W : Type*} [Field K] [Group G] [Fintype G] [Invertible (Fintype.card G : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W)
    {n : ℕ} (f : Fin n → ρ.symmetricAlgebraInvariants) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V (d i))
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra K V)
      (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V)))
    (hdet : ∀ g : G, σ.character g⁻¹ * β.character g ≠ 0 → LinearMap.det (ρ g) = 1)
    (hinv : ∀ g : G, σ.character g⁻¹ * β.character g ≠ 0 → (ρ g⁻¹).charpoly = (ρ g).charpoly) :
    ((spinFakeDegreePoly ρ β σ).map (Nat.castRingHom K)).IsReciprocalAt (∑ i, (d i - 1)) := by
  classical
  have hn : Module.finrank K V = n :=
    finrank_eq_of_isWeaklyRegular_invariants ρ f d hd hf hsurj hreg
  let s : Finset G := Finset.univ.filter fun g ↦ σ.character g⁻¹ * β.character g ≠ 0
  refine PaperLib.Polynomial.isReciprocalAt_of_mul_reverse_charpoly_sum d hd s
    (fun g ↦ ⅟(Fintype.card G : K) * (σ.character g⁻¹ * β.character g))
    (fun g ↦ (ρ g).charpoly.reverse) ?_ ?_ ?_ ?_ ?_
  · intro g _
    exact (Polynomial.reverse_natDegree_le _).trans (by rw [LinearMap.charpoly_natDegree, hn])
  · intro g _
    simp [Polynomial.coeff_zero_reverse, (LinearMap.charpoly_monic (ρ g)).leadingCoeff]
  · intro g hg
    have hact : σ.character g⁻¹ * β.character g ≠ 0 := (Finset.mem_filter.mp hg).2
    simpa [hn] using reflect_charpoly_reverse_of_det_eq_one ρ g (hdet g hact) (hinv g hact)
  · exact Polynomial.natDegree_map_le.trans
      (natDegree_spinFakeDegreePoly_le_sum_sub_one ρ β σ f d hd hf hsurj hreg)
  · rw [coe_map_spinFakeDegreePoly_eq_sum_inv_reverse_charpoly_mul_prod ρ β σ f d hd hf hsurj hreg]
    congr 1; rw [Finset.smul_sum]
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun g : G ↦ σ.character g⁻¹ * β.character g ≠ 0) Finset.univ)]
    · exact Finset.sum_congr rfl fun g _ ↦ by rw [smul_smul]
    · intro g _ hnot
      have h0 : σ.character g⁻¹ * β.character g = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hne⟩)
      simp [h0]

/-- **Uniform Palindromicity Theorem for Spin Fake Degrees (over $\mathbb{N}[X]$).** In
characteristic zero, under the hypotheses of `isReciprocalAt_map_spinFakeDegreePoly`, the integer
polynomial $P_{\rho, \beta, \sigma}(X) \in \mathbb{N}[X]$ is itself reciprocal at formal degree
$\sum_{i=1}^n (d_i - 1)$. -/
theorem isReciprocalAt_spinFakeDegreePoly
    {K G V B W : Type*} [Field K] [CharZero K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W)
    {n : ℕ} (f : Fin n → ρ.symmetricAlgebraInvariants) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V (d i))
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) f))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra K V)
      (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V)))
    (hdet : ∀ g : G, σ.character g⁻¹ * β.character g ≠ 0 → LinearMap.det (ρ g) = 1)
    (hinv : ∀ g : G, σ.character g⁻¹ * β.character g ≠ 0 → (ρ g⁻¹).charpoly = (ρ g).charpoly) :
    (spinFakeDegreePoly ρ β σ).IsReciprocalAt (∑ i, (d i - 1)) := by
  have := Fintype.ofFinite G
  have : Invertible (Fintype.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact PaperLib.Polynomial.isReciprocalAt_of_map_injective (Nat.cast_injective (R := K))
    (isReciprocalAt_map_spinFakeDegreePoly ρ β σ f d hd hf hsurj hreg hdet hinv)

end SpinPalindromicity

/-! ### Hilbert Sum Rules at `t = 1` -/

section SpinSumRule

/-- **Frobenius reciprocity for the left regular representation.** For any finite group $G$ and any
$K$-representation $\tau$ of $G$ on $U$, evaluation at the identity coordinate $1 \in G$ defines a
$K$-linear isomorphism $\mathrm{Hom}_G(\tau, K[G]) \simeq_K U^*$. -/
noncomputable def intertwiningMapLeftRegularEquivDual
    {K G U : Type*} [Field K] [Group G] [Fintype G] [AddCommGroup U] [Module K U]
    (τ : Representation K G U) :
    IntertwiningMap τ (leftRegular K G) ≃ₗ[K] Module.Dual K U := by
  classical
  let toFun (f : IntertwiningMap τ (leftRegular K G)) : Module.Dual K U :=
    { toFun := fun u ↦ (f u).coeff 1
      map_add' := fun u v ↦ by simp
      map_smul' := fun r u ↦ by simp }
  let invLin (φ : Module.Dual K U) : U →ₗ[K] K[G] :=
    { toFun := fun u ↦ ∑ g : G, MonoidAlgebra.single g (φ (τ g⁻¹ u))
      map_add' := fun u v ↦ by simp only [map_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [map_smul, MonoidAlgebra.smul_single, Finset.smul_sum, RingHom.id_apply] }
  have hinv_inter (φ : Module.Dual K U) (x : G) (u : U) :
      invLin φ (τ x u) = leftRegular K G x (invLin φ u) := by
    simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, ofMulAction_single, smul_eq_mul]
    symm
    refine Fintype.sum_equiv (_root_.Equiv.mulLeft x) _ _ fun g ↦ ?_
    congr 2
    simp only [_root_.Equiv.coe_mulLeft, mul_inv_rev, map_mul, mul_apply_eq_comp]
    have hxx : τ x⁻¹ (τ x u) = u := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self]
    rw [hxx]
  have hcoeff_inv (φ : Module.Dual K U) (u : U) (g : G) :
      (invLin φ u).coeff g = φ (τ g⁻¹ u) := by
    simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, MonoidAlgebra.coeff_sum,
      MonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.single_apply]
    rw [Finset.sum_eq_single g (fun _ _ hhg ↦ ite_eq_right_iff.mpr fun hgh ↦ False.elim (hhg hgh))
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ g)))]
    simp
  exact
    { toFun := toFun
      invFun := fun φ ↦ (invLin φ).intertwiningMap_of_isIntertwiningMap _ _ (hinv_inter φ)
      left_inv := fun f ↦ by
        apply IntertwiningMap.ext; ext u g
        change (invLin (toFun f) u).coeff g = (f u).coeff g
        rw [hcoeff_inv]
        have hf := congrArg (fun z : K[G] ↦ z.coeff 1)
          (IntertwiningMap.isIntertwining τ (leftRegular K G) f g⁻¹ u)
        simpa [toFun, coeff_ofMulAction] using hf
      right_inv := fun φ ↦ by
        ext u; change (invLin φ u).coeff 1 = φ u
        rw [hcoeff_inv, inv_one, map_one, one_apply_eq_self]
      map_add' := fun _ _ ↦ by ext u; simp [toFun]
      map_smul' := fun _ _ ↦ by ext u; simp [toFun] }

@[simp]
theorem intertwiningMapLeftRegularEquivDual_apply
    {K G U : Type*} [Field K] [Group G] [Fintype G] [AddCommGroup U] [Module K U]
    (τ : Representation K G U) (f : IntertwiningMap τ (leftRegular K G)) (u : U) :
    intertwiningMapLeftRegularEquivDual τ f u = (f u).coeff 1 := by rfl

@[simp]
theorem intertwiningMapLeftRegularEquivDual_symm_apply
    {K G U : Type*} [Field K] [Group G] [Fintype G] [AddCommGroup U] [Module K U]
    (τ : Representation K G U) (φ : Module.Dual K U) (u : U) :
    (intertwiningMapLeftRegularEquivDual τ).symm φ u =
      ∑ g : G, MonoidAlgebra.single g (φ (τ g⁻¹ u)) := by rfl

/-- For any finite group $G$ and any $K$-representation $\tau$ on $U$,
$\dim_K \mathrm{Hom}_G(\tau, K[G]) = \dim_K U$. -/
theorem finrank_intertwiningMap_leftRegular
    {K G U : Type*} [Field K] [Group G] [Finite G]
    [AddCommGroup U] [Module K U] (τ : Representation K G U) :
    Module.finrank K (IntertwiningMap τ (leftRegular K G)) = Module.finrank K U := by
  have := Fintype.ofFinite G
  rw [(intertwiningMapLeftRegularEquivDual τ).finrank_eq, Subspace.dual_finrank_eq]

/-- **Spin coinvariant sum rule at $t = 1$.** Evaluating $P_{\rho, \beta, \sigma}$ at $1$ yields
$\dim_K \mathrm{Hom}_G(\sigma, B \otimes_K \mathrm{Coinv}_K(\rho))$. -/
theorem eval_one_spinFakeDegreePoly_eq_finrank_intertwiningMap_coinvariantAlgebra
    {K G V B W : Type*} [Field K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (β : Representation K G B) (σ : Representation K G W) :
    (spinFakeDegreePoly ρ β σ).eval 1 =
      Module.finrank K (IntertwiningMap σ (β.tprod ρ.coinvariantAlgebra)) := by
  rw [spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod ρ β σ,
    ρ.eval_one_fakeDegreePoly_eq_finrank_intertwiningMap_coinvariantAlgebra (β.dual.tprod σ),
    ← (intertwiningMapTprodEquivDualTprod β σ ρ.coinvariantAlgebra).finrank_eq]

/-- **Hilbert sum rule at $t = 1$ (faithful case).** Over a field $K$ of characteristic zero, if
$\rho$ is faithful and $\mathrm{Sym}_K(V)$ is flat over $\mathrm{Sym}_K(V)^G$, then
$P_{\rho, \beta, \sigma}(1) = (\dim_K B)(\dim_K W)$. -/
theorem eval_one_spinFakeDegreePoly_eq_mul_finrank
    {K G V B W : Type*} [Field K] [CharZero K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) [Module.Flat ρ.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hρ : Function.Injective ρ) (β : Representation K G B) (σ : Representation K G W) :
    (spinFakeDegreePoly ρ β σ).eval 1 = Module.finrank K B * Module.finrank K W := by
  rw [spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod ρ β σ,
    ρ.eval_one_fakeDegreePoly_eq_finrank_intertwiningMap_leftRegular hρ (β.dual.tprod σ),
    finrank_intertwiningMap_leftRegular, Module.finrank_tensorProduct, Subspace.dual_finrank_eq]

private lemma character_leftRegular {K H : Type*} [Field K] [Group H] [Fintype H]
    [DecidableEq H] (h : H) :
    (leftRegular K H).character h = if h = 1 then (Fintype.card H : K) else 0 := by
  let b := MonoidAlgebra.basis H K
  rw [character, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  have hdiag (x : H) :
      LinearMap.toMatrix b b (leftRegular K H h) x x = if h = 1 then 1 else 0 := by
    rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, ofMulAction_single, smul_eq_mul]
    change (MonoidAlgebra.single (h * x) (1 : K)).coeff x = _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h1 : h = 1
    · simp [h1]
    · have hne : h * x ≠ x := fun heq ↦
        h1 (mul_right_cancel (b := x) (by rw [one_mul]; exact heq))
      simp [h1, hne]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  split_ifs <;> simp

/-- **Hilbert sum rule at $t = 1$ (double-cover spin case).** Over a field $K$ of characteristic
zero, let `θ : G →* H` be a double cover with kernel `{1, z}` (`z ≠ 1`), let `ρ₀` be a faithful
representation of `H` with `Sym(V)` flat over `Sym(V)^H`, and let `β`, `σ` be spin representations
of `G` changing sign under `z`. Then $P_{\rho_0 \circ \theta, \beta, \sigma}(1) =
(\dim_K B)(\dim_K W)$. -/
theorem eval_one_spinFakeDegreePoly_comp_doubleCover
    {K G H V B W : Type*} [Field K] [CharZero K] [Group G] [Finite G] [Group H] [Finite H]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (θ : G →* H) (hθ : Function.Surjective θ) (z : G) (hz1 : z ≠ 1) (hθz : θ z = 1)
    (hker : ∀ g : G, θ g = 1 → g = 1 ∨ g = z)
    (ρ₀ : Representation K H V)
    [Module.Flat ρ₀.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hρ₀ : Function.Injective ρ₀)
    (β : Representation K G B) (σ : Representation K G W)
    (hσz : ∀ g : G, σ.character (z * g) = -σ.character g)
    (hβz : ∀ g : G, β.character (z * g) = -β.character g) :
    (spinFakeDegreePoly (ρ₀.comp θ) β σ).eval 1 = Module.finrank K B * Module.finrank K W := by
  classical
  have := Fintype.ofFinite G; have := Fintype.ofFinite H
  let ρ : Representation K G V := ρ₀.comp θ
  let τH : Representation K G (SymmetricAlgebra K V ⧸ ρ₀.symmetricAlgebraHilbertIdeal) :=
    ρ₀.coinvariantAlgebra.comp θ
  let τReg : Representation K G K[H] := (leftRegular K H).comp θ
  have hI : ρ.symmetricAlgebraHilbertIdeal = ρ₀.symmetricAlgebraHilbertIdeal := by
    rw [symmetricAlgebraHilbertIdeal_eq_span, symmetricAlgebraHilbertIdeal_eq_span,
      symmetricAlgebraInvariants_comp_of_surjective ρ₀ θ hθ]
  have hcoinv_equiv : ρ.coinvariantAlgebra.Equiv τH := by
    let eQ := (Ideal.quotientEquivAlgOfEq K hI).toLinearEquiv
    refine Representation.Equiv.mk eQ fun g ↦ LinearMap.ext fun x ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change eQ (ρ.coinvariantAlgebra g (Ideal.Quotient.mk _ p)) = τH g (eQ (Ideal.Quotient.mk _ p))
    rw [coinvariantAlgebra_mk]
    change eQ (Ideal.Quotient.mk _ (ρ.symmetricAlgebra g p)) =
      ρ₀.coinvariantAlgebra (θ g) (eQ (Ideal.Quotient.mk _ p))
    rw [symmetricAlgebra_comp_apply]
    change (Ideal.quotientEquivAlgOfEq K hI) (Ideal.Quotient.mk _ (ρ₀.symmetricAlgebra (θ g) p)) =
      ρ₀.coinvariantAlgebra (θ g) ((Ideal.quotientEquivAlgOfEq K hI) (Ideal.Quotient.mk _ p))
    rw [Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientEquivAlgOfEq_mk, coinvariantAlgebra_mk]
  obtain ⟨eReg⟩ := ρ₀.nonempty_equiv_coinvariantAlgebra_leftRegular hρ₀
  let eRegComp : τH.Equiv τReg := Representation.Equiv.mk eReg.toLinearEquiv fun g ↦
    LinearMap.ext fun x ↦ IntertwiningMap.isIntertwining _ _ eReg.toIntertwiningMap (θ g) x
  rw [eval_one_spinFakeDegreePoly_eq_finrank_intertwiningMap_coinvariantAlgebra ρ β σ,
    (intertwiningMapTprodEquivDualTprod β σ ρ.coinvariantAlgebra).finrank_eq,
    (IntertwiningMap.congrLinearEquiv (Representation.Equiv.refl (β.dual.tprod σ))
      (hcoinv_equiv.trans eRegComp)).finrank_eq]
  apply Nat.cast_injective (R := K)
  have : Invertible (Nat.card G : K) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero))
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank (ρ := β.dual.tprod σ) (σ := τReg),
    Nat.card_eq_fintype_card]
  have hchar_reg (g : G) : τReg.character g = if θ g = 1 then (Fintype.card H : K) else 0 := by
    simpa [τReg, character] using character_leftRegular (K := K) (θ g)
  have hsum : ∑ g : G, τReg.character g * (β.dual.tprod σ).character g⁻¹ =
      τReg.character 1 * (β.dual.tprod σ).character 1⁻¹ +
        τReg.character z * (β.dual.tprod σ).character z⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({1, z} : Finset G)), Finset.sum_pair hz1.symm]
    intro g _ hnot
    have hθne : θ g ≠ 1 := fun h1 ↦
      (hker g h1).elim (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))
    rw [hchar_reg g, ite_eq_right hθne, zero_mul]
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (doubleCover_mul_self_eq_one θ hz1 hθz hker)
  have hcardG : (Fintype.card G : K) = 2 * (Fintype.card H : K) := by
    rw [card_doubleCover_eq_two_mul θ hθ hz1 hθz hker, Nat.cast_mul, Nat.cast_ofNat]
  have hchar1 : (β.dual.tprod σ).character 1 =
      (Module.finrank K B : K) * (Module.finrank K W : K) := by
    rw [char_tensor, Pi.mul_apply, char_dual, inv_one, char_one, char_one]
  have hcharz : (β.dual.tprod σ).character z =
      (Module.finrank K B : K) * (Module.finrank K W : K) := by
    rw [char_tensor, Pi.mul_apply, char_dual, hzinv,
      show β.character z = -β.character 1 by simpa using hβz 1,
      show σ.character z = -σ.character 1 by simpa using hσz 1,
      neg_mul_neg, char_one, char_one]
  have hHne : (Fintype.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, inv_one, hzinv, hchar_reg 1, map_one, ite_eq_left rfl, hchar_reg z, ite_eq_left hθz,
    hchar1, hcharz, hcardG, Nat.cast_mul]
  field_simp; ring

end SpinSumRule

/-! ### Non-Vacuity and Sharpness Witnesses -/

section SpinWitnesses

private lemma ps_eq_inv_mul_of_poly_mul {p q r : Polynomial ℚ}
    (hq0 : q.coeff 0 ≠ 0) (hpq : p * q = r) :
    (p : PowerSeries ℚ) = (q : PowerSeries ℚ)⁻¹ * (r : PowerSeries ℚ) := by
  have hc0 : PowerSeries.constantCoeff (q : PowerSeries ℚ) ≠ 0 := by
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using hq0
  have hps : (p : PowerSeries ℚ) * (q : PowerSeries ℚ) = (r : PowerSeries ℚ) := by
    simpa only [map_mul, Polynomial.coeToPowerSeries.ringHom_apply] using
      congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hpq
  calc (p : PowerSeries ℚ)
      = ((p : PowerSeries ℚ) * (q : PowerSeries ℚ)) * (q : PowerSeries ℚ)⁻¹ := by
        rw [mul_assoc, mul_comm (q : PowerSeries ℚ), PowerSeries.inv_mul_cancel _ hc0, mul_one]
    _ = (q : PowerSeries ℚ)⁻¹ * (r : PowerSeries ℚ) := by rw [hps, mul_comm]

private lemma coe_one_sub_X_pow_rat (k : ℕ) :
    ((1 - Polynomial.X ^ k : Polynomial ℚ) : PowerSeries ℚ) = 1 - PowerSeries.X ^ k := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_one, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private noncomputable def cyclicTwoDualTprodEquiv : (Module.Dual ℚ ℚ ⊗[ℚ] ℚ) ≃ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.rid ℚ (Module.Dual ℚ ℚ)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ)

private lemma cyclicTwoDualTprodEquiv_tmul (φ : Module.Dual ℚ ℚ) (x : ℚ) :
    cyclicTwoDualTprodEquiv (φ ⊗ₜ[ℚ] x) = x * φ 1 := by simp [cyclicTwoDualTprodEquiv]

private lemma cyclicTwoSign_inv (g : Multiplicative (ZMod 2)) :
    TauCeti.cyclicTwoSign ℚˣ g⁻¹ = TauCeti.cyclicTwoSign ℚˣ g := by
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · simp
  · rw [show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) by decide]

/-- Non-vacuity witness: for the reflection representation `ρ` of $C_2$ on $\mathbb{Q}$,
`spinFakeDegreePoly ρ ρ (trivial ℚ _ ℚ) = X`. -/
theorem spinFakeDegreePoly_cyclicTwoSign_self_trivial :
    spinFakeDegreePoly (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ))
      (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ))
      (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ) = Polynomial.X := by
  let ρ := ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)
  rw [spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod ρ ρ
    (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ)]
  let e : (ρ.dual.tprod (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ)).Equiv ρ :=
    Representation.Equiv.mk cyclicTwoDualTprodEquiv fun g ↦ by
      apply _root_.TensorProduct.ext'; intro φ c
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tprod_apply,
        _root_.TensorProduct.map_tmul, trivial_apply, dual_apply, Module.Dual.transpose_apply,
        cyclicTwoDualTprodEquiv_tmul, ρ, ofLinearCharacter_apply, cyclicTwoSign_inv]
      have h1 : φ (((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * (1 : ℚ)) =
          ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * φ 1 := by
        simpa [smul_eq_mul] using map_smul φ ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) (1 : ℚ)
      change c * φ (((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * 1) =
        ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * (c * φ 1); rw [h1]; ring
  have hfg : ρ.fakeDegreePoly
      (ρ.dual.tprod (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ)) =
      ρ.fakeDegreePoly ρ := by
    rw [fakeDegreePoly_def, fakeDegreePoly_def]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(IntertwiningMap.congrLinearEquiv e (Representation.Equiv.refl _)).finrank_eq]
  rw [hfg]; exact fakeDegreePoly_cyclicTwoSign_self

/-- Non-vacuity witness: for the reflection representation `ρ` of $C_2$ on $\mathbb{Q}$,
`spinFakeDegreePoly ρ ρ ρ = 1`. -/
theorem spinFakeDegreePoly_cyclicTwoSign_self_self :
    spinFakeDegreePoly (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ))
      (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ))
      (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)) = 1 := by
  let ρ := ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)
  rw [spinFakeDegreePoly_eq_fakeDegreePoly_dual_tprod ρ ρ ρ]
  let e : (ρ.dual.tprod ρ).Equiv (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ) :=
    Representation.Equiv.mk cyclicTwoDualTprodEquiv fun g ↦ by
      apply _root_.TensorProduct.ext'; intro φ x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tprod_apply,
        _root_.TensorProduct.map_tmul, trivial_apply, dual_apply, Module.Dual.transpose_apply,
        cyclicTwoDualTprodEquiv_tmul, ρ, ofLinearCharacter_apply, cyclicTwoSign_inv]
      have h1 : φ (((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * (1 : ℚ)) =
          ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * φ 1 := by
        simpa [smul_eq_mul] using map_smul φ ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) (1 : ℚ)
      have hmul : ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) *
          ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) = 1 := by
        rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;> norm_num
      change (((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * x) *
          φ (((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * 1) = x * φ 1
      rw [h1, show (((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * x) *
          (((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) * φ 1) =
          (((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ) *
            ((TauCeti.cyclicTwoSign ℚˣ g : ℚˣ) : ℚ)) * (x * φ 1) by ring, hmul, one_mul]
  have hfg : ρ.fakeDegreePoly (ρ.dual.tprod ρ) =
      ρ.fakeDegreePoly (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ) := by
    rw [fakeDegreePoly_def, fakeDegreePoly_def]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(IntertwiningMap.congrLinearEquiv e (Representation.Equiv.refl _)).finrank_eq]
  rw [hfg]; exact fakeDegreePoly_cyclicTwoSign_trivial

/-- Even-rank palindromicity witness (`n = 2`, `d = [2, 4]`, `N = 4`) via
`PaperLib.Polynomial.isReciprocalAt_of_mul_reverse_charpoly_sum`:
$(1 + X)(1 + X + X^2 + X^3) = (1 - X)^{-2} (1 - X^2)(1 - X^4)$ is reciprocal at degree $4$. -/
theorem isReciprocalAt_four_witness_rat :
    ((1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) :
        Polynomial ℚ).IsReciprocalAt 4 := by
  let d : Fin 2 → ℕ := ![2, 4]; have hd : ∀ i, 0 < d i := by decide
  have hN : ∑ i : Fin 2, (d i - 1) = 4 := by decide
  rw [← hN]
  refine PaperLib.Polynomial.isReciprocalAt_of_mul_reverse_charpoly_sum d hd ({()} : Finset Unit)
    (fun _ ↦ (1 : ℚ)) (fun _ ↦ (1 - Polynomial.X) ^ 2) ?_
    (fun _ _ ↦ by simp [sq, Polynomial.coeff_mul])
    (fun _ _ ↦ by simpa using (Polynomial.isReciprocalAt_one_sub_X_sq (R := ℚ)).reflect_eq) ?_ ?_
  · intro _ _; have h1 : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    exact Polynomial.natDegree_pow_le.trans (by omega)
  · rw [hN]; have h1 : (1 + Polynomial.X : Polynomial ℚ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    have h2 :
        (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℚ).natDegree ≤ 3 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le (h1.trans (by omega)) ((Polynomial.natDegree_X_pow_le 2).trans (by omega))))
        (Polynomial.natDegree_X_pow_le 3))
    exact Polynomial.natDegree_mul_le.trans (by omega)
  · simp only [Finset.sum_singleton, one_smul, Fin.prod_univ_two, d, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine (ps_eq_inv_mul_of_poly_mul
      (p := (1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3))
      (q := (1 - Polynomial.X) ^ 2) (r := (1 - Polynomial.X ^ 2) * (1 - Polynomial.X ^ 4))
      (by simp [sq, Polynomial.coeff_mul]) (by ring)).trans (congrArg _ ?_)
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      coe_one_sub_X_pow_rat, coe_one_sub_X_pow_rat]

/-- Odd-rank palindromicity witness (`n = 1`, `d = [2]`, `N = 1`) via
`PaperLib.Polynomial.isReciprocalAt_of_mul_reverse_charpoly_sum`:
$1 + X = (1 - X)^{-1} (1 - X^2)$ is reciprocal at degree $1$, exercising the $(-1)^1$ sign
cancellation in odd rank. -/
theorem isReciprocalAt_one_odd_rank_witness_rat :
    (1 + Polynomial.X : Polynomial ℚ).IsReciprocalAt 1 := by
  let d : Fin 1 → ℕ := ![2]; have hd : ∀ i, 0 < d i := by decide
  have hN : ∑ i : Fin 1, (d i - 1) = 1 := by decide
  have hdegP : (1 + Polynomial.X : Polynomial ℚ).natDegree ≤ ∑ i : Fin 1, (d i - 1) :=
    hN.symm ▸ (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  refine hN ▸ PaperLib.Polynomial.isReciprocalAt_of_mul_reverse_charpoly_sum d hd
    ({()} : Finset Unit) (fun _ ↦ (1 : ℚ)) (fun _ ↦ (1 - Polynomial.X : Polynomial ℚ))
    (fun _ _ ↦ (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le))
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by
      simpa only [pow_one] using PaperLib.Polynomial.reflect_one_sub_X_pow (R := ℚ) one_pos)
    hdegP ?_
  simp only [Finset.sum_singleton, one_smul, Fin.prod_univ_one, d, Matrix.cons_val_zero]
  exact (ps_eq_inv_mul_of_poly_mul (p := 1 + Polynomial.X) (q := 1 - Polynomial.X)
    (r := 1 - Polynomial.X ^ 2) (by simp) (by ring)).trans (congrArg _ (coe_one_sub_X_pow_rat 2))

/-- Sharpness counterexample: dropping the determinant-$1$ (evenness) condition breaks
palindromicity. For $n = 1$ and $T = -\mathrm{id}$ ($\det T = -1$), $\det(1 - X T) = 1 + X$
satisfies $(1 + X)^{-1}(1 - X^2) = 1 - X$, yet $1 - X$ is not reciprocal at degree $1$. -/
theorem not_isReciprocalAt_one_sub_X_rat :
    ((1 - Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) =
        ((1 + Polynomial.X : Polynomial ℚ) : PowerSeries ℚ)⁻¹ * (1 - PowerSeries.X ^ 2) ∧
      ¬ (1 - Polynomial.X : Polynomial ℚ).IsReciprocalAt 1 := by
  refine ⟨(ps_eq_inv_mul_of_poly_mul (p := 1 - Polynomial.X) (q := 1 + Polynomial.X)
    (r := 1 - Polynomial.X ^ 2) (by simp) (by ring)).trans
    (congrArg _ (coe_one_sub_X_pow_rat 2)), fun h ↦ ?_⟩
  have hc := h.coeff_sub (k := 0) (Nat.zero_le 1); simp [Polynomial.coeff_one] at hc; norm_num at hc

end SpinWitnesses
end PaperLib.Representation
