module

public import PaperLib.NumberTheory.ArithmeticFunction.MinkowskiNumber.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Finite Subgroups of $\mathrm{GL}_m(\mathbb{Q})$ and Rational-Trace Representations

This module proves the Minkowski--Schur--Serre divisibility theorem: for any field $K$ of
characteristic zero, any finite group $G$, and any faithful representation
$\rho : G \to \mathrm{GL}_m(K)$ whose traces lie in $\mathbb{Q}$, $|G|$ divides the Minkowski
number $M(m)$, together with specializations to $\mathrm{GL}_m(\mathbb{Q})$,
$\mathrm{GL}_m(\mathbb{Z})$, and automorphisms of finitely generated free $\mathbb{Z}$-modules,
and dihedral sharpness witnesses in $\mathrm{GL}_2(\mathbb{Z})$.

## Main results

- `PaperLib.Nat.two_mul_sub_one_le_padicValNat_minkowskiNumber`,
  `PaperLib.Nat.padicValNat_factorial_add_mul_le_minkowskiNumber`: cyclic and imprimitive $p$-group
  Minkowski valuation bounds.
- `PaperLib.Nat.totient_le_finrank_of_aeval_cyclotomic_eq_zero`: cyclotomic degree bound
  $\varphi(n) \le \dim_K W$ under rational power traces.
- `PaperLib.Nat.card_dvd_minkowskiNumber_of_linearEquiv_rational_trace`,
  `PaperLib.Nat.card_dvd_minkowskiNumber_of_rational_trace`: Minkowski--Schur--Serre theorem in
  vector-space and matrix forms.
- `PaperLib.Nat.card_dvd_minkowskiNumber_of_injective_GL_rat`,
  `PaperLib.Nat.card_dvd_minkowskiNumber_of_subgroup_GL_rat`,
  `PaperLib.Nat.card_dvd_minkowskiNumber_of_injective_GL_int`,
  `PaperLib.Nat.card_dvd_minkowskiNumber_of_subgroup_GL_int`,
  `PaperLib.Nat.card_dvd_minkowskiNumber_of_linearEquiv_int`: $\mathbb{Q}$- and
  $\mathbb{Z}$-specializations.
- `PaperLib.Nat.exists_subgroup_GL_int_two_card_eight`,
  `PaperLib.Nat.exists_subgroup_GL_int_two_card_twelve`,
  `PaperLib.Nat.lcm_eight_twelve_eq_minkowskiNumber_two`,
  `PaperLib.Nat.setLcm_card_subgroup_GL_int_two`: $D_4$/$D_6$ sharpness witnesses in
  $\mathrm{GL}_2(\mathbb{Z})$.

## References

- H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. **101**
  (1887), 196--202, DOI `10.1515/crll.1887.101.196`.
- J.-P. Serre, *Linear Representations of Finite Groups*, Springer, 1977,
  DOI `10.1007/978-1-4684-9458-7`.
- S. Friedland, *The maximal orders of finite subgroups in $\mathrm{GL}_n(\mathbb{Q})$*,
  Proc. Amer. Math. Soc. **125** (1997), 3519--3526, DOI `10.1090/s0002-9939-97-04283-4`.
- C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  AMS Chelsea, 2006, DOI `10.1090/chel/356`.
-/

public section

open Finset Matrix Polynomial

/-! ### Arithmetic helpers for cyclic and imprimitive bounds -/

private lemma padicValNat_eq_factorization {p n : ℕ} [hp : Fact p.Prime] :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def n hp.out]

private lemma padicValNat_le_of_dvd {p a b : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0)
    (hdvd : a ∣ b) : padicValNat p a ≤ padicValNat p b := by
  simpa only [padicValNat_eq_factorization] using (Nat.factorization_le_iff_dvd ha hb).mpr hdvd p

private lemma padicValNat_mul_eq {p a b : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp only [padicValNat_eq_factorization, Nat.factorization_mul ha hb, Finsupp.add_apply]

private lemma two_mul_sub_one_le_geom_sum {p c : ℕ} (hp : 2 ≤ p) (hc : 1 ≤ c) :
    2 * c - 1 ≤ ∑ j ∈ Finset.range c, p ^ j := by
  induction c with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]; by_cases hk : k = 0
    · subst hk; simp
    · have := ih (by omega)
      have : p ≤ p ^ k := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k)
      omega

private lemma le_pow_pred_of_two_le {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) : n ≤ p ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have := ih (by omega); have := Nat.one_le_pow (k - 1) p (by omega)
      have hpow : 2 * p ^ (k - 1) ≤ p ^ k := by
        rw [show k = (k - 1) + 1 by omega, pow_succ']; exact Nat.mul_le_mul_right _ hp
      simpa [Nat.add_sub_cancel] using le_trans (by omega : k + 1 ≤ 2 * p ^ (k - 1)) hpow

/-- Cyclic $p$-group arithmetic Minkowski bound: if $c \ge 1$ and $(p - 1) p^{c - 1} \le m$, then
$2c - 1 \le v_p(M(m))$. -/
theorem PaperLib.Nat.two_mul_sub_one_le_padicValNat_minkowskiNumber {p c m : ℕ} [hp : Fact p.Prime]
    (hc : 1 ≤ c) (hm : (p - 1) * p ^ (c - 1) ≤ m) :
    2 * c - 1 ≤ padicValNat p (PaperLib.Nat.minkowskiNumber m) := by
  rw [PaperLib.Nat.padicValNat_minkowskiNumber, PaperLib.Nat.minkowskiExponent_def]
  have hp2 : 2 ≤ p := hp.out.two_le
  have hcm : c ≤ m + 1 := by
    have := le_pow_pred_of_two_le hp2 hc
    have := Nat.le_mul_of_pos_left (p ^ (c - 1)) (show 0 < p - 1 by omega); omega
  calc 2 * c - 1 ≤ ∑ j ∈ Finset.range c, p ^ j := two_mul_sub_one_le_geom_sum hp2 hc
    _ = ∑ i ∈ Finset.range c, p ^ (c - 1 - i) := (Finset.sum_range_reflect (p ^ ·) c).symm
    _ ≤ ∑ i ∈ Finset.range c, m / ((p - 1) * p ^ i) := Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [Nat.le_div_iff_mul_le (mul_pos (by omega) (pow_pos hp.out.pos i)),
          show p ^ (c - 1 - i) * ((p - 1) * p ^ i) = (p - 1) * p ^ (c - 1) by
            rw [← mul_assoc, mul_comm (p ^ (c - 1 - i)), mul_assoc, ← pow_add,
              show c - 1 - i + i = c - 1 by omega]]; exact hm
    _ ≤ ∑ i ∈ Finset.range (m + 1), m / ((p - 1) * p ^ i) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hcm)

/-- Imprimitive wreath-product Minkowski valuation bound: for $k \ge 1$ and $d \ge 1$,
$v_p(k!) + k \, v_p(M(d)) \le v_p(M(kd))$. -/
theorem PaperLib.Nat.padicValNat_factorial_add_mul_le_minkowskiNumber {p k d : ℕ}
    [hp : Fact p.Prime] (hk : 1 ≤ k) (hd : 1 ≤ d) :
    padicValNat p (Nat.factorial k) + k * padicValNat p (PaperLib.Nat.minkowskiNumber d) ≤
      padicValNat p (PaperLib.Nat.minkowskiNumber (k * d)) := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  set qd := d / (p - 1); set qm := (k * d) / (p - 1)
  have hkq : k * qd ≤ qm := (Nat.le_div_iff_mul_le hp1).mpr <| by
    rw [mul_assoc]; exact Nat.mul_le_mul_left k (Nat.div_mul_le_self d (p - 1))
  rw [PaperLib.Nat.padicValNat_minkowskiNumber_eq_add_factorial p d,
    PaperLib.Nat.padicValNat_minkowskiNumber_eq_add_factorial p (k * d)]
  change padicValNat p (Nat.factorial k) + k * (qd + padicValNat p (Nat.factorial qd)) ≤
    qm + padicValNat p (Nat.factorial qm)
  by_cases hqd : qd = 0
  · simp only [hqd, Nat.factorial_zero, padicValNat_eq_factorization, Nat.factorization_one,
      Finsupp.zero_apply, add_zero, mul_zero]; rw [← padicValNat_eq_factorization]
    exact le_trans (le_trans (PaperLib.Nat.padicValNat_factorial_le_div_pred p hk)
      (Nat.div_le_div_right (le_trans (Nat.sub_le k 1) (Nat.le_mul_of_pos_right k hd))))
      (Nat.le_add_right _ _)
  · have hfac1 : padicValNat p (Nat.factorial k) + k * padicValNat p (Nat.factorial qd) ≤
        padicValNat p (Nat.factorial (k * qd)) := by
      have hle := padicValNat_le_of_dvd (p := p)
        (mul_ne_zero (Nat.factorial_ne_zero k) (pow_ne_zero k (Nat.factorial_ne_zero qd)))
        (Nat.factorial_ne_zero (k * qd))
        (PaperLib.Nat.factorial_mul_pow_dvd_factorial_mul (Nat.one_le_iff_ne_zero.mpr hqd))
      simpa only [padicValNat_eq_factorization, Nat.factorization_mul (Nat.factorial_ne_zero k)
        (pow_ne_zero k (Nat.factorial_ne_zero qd)), Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul] using hle
    have hfac2 := padicValNat_le_of_dvd (p := p) (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      (Nat.factorial_dvd_factorial hkq)
    linarith [add_le_add hkq (le_trans hfac1 hfac2)]

/-! ### Cyclotomic rational-trace degree bound -/

private lemma exists_rat_esymm_of_forall_rat_psum {L : Type*} [Field L] [CharZero L]
    {d : ℕ} (α : Fin d → L)
    (hpsum : ∀ k : ℕ, 1 ≤ k → ∃ q : ℚ, (∑ i : Fin d, (α i) ^ k) = (q : L)) :
    ∀ k : ℕ, ∃ q : ℚ, MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) L k) = (q : L) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, by simp⟩
    · have hnewton := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum (Fin d) L k)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnewton
      have hterm : ∀ a ∈ (Finset.antidiagonal k).filter (fun a ↦ a.1 < k),
          ∃ q : ℚ, (-1 : L) ^ a.1 * MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) L a.1) *
            MvPolynomial.aeval α (MvPolynomial.psum (Fin d) L a.2) = (q : L) := fun a ha ↦ by
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        obtain ⟨q₁, hq₁⟩ := ih a.1 ha.2; obtain ⟨q₂, hq₂⟩ := hpsum a.2 (by omega)
        refine ⟨(-1 : ℚ) ^ a.1 * q₁ * q₂, ?_⟩
        rw [hq₁, show MvPolynomial.aeval α (MvPolynomial.psum (Fin d) L a.2) =
          ∑ i : Fin d, (α i) ^ a.2 by simp [MvPolynomial.psum], hq₂]; push_cast; rfl
      choose f hf using hterm
      rw [show ∑ a ∈ (Finset.antidiagonal k).filter (fun a ↦ a.1 < k),
            (-1 : L) ^ a.1 * MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) L a.1) *
              MvPolynomial.aeval α (MvPolynomial.psum (Fin d) L a.2) =
            ((∑ a ∈ ((Finset.antidiagonal k).filter (fun a ↦ a.1 < k)).attach,
              f a.1 a.2 : ℚ) : L) by
          rw [← Finset.sum_attach]; push_cast; exact Finset.sum_congr rfl fun a _ ↦ hf a.1 a.2]
        at hnewton
      refine ⟨(-1 : ℚ) ^ (k + 1) *
        (∑ a ∈ ((Finset.antidiagonal k).filter (fun a ↦ a.1 < k)).attach, f a.1 a.2) / k, ?_⟩
      have hkL : (k : L) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      apply mul_left_cancel₀ hkL; rw [hnewton]; push_cast; field_simp [hkL]

private lemma exists_eigenbasis_of_isSemisimple {L : Type*} [Field L] [IsAlgClosed L] {d : ℕ}
    {TL : Module.End L (Fin d → L)} (hss : TL.IsSemisimple) :
    ∃ (b : Module.Basis (Fin d) L (Fin d → L)) (α : Fin d → L),
      ∀ i : Fin d, TL (b i) = α i • b i := by
  classical
  let ι := Σ μ : TL.Eigenvalues, Fin (Module.finrank L (TL.eigenspace μ))
  let bμ := fun μ : TL.Eigenvalues ↦ Module.finBasis L (TL.eigenspace μ)
  have hspan' : ⨆ μ : TL.Eigenvalues, TL.eigenspace μ = ⊤ := by
    rw [← hss.iSup_eigenspace_eq_top]
    refine le_antisymm (iSup_le fun μ ↦ le_iSup _ (μ : L)) (iSup_le fun μ ↦ ?_)
    by_cases hμ : TL.eigenspace μ = ⊥
    · simp [hμ]
    · exact le_iSup (fun ν : TL.Eigenvalues ↦ TL.eigenspace ν) ⟨μ, hμ⟩
  have hspan_bμ : ∀ μ : TL.Eigenvalues,
      Submodule.span L (Set.range (fun i ↦ (bμ μ i : Fin d → L))) = TL.eigenspace μ := fun μ ↦ by
    rw [show Submodule.span L (Set.range (fun i ↦ (bμ μ i : Fin d → L))) =
      Submodule.map (TL.eigenspace μ).subtype (Submodule.span L (Set.range (bμ μ))) by
      rw [Submodule.map_span, ← Set.range_comp]; rfl, (bμ μ).span_eq, Submodule.map_subtype_top]
  let bEig : Module.Basis ι L (Fin d → L) := Module.Basis.mk
    (linearIndependent_iUnion_finite (f := fun μ i ↦ (bμ μ i : Fin d → L))
      (fun μ ↦ (bμ μ).linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _))
      (fun _ _ _ hμt ↦ by
        simp_rw [hspan_bμ]
        exact (TL.eigenspaces_iSupIndep.comp Subtype.coe_injective).disjoint_biSup hμt))
    (hspan' ▸ iSup_le fun μ ↦ hspan_bμ μ ▸ Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨⟨μ, i⟩, hi⟩)
  have : Finite ι := Module.Finite.finite_basis bEig
  let e : Fin d ≃ ι := (Finite.equivFinOfCardEq (by
    simpa [Module.finrank_fin_fun] using (Module.finrank_eq_nat_card_basis bEig).symm)).symm
  refine ⟨bEig.reindex e.symm, fun i ↦ ((e i).1 : L), fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  exact Module.End.mem_eigenspace_iff.mp (by simp [bEig] : bEig (e i) ∈ TL.eigenspace (e i).1)

/-- Cyclotomic degree lower bound under rational traces: if $T \in \mathrm{End}_K(W)$ on a
nonzero finite-dimensional characteristic-zero vector space $W$ satisfies $\Phi_n(T) = 0$ ($n > 0$)
and $\mathrm{tr}_K(T^k) \in \mathbb{Q}$ for all $k \in \mathbb{N}$, then $\varphi(n) \le \dim_K W$.
-/
theorem PaperLib.Nat.totient_le_finrank_of_aeval_cyclotomic_eq_zero {K W : Type*} [Field K]
    [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {n : ℕ} (hn : 0 < n) (hW : 0 < Module.finrank K W) (T : Module.End K W)
    (hcyc : Polynomial.aeval T (Polynomial.cyclotomic n K) = 0)
    (htr : ∀ k : ℕ, ∃ q : ℚ, LinearMap.trace K W (T ^ k) = (q : K)) :
    Nat.totient n ≤ Module.finrank K W := by
  classical
  let L := AlgebraicClosure K; let d := Module.finrank K W; let bK := Module.finBasis K W
  let M : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix bK bK T
  let ML : Matrix (Fin d) (Fin d) L := M.map (algebraMap K L)
  let TL : Module.End L (Fin d → L) := Matrix.toLin' ML
  have hcyc_TL : Polynomial.aeval TL (Polynomial.cyclotomic n L) = 0 := by
    have hM := Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv bK).toAlgHom T
      (Polynomial.cyclotomic n K)
    rw [hcyc, map_zero] at hM
    have hM0 : Polynomial.aeval M (Polynomial.cyclotomic n K) = 0 := hM
    have hML : Polynomial.aeval ML (Polynomial.cyclotomic n L) = 0 := by
      rw [← Polynomial.map_cyclotomic n (algebraMap K L), Polynomial.aeval_map_algebraMap]
      have h1 := Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId K L)) M
        (Polynomial.cyclotomic n K)
      rw [hM0, map_zero] at h1; exact h1
    have h2 := Polynomial.aeval_algHom_apply
      (Matrix.toLinAlgEquiv' (n := Fin d) (R := L)).toAlgHom ML (Polynomial.cyclotomic n L)
    rw [hML, map_zero] at h2; exact h2
  have hsep_cyc : (Polynomial.cyclotomic n L).Separable :=
    (Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero).of_dvd
      (Polynomial.cyclotomic.dvd_X_pow_sub_one n L)
  obtain ⟨b, α, hb_eig⟩ := exists_eigenbasis_of_isSemisimple
    (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep_cyc.squarefree hcyc_TL)
  have hb_pow : ∀ (k : ℕ) (i : Fin d), (TL ^ k) (b i) = (α i) ^ k • b i := fun k i ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [_root_.pow_succ', mul_apply_eq_comp, ih, map_smul, hb_eig, smul_smul, ← _root_.pow_succ]
  have hroot : ∀ i : Fin d, Polynomial.aeval (α i) (Polynomial.cyclotomic n L) = 0 := fun i ↦ by
    have hev : ∀ p : L[X], Polynomial.aeval TL p (b i) = Polynomial.aeval (α i) p • b i :=
      fun p ↦ Polynomial.induction_on' p (fun _ _ hp hq ↦ by simp [map_add, hp, hq, add_smul])
        fun _ _ ↦ by
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self, hb_pow, smul_smul,
            smul_eq_mul, mul_one]
    exact (smul_eq_zero.mp (by rw [← hev, hcyc_TL, LinearMap.zero_apply])).resolve_right
      (b.ne_zero i)
  have htr_pow : ∀ k : ℕ, ∃ q : ℚ, (∑ i : Fin d, (α i) ^ k) = (q : L) := fun k ↦ by
    obtain ⟨q, hq⟩ := htr k; refine ⟨q, ?_⟩
    have hmat : LinearMap.toMatrix b b (TL ^ k) = Matrix.diagonal (fun i ↦ (α i) ^ k) := by
      ext j i; rw [LinearMap.toMatrix_apply, hb_pow, map_smul, b.repr_self, Matrix.diagonal_apply]
      by_cases hij : j = i <;> simp [hij]
    have h1 : LinearMap.trace L (Fin d → L) (TL ^ k) = ∑ i : Fin d, (α i) ^ k := by
      rw [LinearMap.trace_eq_matrix_trace L b, hmat, Matrix.trace_diagonal]
    have hTLk : TL ^ k = Matrix.toLin' (ML ^ k) :=
      (map_pow (Matrix.toLinAlgEquiv' (n := Fin d) (R := L)) ML k).symm
    have hMLk : ML ^ k = (M ^ k).map (algebraMap K L) :=
      (map_pow (algebraMap K L).mapMatrix M k).symm
    have hMk : M ^ k = LinearMap.toMatrix bK bK (T ^ k) :=
      (map_pow (LinearMap.toMatrixAlgEquiv bK) T k).symm
    rw [← h1, hTLk, Matrix.trace_toLin'_eq, hMLk,
      show (((M ^ k).map (algebraMap K L)).trace) = algebraMap K L (M ^ k).trace by
        simp [Matrix.trace, Matrix.diag, map_sum],
      hMk, ← LinearMap.trace_eq_matrix_trace K bK, hq]; simp
  have hesymm := exists_rat_esymm_of_forall_rat_psum α (fun k _ ↦ htr_pow k)
  let f : L[X] := ∏ i : Fin d, (X - C (α i))
  have hf_deg : f.natDegree ≤ d := le_trans (Polynomial.natDegree_prod_le _ _) (by simp)
  have hf_monic : f.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hf_coeff : ∀ k : ℕ, ∃ q : ℚ, f.coeff k = (q : L) := fun k ↦ by
    by_cases hk : k ≤ d
    · have hcard : Multiset.card (Finset.univ.val.map α) = d := by simp
      have hcoeff : f.coeff k = (-1 : L) ^ (d - k) * (Finset.univ.val.map α).esymm (d - k) := by
        have h1 := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map α) (hcard.symm ▸ hk)
        rw [hcard, show (Finset.univ.val.map α).map (fun r ↦ X - C r) =
          Finset.univ.val.map (fun i ↦ X - C (α i)) by rw [Multiset.map_map]; rfl] at h1
        simpa [f, Finset.prod_eq_multiset_prod] using h1
      obtain ⟨q, hq⟩ := hesymm (d - k); refine ⟨(-1 : ℚ) ^ (d - k) * q, ?_⟩
      rw [hcoeff, ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin d) L (d - k) α, hq]
      push_cast; rfl
    · exact ⟨0, by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Rat.cast_zero]⟩
  choose c hc using hf_coeff
  let g : ℚ[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (c k)
  have hfg : g.map (algebraMap ℚ L) = f := by
    ext k; rw [Polynomial.coeff_map, show g.coeff k =
      ∑ j ∈ Finset.range (d + 1), (Polynomial.monomial j (c j)).coeff k by
        change (Polynomial.lcoeff ℚ k) g = _; simp [g]]
    by_cases hk : k ≤ d
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Polynomial.coeff_monomial, hjk])
        (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim)]; simp [hc k]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [Polynomial.coeff_monomial, show j ≠ k by omega],
        map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf_monic.ne_zero (by rw [← hfg, hg0, Polynomial.map_zero])
  have hg_deg : g.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    le_trans (Polynomial.natDegree_monomial_le (c k)) (by rw [Finset.mem_range] at hk; omega)
  let i0 : Fin d := ⟨0, hW⟩
  have hroot_g : Polynomial.aeval (α i0) g = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hfg, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp)
  have hroot_cyc_rat : Polynomial.aeval (α i0) (Polynomial.cyclotomic n ℚ) = 0 := by
    have h1 := hroot i0
    rwa [← Polynomial.map_cyclotomic n (algebraMap ℚ L), Polynomial.aeval_map_algebraMap] at h1
  have hmin_eq : minpoly ℚ (α i0) = Polynomial.cyclotomic n ℚ :=
    (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hn) hroot_cyc_rat
      (Polynomial.cyclotomic.monic n ℚ)).symm
  calc Nat.totient n = (Polynomial.cyclotomic n ℚ).natDegree :=
        (Polynomial.natDegree_cyclotomic n ℚ).symm
    _ ≤ g.natDegree := Polynomial.natDegree_le_of_dvd (hmin_eq ▸ minpoly.dvd ℚ (α i0) hroot_g) hg_ne
    _ ≤ d := hg_deg

/-! ### Idempotent trace and restriction helpers -/

private lemma isCompl_range_ker_of_idempotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {e : Module.End K V} (he : e * e = e) :
    IsCompl (LinearMap.range e) (LinearMap.ker e) := by
  have he_app : ∀ x : V, e (e x) = e x := fun x ↦ congrArg (fun f : Module.End K V ↦ f x) he
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext v; simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨fun ⟨⟨u, hu⟩, hv⟩ ↦ by rw [← hu, ← he_app u, hu, hv],
      fun hv ↦ by subst hv; exact ⟨⟨0, map_zero e⟩, map_zero e⟩⟩
  · ext v; simp only [Submodule.mem_top, iff_true]; rw [show v = e v + (v - e v) by abel]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ (by rw [LinearMap.mem_ker, map_sub, he_app, sub_self])

private lemma mapsTo_range_of_commute {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T e : Module.End K V} (hcomm : T * e = e * T) :
    ∀ x ∈ LinearMap.range e, T x ∈ LinearMap.range e := by
  rintro _ ⟨u, rfl⟩; exact ⟨T u, (congrArg (fun f : Module.End K V ↦ f u) hcomm).symm⟩

private lemma trace_restrict_range_of_idempotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {T e : Module.End K V}
    (he : e * e = e) (hcomm : T * e = e * T) :
    LinearMap.trace K (LinearMap.range e) (T.restrict (mapsTo_range_of_commute hcomm)) =
      LinearMap.trace K V (T * e) := by
  let eqv := Submodule.prodEquivOfIsCompl (LinearMap.range e) (LinearMap.ker e)
    (isCompl_range_ker_of_idempotent he)
  have hconj : eqv.conj (LinearMap.prodMap (T.restrict (mapsTo_range_of_commute hcomm))
      (0 : Module.End K (LinearMap.ker e))) = T * e := by
    apply LinearMap.ext; intro v; obtain ⟨⟨x, y⟩, rfl⟩ := eqv.surjective v
    have hx : e x.1 = x.1 := let ⟨u, hu⟩ := x.2; hu ▸ congrArg (fun f : Module.End K V ↦ f u) he
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show (eqv.symm : V →ₗ[K] _) (eqv (x, y)) = (x, y) from eqv.symm_apply_apply (x, y),
      LinearMap.prodMap_apply, LinearMap.zero_apply]
    change (T x.1 : V) + 0 = T (e (x.1 + y.1)); rw [map_add, hx, y.2, add_zero, add_zero]
  rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', map_zero, add_zero]

private lemma trace_idempotent_eq_finrank_range {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {e : Module.End K V} (he : e * e = e) :
    LinearMap.trace K V e = (Module.finrank K (LinearMap.range e) : K) := by
  have hcomm : (1 : Module.End K V) * e = e * 1 := by simp
  have htr := trace_restrict_range_of_idempotent he hcomm
  rw [one_mul, show (1 : Module.End K V).restrict (mapsTo_range_of_commute hcomm) = 1 by
    ext ⟨x, hx⟩; rfl, LinearMap.trace_one] at htr; exact htr.symm

private lemma toLinearMap_rep_mul {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (a b : G) :
    (ρ a).toLinearMap * (ρ b).toLinearMap = (ρ (a * b)).toLinearMap := by rw [map_mul]; rfl

private lemma toLinearMap_rep_one {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) : (ρ 1).toLinearMap = 1 := by rw [map_one]; rfl

private lemma rep_symm_eq_inv {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (g : G) : (ρ g).symm = ρ g⁻¹ :=
  LinearEquiv.ext fun x ↦ (ρ g).symm_apply_eq.mpr
    (show (ρ g * ρ g⁻¹) x = x by rw [← map_mul, mul_inv_cancel, map_one]; rfl).symm

private lemma finrank_range_pos_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {e : Module.End K V} (he0 : e ≠ 0) :
    0 < Module.finrank K (LinearMap.range e) :=
  Module.finrank_pos_iff.mpr <| Submodule.nontrivial_iff_ne_bot.mpr fun hbot ↦ he0 <|
    LinearMap.ext fun v ↦ by have hv : e v ∈ LinearMap.range e := ⟨v, rfl⟩; rwa [hbot] at hv

private lemma rep_comm_of_conj_eq {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) {g : G} {e : Module.End K V}
    (hconj : (ρ g).toLinearMap * e * (ρ g⁻¹).toLinearMap = e) :
    (ρ g).toLinearMap * e = e * (ρ g).toLinearMap := by
  calc (ρ g).toLinearMap * e
      = ((ρ g).toLinearMap * e * (ρ g⁻¹).toLinearMap) * (ρ g).toLinearMap := by
        rw [mul_assoc, mul_assoc, toLinearMap_rep_mul, inv_mul_cancel, toLinearMap_rep_one, mul_one]
    _ = e * (ρ g).toLinearMap := by rw [hconj]

private def subgroupRepRestrict {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (W : Submodule K V) (hinv : ∀ g x, x ∈ W → ρ g x ∈ W) :
    G →* (W ≃ₗ[K] W) where
  toFun g := LinearEquiv.ofLinearMap ((ρ g).toLinearMap.restrict (hinv g))
    ((ρ g).symm.toLinearMap.restrict fun x hx ↦ by
      change (ρ g).symm x ∈ W; rw [rep_symm_eq_inv]; exact hinv g⁻¹ x hx)
    (by ext ⟨x, hx⟩; simp) (by ext ⟨x, hx⟩; simp)
  map_one' := by ext ⟨x, hx⟩; simp
  map_mul' _ _ := by ext ⟨x, hx⟩; simp

/-! ### Finite $p$-group structure helpers -/

private def conjAut {P : Type*} [Group P] (N : Subgroup P) [hN : N.Normal] : P →* MulAut N where
  toFun g := { toFun := fun a ↦ ⟨g * a.1 * g⁻¹, hN.conj_mem a.1 a.2 g⟩
               invFun := fun a ↦ ⟨g⁻¹ * a.1 * g, by simpa using hN.conj_mem a.1 a.2 g⁻¹⟩
               left_inv := fun _ ↦ Subtype.ext (by group)
               right_inv := fun _ ↦ Subtype.ext (by group)
               map_mul' := fun a b ↦ Subtype.ext (by
                 change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
  map_one' := by ext ⟨a, ha⟩; simp
  map_mul' _ _ := by ext ⟨a, ha⟩; simp [mul_assoc]

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hlt : A < B) : Nat.card A < Nat.card B := by
  have : Fintype A := Fintype.ofFinite A; have : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨b, hbB, hbA⟩ := IsConcreteLE.exists_of_lt hlt
  refine Fintype.card_lt_of_injective_not_surjective (fun a : A ↦ (⟨a.1, hlt.le a.2⟩ : B))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : B ↦ x.1) h)) fun hsurj ↦ ?_
  obtain ⟨⟨a, ha⟩, hab⟩ := hsurj ⟨b, hbB⟩
  have hab' : a = b := congrArg Subtype.val hab; exact hbA (hab' ▸ ha)

private lemma exists_maximal_abelian_normal_subgroup {P : Type*} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P) :
    ∃ A : Subgroup P, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      Subgroup.centralizer (A : Set P) = A := by
  classical
  let S : Set (Subgroup P) := {H : Subgroup P | H.Normal ∧ ∀ a ∈ H, ∀ b ∈ H, a * b = b * a}
  have hS_fin : S.Finite := Set.toFinite S
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image hS_fin.toFinset (fun H ↦ Nat.card H)
    (hS_fin.toFinset_nonempty.mpr ⟨⊥, inferInstance, fun a ha b hb ↦ by simp_all⟩)
  obtain ⟨hA_norm, hA_comm⟩ := hS_fin.mem_toFinset.mp hA_mem
  refine ⟨A, hA_norm, hA_comm, le_antisymm ?_ fun a ha b hb ↦ (hA_comm a ha b hb).symm⟩
  let C : Subgroup P := Subgroup.centralizer (A : Set P); by_contra hnotle
  have hC_norm : C.Normal := ⟨fun c hc g a ha ↦ by
    have hga : g⁻¹ * a * g ∈ A := by simpa using hA_norm.conj_mem a ha g⁻¹
    calc a * (g * c * g⁻¹) = g * ((g⁻¹ * a * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by rw [hc _ hga]
      _ = (g * c * g⁻¹) * a := by group⟩
  let q : P →* P ⧸ A := QuotientGroup.mk' A; let N : Subgroup (P ⧸ A) := C.map q
  have hN_norm : N.Normal := ⟨fun _ ⟨c, hc, hy⟩ g ↦
    let ⟨h, hh⟩ := QuotientGroup.mk'_surjective A g
    ⟨h * c * h⁻¹, hC_norm.conj_mem c hc h, by rw [← hh, ← hy, map_mul, map_mul, map_inv]⟩⟩
  have hN_ne_bot : N ≠ ⊥ := fun hbot ↦ hnotle fun c hc ↦
    (QuotientGroup.eq_one_iff c).mp <| by have hqc : q c ∈ N := ⟨c, hc, rfl⟩; rwa [hbot] at hqc
  have : Group.IsNilpotent (P ⧸ A) := (hP.to_quotient A).isNilpotent
  obtain ⟨⟨z, ⟨⟨x, hxC, hqx⟩, hzZ⟩⟩, hz_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hN_ne_bot)
  have hx_notA : x ∉ A := fun hxA ↦ hz_ne (Subtype.ext (hqx ▸ (QuotientGroup.eq_one_iff x).mpr hxA))
  let B : Subgroup P := Subgroup.closure (insert x (A : Set P))
  have hAB : A ≤ B := fun a ha ↦ Subgroup.subset_closure (Set.mem_insert_of_mem x ha)
  have hxB : x ∈ B := Subgroup.subset_closure (Set.mem_insert x (A : Set P))
  have hB_comm : ∀ u ∈ B, ∀ v ∈ B, u * v = v * u := by
    have h1 : B ≤ Subgroup.centralizer (insert x (A : Set P)) := by
      rw [Subgroup.closure_le]; rintro s (hsx | hs) t (htx | ht)
      · rw [hsx, htx]
      · rw [hsx]; exact hxC t ht
      · rw [htx]; exact (hxC s hs).symm
      · exact (hA_comm s hs t ht).symm
    have h2 : B ≤ Subgroup.centralizer (B : Set P) := by
      rw [Subgroup.closure_le]; exact fun s hs u hu ↦ (h1 hu s hs).symm
    exact fun u hu v hv ↦ h2 hv u hu
  have hB_norm : B.Normal := ⟨fun u hu g ↦ Subgroup.closure_induction
    (p := fun u _ ↦ g * u * g⁻¹ ∈ B)
    (by rintro s (hsx | hs)
        · rw [hsx]
          have hq_conj : q (g * x * g⁻¹) = q x := by
            rw [map_mul, map_mul, map_inv, hqx, Subgroup.mem_center_iff.mp hzZ (q g),
              mul_inv_cancel_right]
          have hmemA : x⁻¹ * (g * x * g⁻¹) ∈ A := by
            rw [← QuotientGroup.eq_one_iff]; change q (x⁻¹ * (g * x * g⁻¹)) = 1
            rw [map_mul, map_inv, hq_conj, inv_mul_cancel]
          rw [show g * x * g⁻¹ = x * (x⁻¹ * (g * x * g⁻¹)) by group]
          exact B.mul_mem hxB (hAB hmemA)
        · exact hAB (hA_norm.conj_mem s hs g))
    (by simp)
    (fun y₁ y₂ _ _ h₁ h₂ ↦ by
      rw [show g * (y₁ * y₂) * g⁻¹ = (g * y₁ * g⁻¹) * (g * y₂ * g⁻¹) by group]
      exact B.mul_mem h₁ h₂)
    (fun y _ h₁ ↦ by
      rw [show g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ by group]; exact B.inv_mem h₁) hu⟩
  have := hA_max B (hS_fin.mem_toFinset.mpr ⟨hB_norm, hB_comm⟩)
  have := subgroup_card_lt_of_lt (lt_of_le_of_ne hAB fun heq ↦ hx_notA (heq.symm ▸ hxB)); omega

private lemma card_quotient_dvd_card_mulAut_of_centralizer_eq {P : Type*} [Group P]
    (A : Subgroup P) [A.Normal] (hcent : Subgroup.centralizer (A : Set P) = A) :
    Nat.card (P ⧸ A) ∣ Nat.card (MulAut A) := by
  have hker : (conjAut A).ker = A := Eq.trans (by
    ext g; simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    refine ⟨fun hg a ha ↦ ?_, fun hg ↦ ?_⟩
    · have h1 : g * a * g⁻¹ = a := congrArg (fun f : MulAut A ↦ (f ⟨a, ha⟩).1) hg
      calc a * g = (g * a * g⁻¹) * g := by rw [h1]
        _ = g * a := by group
    · ext ⟨a, ha⟩; change g * a * g⁻¹ = a; rw [← hg a ha, mul_inv_cancel_right]) hcent
  have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange (conjAut A)).toEquiv
  rw [hker] at heq; rw [heq]; exact Subgroup.card_subgroup_dvd_card (conjAut A).range

private lemma sq_le_card_pTorsion_of_not_isCyclic {A : Type*} [Group A] [Finite A]
    {p : ℕ} [hp : Fact p.Prime] (hA : IsPGroup p A)
    (hcomm : ∀ x y : A, x * y = y * x) (hnc : ¬ IsCyclic A) :
    p ^ 2 ≤ Nat.card {a : A // a ^ p = 1} := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let powHom : A →* A := ⟨⟨(· ^ p), one_pow p⟩, fun x y ↦ Commute.mul_pow (hcomm x y) p⟩
  change p ^ 2 ≤ Nat.card powHom.ker
  obtain ⟨t, ht⟩ := IsPGroup.iff_card.mp (hA.to_subgroup powHom.ker); by_contra hlt; push Not at hlt
  have hker_card : (Finset.univ.filter fun a : A ↦ a ∈ powHom.ker).card ≤ p := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ht]
    have ht1 : t ≤ 1 := by
      rw [ht] at hlt; by_contra ht2; push Not at ht2
      exact not_le.mpr hlt (Nat.pow_le_pow_right hp.out.pos ht2)
    exact le_trans (Nat.pow_le_pow_right hp.out.pos ht1) (by simp)
  have hpow_bound : ∀ k : ℕ, (Finset.univ.filter fun a : A ↦ a ^ (p ^ k) = 1).card ≤ p ^ k := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, pow_one]
      exact le_trans (Finset.card_le_card (t := {1}) fun a ha ↦ by simp_all) (by simp)
    | succ k ih =>
      let S := Finset.univ.filter fun a : A ↦ a ^ (p ^ (k + 1)) = 1
      let T := Finset.univ.filter fun b : A ↦ b ^ (p ^ k) = 1
      have hmaps : ∀ a ∈ S, powHom a ∈ T := fun a ha ↦ by
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, powHom,
          MonoidHom.coe_mk, OneHom.coe_mk] at ha ⊢; rwa [← pow_mul, ← pow_succ']
      calc S.card = ∑ b ∈ T, (S.filter fun a ↦ powHom a = b).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ _b ∈ T, p := Finset.sum_le_sum fun b _ ↦ by
            by_cases hne : (S.filter fun a ↦ powHom a = b).Nonempty
            · obtain ⟨a₀, ha₀⟩ := hne; rw [Finset.mem_filter] at ha₀
              exact le_trans (Finset.card_le_card_of_injOn (· * a₀⁻¹)
                (fun a ha ↦ by
                  rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
                  exact ⟨Finset.mem_univ _, by
                    rw [MonoidHom.mem_ker, map_mul, map_inv, ha.2, ha₀.2, mul_inv_cancel]⟩)
                (fun _ _ _ _ h ↦ mul_right_cancel h)) hker_card
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        _ = T.card * p := by simp
        _ ≤ p ^ k * p := Nat.mul_le_mul_right p ih
        _ = p ^ (k + 1) := (pow_succ p k).symm
  apply hnc; refine isCyclic_of_card_pow_eq_one_le fun d hd ↦ ?_
  let k := d.factorization p; let m := ordCompl[p] d
  have hd_eq : d = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self d p).symm
  have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp.out hd.ne'
  rw [show (Finset.univ.filter fun a : A ↦ a ^ d = 1) =
      Finset.univ.filter fun a : A ↦ a ^ (p ^ k) = 1 by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun had ↦ ?_, fun hak ↦ by rw [hd_eq, pow_mul, hak, one_pow]⟩
    obtain ⟨r, hr⟩ := hA a
    exact orderOf_dvd_iff_pow_eq_one.mp (((hcop.pow_left r).coprime_dvd_left
      (orderOf_dvd_of_pow_eq_one hr)).dvd_of_dvd_mul_right
      (orderOf_dvd_of_pow_eq_one (hd_eq ▸ had)))]
  exact le_trans (hpow_bound k) (hd_eq ▸ Nat.le_mul_of_pos_right _ (Nat.ordCompl_pos p hd.ne'))

/-! ### Elementary abelian $p$-group hyperplane idempotent decomposition -/

@[instance_reducible]
private def zmodModuleOfPowEqOne {E : Type*} [CommGroup E] {p : ℕ} [hp : Fact p.Prime]
    (hpow : ∀ x : E, x ^ p = 1) : Module (ZMod p) (Additive E) where
  smul c x := c.val • x
  one_smul x := by change (1 : ZMod p).val • x = x; rw [ZMod.val_one p, one_nsmul]
  mul_smul c₁ c₂ x := by
    change (c₁ * c₂).val • x = c₁.val • (c₂.val • x)
    have h0 : p • x = 0 := by
      change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1; rw [hpow]
    rw [ZMod.val_mul, ← mul_nsmul']; conv_rhs =>
      rw [← Nat.mod_add_div (c₁.val * c₂.val) p, add_nsmul, mul_nsmul, h0, nsmul_zero, add_zero]
  smul_zero c := nsmul_zero c.val
  smul_add c x y := nsmul_add x y c.val
  add_smul c₁ c₂ x := by
    change (c₁ + c₂).val • x = c₁.val • x + c₂.val • x
    have h0 : p • x = 0 := by
      change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1; rw [hpow]
    rw [ZMod.val_add, ← add_nsmul]; conv_rhs =>
      rw [← Nat.mod_add_div (c₁.val + c₂.val) p, add_nsmul, mul_nsmul, h0, nsmul_zero, add_zero]
  zero_smul x := by change (0 : ZMod p).val • x = 0; simp

private def dualKer {E : Type*} [CommGroup E] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive E)] (f : Module.Dual (ZMod p) (Additive E)) : Subgroup E where
  carrier := {x : E | f (Additive.ofMul x) = 0}
  mul_mem' {x y} hx hy := by
    change f (Additive.ofMul (x * y)) = 0
    rw [ofMul_mul, map_add, show f (Additive.ofMul x) = 0 from hx,
      show f (Additive.ofMul y) = 0 from hy, add_zero]
  one_mem' := by change f (Additive.ofMul 1) = 0; simp
  inv_mem' {x} hx := by
    change f (Additive.ofMul x⁻¹) = 0
    rw [ofMul_inv, map_neg, show f (Additive.ofMul x) = 0 from hx, neg_zero]

private noncomputable def subgroupAvg {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group E] [Fintype E] (ρ : E →* (V ≃ₗ[K] V)) (H : Subgroup E)
    [DecidablePred (· ∈ H)] : Module.End K V :=
  (Nat.card H : K)⁻¹ • ∑ x ∈ Finset.univ.filter (· ∈ H), (ρ x).toLinearMap

private lemma subgroupAvg_mul_left {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group E] [Fintype E] (ρ : E →* (V ≃ₗ[K] V)) {H : Subgroup E} [DecidablePred (· ∈ H)]
    {x : E} (hx : x ∈ H) : (ρ x).toLinearMap * subgroupAvg ρ H = subgroupAvg ρ H := by
  dsimp only [subgroupAvg]; rw [mul_smul_comm, Finset.mul_sum]; congr 1
  refine Finset.sum_nbij (x * ·)
    (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.mul_mem hx (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun y hy ↦ ⟨x⁻¹ * y, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, H.mul_mem (H.inv_mem hx) (Finset.mem_filter.mp hy).2⟩),
      mul_inv_cancel_left x y⟩) fun y _ ↦ toLinearMap_rep_mul ρ x y

private lemma subgroupAvg_mul {K V E : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [CommGroup E] [Fintype E] (ρ : E →* (V ≃ₗ[K] V)) (H₁ H₂ : Subgroup E)
    [DecidablePred (· ∈ H₁)] [DecidablePred (· ∈ H₂)] [DecidablePred (· ∈ H₁ ⊔ H₂)] :
    subgroupAvg ρ H₁ * subgroupAvg ρ H₂ = subgroupAvg ρ (H₁ ⊔ H₂) := by
  classical
  let S₁ := Finset.univ.filter (· ∈ H₁); let S₂ := Finset.univ.filter (· ∈ H₂)
  let S₁₂ := Finset.univ.filter (· ∈ H₁ ⊔ H₂); let S_inf := Finset.univ.filter (· ∈ H₁ ⊓ H₂)
  have hmaps : ∀ p ∈ S₁ ×ˢ S₂, p.1 * p.2 ∈ S₁₂ := fun ⟨a, b⟩ hab ↦ by
    simp only [S₁, S₂, S₁₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hab ⊢
    exact Subgroup.mem_sup.mpr ⟨a, hab.1, b, hab.2, rfl⟩
  have hfiber : ∀ z ∈ S₁₂,
      ((S₁ ×ˢ S₂).filter fun p : E × E ↦ p.1 * p.2 = z).card = S_inf.card := fun z hz ↦ by
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := Subgroup.mem_sup.mp (Finset.mem_filter.mp hz).2
    refine (Finset.card_nbij (fun k ↦ (x₀ * k, k⁻¹ * y₀))
      (fun k hk ↦ by
        obtain ⟨hk₁, hk₂⟩ := (Finset.mem_filter.mp hk).2
        simp only [S₁, S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨⟨H₁.mul_mem hx₀ hk₁, H₂.mul_mem (H₂.inv_mem hk₂) hy₀⟩,
          by rw [mul_assoc, mul_inv_cancel_left, hxy]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel (congrArg Prod.fst h))
      (fun ⟨a, b⟩ hab ↦ by
        simp only [S₁, S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hab
        refine ⟨x₀⁻¹ * a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          H₁.mul_mem (H₁.inv_mem hx₀) hab.1.1, ?_⟩), Prod.ext (mul_inv_cancel_left x₀ a) ?_⟩
        · rw [show x₀⁻¹ * a = y₀ * b⁻¹ from eq_mul_inv_of_mul_eq
            (mul_left_cancel (a := x₀) (by rw [← mul_assoc, mul_inv_cancel_left, hab.2, ← hxy]))]
          exact H₂.mul_mem hy₀ (H₂.inv_mem hab.1.2)
        · dsimp only
          rw [_root_.mul_inv_rev, inv_inv, mul_assoc, hxy, ← hab.2, inv_mul_cancel_left])).symm
  have hcard_rel : S₁.card * S₂.card = S₁₂.card * S_inf.card := by
    rw [← Finset.card_product, Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hprod_sum : (∑ x ∈ S₁, (ρ x).toLinearMap) * (∑ y ∈ S₂, (ρ y).toLinearMap) =
      (S_inf.card : K) • ∑ z ∈ S₁₂, (ρ z).toLinearMap := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun z hz ↦ by
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [toLinearMap_rep_mul, (Finset.mem_filter.mp hp).2],
        Finset.sum_const, hfiber z hz, ← Nat.cast_smul_eq_nsmul K]
  have hc : ∀ (H : Subgroup E) [DecidablePred (· ∈ H)],
      (Finset.univ.filter (· ∈ H)).card = Nat.card H := fun H _ ↦ by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  dsimp only [subgroupAvg]; rw [smul_mul_smul_comm, hprod_sum, smul_smul]; congr 1
  have hcast : (Nat.card H₁ : K) * (Nat.card H₂ : K) =
      (Nat.card ↥(H₁ ⊔ H₂) : K) * (S_inf.card : K) := by
    have : Nat.card H₁ * Nat.card H₂ = Nat.card ↥(H₁ ⊔ H₂) * S_inf.card := by
      simpa only [S₁, S₂, S₁₂, hc] using hcard_rel
    exact_mod_cast this
  have h1 : (Nat.card H₁ : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h2 : (Nat.card H₂ : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h3 : (Nat.card ↥(H₁ ⊔ H₂) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp [h1, h2, h3]; linear_combination -hcast

private lemma elemAbelian_dual_sum_idem {K V E : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [CommGroup E] [Fintype E] {p : ℕ} [hp : Fact p.Prime]
    [Module (ZMod p) (Additive E)] (ρE : E →* (V ≃ₗ[K] V)) :
    ∃ (ℋ : Finset (Subgroup E)) (_ : ∀ H : Subgroup E, DecidablePred (· ∈ H)),
      (∀ H, H ∈ ℋ ↔ ∃ f : Module.Dual (ZMod p) (Additive E), f ≠ 0 ∧ dualKer f = H) ∧
      (∀ H ∈ ℋ, H.index = p) ∧
      subgroupAvg ρE ⊤ + ∑ H ∈ ℋ, (subgroupAvg ρE H - subgroupAvg ρE ⊤) = 1 := by
  classical
  have : Fintype (Additive E) := ‹Fintype E›
  let L := Module.Dual (ZMod p) (Additive E)
  have : Finite L := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Fintype L := Fintype.ofFinite L
  have hcard_L : Fintype.card L = Nat.card E := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := L)
    rw [Subspace.dual_finrank_eq, ← Module.card_eq_pow_finrank (K := ZMod p) (V := Additive E),
      ← Nat.card_eq_fintype_card (α := Additive E)] at h1; exact h1
  let L₀ : Finset L := Finset.univ.filter (· ≠ 0); let ℋ : Finset (Subgroup E) := L₀.image dualKer
  have hne0 : ∀ f ∈ L₀, ∃ v : Additive E, f v ≠ 0 := fun f hf ↦ by
    by_contra hall; push Not at hall; exact (Finset.mem_filter.mp hf).2 (LinearMap.ext hall)
  have hL0_card : L₀.card + 1 = Nat.card E := by
    have : L₀.card = Fintype.card L - 1 := by
      rw [← Fintype.card_subtype]; simp [Fintype.card_subtype_compl]
    have : 0 < Fintype.card L := hcard_L ▸ Nat.card_pos; omega
  have hH_idx : ∀ H ∈ ℋ, H.index = p := fun H hH ↦ by
    obtain ⟨f, hfL, rfl⟩ := Finset.mem_image.mp hH; obtain ⟨v, hv⟩ := hne0 f hfL
    let g : E →* Multiplicative (ZMod p) :=
      ⟨⟨fun x ↦ Multiplicative.ofAdd (f (Additive.ofMul x)), by simp⟩, fun _ _ ↦ by simp⟩
    have hsurj : Function.Surjective g := fun y ↦
      ⟨Additive.toMul (((Multiplicative.toAdd y) * (f v)⁻¹) • v), by
        change Multiplicative.ofAdd (f (((Multiplicative.toAdd y) * (f v)⁻¹) • v)) = y
        rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ hv]; rfl⟩
    rw [show dualKer f = g.ker by ext x; simp [g, dualKer, MonoidHom.mem_ker],
      Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hsurj).toEquiv]
    change Nat.card (ZMod p) = p; rw [Nat.card_eq_fintype_card, ZMod.card]
  have hfiber : ∀ H ∈ ℋ, (L₀.filter fun f ↦ dualKer f = H).card = p - 1 := fun H hH ↦ by
    obtain ⟨f₀, hf₀L, rfl⟩ := Finset.mem_image.mp hH; obtain ⟨v, hv⟩ := hne0 f₀ hf₀L
    rw [show p - 1 = (Finset.univ : Finset (ZMod p)ˣ).card by
      rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]]
    refine (Finset.card_nbij (fun c : (ZMod p)ˣ ↦ (c : ZMod p) • f₀)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦
        mul_ne_zero c.ne_zero hv (congrArg (fun l : L ↦ l v) h0)⟩, by
        ext x; exact mul_eq_zero_iff_left c.ne_zero⟩)
      (fun _ _ _ _ h ↦ Units.ext (mul_right_cancel₀ hv (congrArg (fun l : L ↦ l v) h)))
      (fun f hf ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hfv : f v ≠ 0 := fun h0 ↦ hv (by
          have : Additive.toMul v ∈ dualKer f := h0; rwa [hf.2] at this)
        refine ⟨Units.mk0 (f v / f₀ v) (div_ne_zero hfv hv), Finset.mem_coe.mpr (Finset.mem_univ _),
          LinearMap.ext fun w ↦ ?_⟩
        have hu : Additive.toMul (w - (f₀ w / f₀ v) • v) ∈ dualKer f₀ := by
          change f₀ _ = 0; simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
        rw [← hf.2] at hu; have hfu : f (w - (f₀ w / f₀ v) • v) = 0 := hu
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hfu
        change (f v / f₀ v) * f₀ w = f w; rw [hfu]; ring)).symm
  have hfx_card : ∀ x : E, x ≠ 1 → ((L₀.filter fun f ↦ x ∈ dualKer f).card + 1) * p = Nat.card E :=
    fun x hx ↦ by
      let ev : L →ₗ[ZMod p] ZMod p := ⟨⟨fun f ↦ f (Additive.ofMul x), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have hev_surj : Function.Surjective ev := by
        let b := Module.finBasis (ZMod p) (Additive E)
        obtain ⟨i, hi⟩ : ∃ i, b.repr (Additive.ofMul x) i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hx (Additive.ofMul.injective (b.repr.injective (by ext i; simpa using hall i)))
        exact fun c ↦
          ⟨(c * (b.coord i (Additive.ofMul x))⁻¹) • b.coord i, inv_mul_cancel_right₀ hi c⟩
      have h3 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ev)
      rw [(Nat.card_congr (LinearMap.quotKerEquivOfSurjective ev hev_surj).toEquiv).trans
        (by rw [Nat.card_eq_fintype_card, ZMod.card]), Nat.card_eq_fintype_card, hcard_L] at h3
      have : Fintype (LinearMap.ker ev) := Fintype.ofFinite _
      have hker_eq : (L₀.filter fun f ↦ x ∈ dualKer f).card + 1 = Nat.card (LinearMap.ker ev) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
          show Finset.univ.filter (fun f : L ↦ f ∈ LinearMap.ker ev) =
              insert 0 (L₀.filter fun f ↦ x ∈ dualKer f) by
            ext f; simp only [L₀, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
              LinearMap.mem_ker, true_and]
            by_cases hf : f = 0
            · subst hf; simp [map_zero]
            · exact ⟨fun h ↦ Or.inr ⟨hf, h⟩, fun h ↦ (h.resolve_left hf).2⟩,
          Finset.card_insert_of_notMem (by simp [L₀])]
      rw [hker_eq]; exact h3.symm
  refine ⟨ℋ, fun _ ↦ inferInstance, fun H ↦ by simp [ℋ, L₀], hH_idx, ?_⟩
  have hE_ne : (Nat.card E : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hp1_ne : ((p - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  apply smul_right_injective (Module.End K V) (mul_ne_zero hp1_ne hE_ne)
  dsimp only; rw [smul_add, Finset.smul_sum]
  have hE_top : (Nat.card E : K) • subgroupAvg ρE ⊤ = ∑ x : E, (ρE x).toLinearMap := by
    dsimp only [subgroupAvg]
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, smul_smul, mul_inv_cancel₀ hE_ne, one_smul]
    congr 1; ext x; simp
  have hE_H : ∀ H ∈ ℋ, (Nat.card E : K) • subgroupAvg ρE H =
      ∑ x : E, (if x ∈ H then (p : K) else 0) • (ρE x).toLinearMap := fun H hH ↦ by
    dsimp only [subgroupAvg]
    have hcardH : (Nat.card E : K) = (p : K) * (Nat.card H : K) := by
      exact_mod_cast (hH_idx H hH ▸ Subgroup.index_mul_card H).symm
    rw [hcardH, smul_smul, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      mul_one, Finset.smul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have hsum_H : ∑ H ∈ ℋ, (((p - 1 : ℕ) : K) * (Nat.card E : K)) •
        (subgroupAvg ρE H - subgroupAvg ρE ⊤) =
      ∑ f ∈ L₀, ∑ x : E, ((if x ∈ dualKer f then (p : K) else 0) - 1) • (ρE x).toLinearMap := by
    have hcongr : ∀ H ∈ ℋ, (((p - 1 : ℕ) : K) * (Nat.card E : K)) •
          (subgroupAvg ρE H - subgroupAvg ρE ⊤) =
        ∑ f ∈ L₀.filter (fun f ↦ dualKer f = H),
          ∑ x : E, ((if x ∈ dualKer f then (p : K) else 0) - 1) • (ρE x).toLinearMap := fun H hH ↦
      by
        rw [Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2], Finset.sum_const,
          hfiber H hH, ← Nat.cast_smul_eq_nsmul K, mul_smul, smul_sub, hE_H H hH, hE_top,
          ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [sub_smul, one_smul]
    rw [Finset.sum_congr rfl hcongr]
    exact Finset.sum_fiberwise_of_maps_to (fun f hf ↦ Finset.mem_image.mpr ⟨f, hf, rfl⟩) _
  have hpK : ((p - 1 : ℕ) : K) = (p : K) - 1 := by rw [Nat.cast_sub hp.out.pos, Nat.cast_one]
  have hL0K : (L₀.card : K) + 1 = (Nat.card E : K) := by exact_mod_cast hL0_card
  rw [hsum_H, mul_smul, hE_top, Finset.smul_sum, Finset.sum_comm (s := L₀),
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_smul, ← add_smul],
    Finset.sum_eq_single (1 : E)]
  · rw [show ((p - 1 : ℕ) : K) + ∑ f ∈ L₀, ((if (1 : E) ∈ dualKer f then (p : K) else 0) - 1) =
        ((p - 1 : ℕ) : K) * (Nat.card E : K) by
      rw [Finset.sum_congr rfl fun f _ ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ (h (dualKer f).one_mem).elim, ← hpK],
        Finset.sum_const, nsmul_eq_mul]; linear_combination ((p - 1 : ℕ) : K) * hL0K,
      toLinearMap_rep_one]
  · intro x _ hx1
    have hfxK : (((L₀.filter fun f ↦ x ∈ dualKer f).card : K) + 1) * (p : K) =
        (Nat.card E : K) := by exact_mod_cast hfx_card x hx1
    rw [show ((p - 1 : ℕ) : K) + ∑ f ∈ L₀, ((if x ∈ dualKer f then (p : K) else 0) - 1) = 0 by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      linear_combination hpK + hfxK - hL0K, zero_smul]
  · intro h1; exact (h1 (Finset.mem_univ 1)).elim

/-! ### Main $p$-group theorem (cyclic case, splitting, and imprimitive step) -/

private lemma pGroup_cyclic_case {K V P : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Group P] [Finite P] {p m : ℕ} [hp : Fact p.Prime]
    (hm : Module.finrank K V = m) (hP : IsPGroup p P)
    (ρ : P →* (V ≃ₗ[K] V)) (hρ : Function.Injective ρ)
    (htr : ∀ g : P, ∃ q : ℚ, LinearMap.trace K V (ρ g).toLinearMap = (q : K))
    (A : Subgroup P) [A.Normal] (hA_cent : Subgroup.centralizer (A : Set P) = A)
    (hA_cyc : IsCyclic A) :
    padicValNat p (Nat.card P) ≤ padicValNat p (PaperLib.Nat.minkowskiNumber m) := by
  classical
  obtain ⟨c, hc_card⟩ := IsPGroup.iff_card.mp (hP.to_subgroup A)
  by_cases hc0 : c = 0
  · subst hc0; have hA1 : Nat.card A = 1 := by simpa using hc_card
    have hQ1 : Nat.card (P ⧸ A) = 1 := Nat.dvd_one.mp <| by
      simpa [IsCyclic.card_mulAut, hA1] using
        card_quotient_dvd_card_mulAut_of_centralizer_eq A hA_cent
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup A, hQ1, hA1, mul_one,
      padicValNat_eq_factorization, Nat.factorization_one, Finsupp.zero_apply]; exact Nat.zero_le _
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
  have hP_upper : padicValNat p (Nat.card P) ≤ 2 * c - 1 := by
    have hQ_val : padicValNat p (Nat.card (P ⧸ A)) ≤ c - 1 := by
      have h1 := padicValNat_le_of_dvd (p := p) Nat.card_pos.ne'
        (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
        (by
          have hAut : Nat.card (MulAut A) = p ^ (c - 1) * (p - 1) := by
            rw [IsCyclic.card_mulAut, hc_card, Nat.totient_prime_pow hp.out hc1]
          exact hAut ▸ card_quotient_dvd_card_mulAut_of_centralizer_eq A hA_cent)
      have hp_ndvd : ¬ p ∣ (p - 1) :=
        Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt) (by have := hp.out.two_le; omega)
      rw [padicValNat_mul_eq (pow_ne_zero _ hp.out.ne_zero)
        (Nat.sub_ne_zero_of_lt hp.out.one_lt)] at h1
      simp only [padicValNat_eq_factorization, Nat.factorization_pow_self hp.out,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd] at h1 ⊢; omega
    have hApow : padicValNat p (p ^ c) = c := by
      rw [padicValNat_eq_factorization, Nat.factorization_pow_self hp.out]
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup A,
      padicValNat_mul_eq Nat.card_pos.ne' Nat.card_pos.ne', hc_card, hApow]; omega
  obtain ⟨a, ha_gen⟩ := IsCyclic.exists_generator (α := A)
  have hord_a : orderOf a = p ^ c := by rw [orderOf_eq_card_of_forall_mem_zpowers ha_gen, hc_card]
  let b : P := a.1 ^ (p ^ (c - 1))
  have hb_ne : b ≠ 1 := fun hb1 ↦ by
    have := Nat.le_of_dvd (pow_pos hp.out.pos _) (hord_a ▸ orderOf_dvd_of_pow_eq_one
      (Subtype.ext (by simpa [b] using hb1) : a ^ (p ^ (c - 1)) = 1))
    have := Nat.pow_lt_pow_right hp.out.one_lt (show c - 1 < c by omega); omega
  have hb_pow : b ^ p = 1 := by
    have h1 : a.1 ^ (p ^ c) = 1 := by
      rw [← Subgroup.coe_pow, ← hord_a, pow_orderOf_eq_one, Subgroup.coe_one]
    simpa [b, ← pow_mul, show p ^ (c - 1) * p = p ^ c by rw [← pow_succ]; congr 1; omega] using h1
  let σ : Module.End K V := (p : K)⁻¹ • ∑ j ∈ Finset.range p, (ρ (b ^ j)).toLinearMap
  have hρb_σ : (ρ b).toLinearMap * σ = σ := by
    dsimp only [σ]; rw [mul_smul_comm, Finset.mul_sum]; congr 1
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [toLinearMap_rep_mul, ← pow_succ']]
    have h1 := Finset.sum_range_succ (fun j ↦ (ρ (b ^ j)).toLinearMap) p
    rw [hb_pow, ← pow_zero b] at h1
    exact add_right_cancel
      ((Finset.sum_range_succ' (fun j ↦ (ρ (b ^ j)).toLinearMap) p).symm.trans h1)
  have hρb_pow_σ : ∀ k : ℕ, (ρ (b ^ k)).toLinearMap * σ = σ := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, toLinearMap_rep_one, one_mul]
    | succ k ih => rw [pow_succ', ← toLinearMap_rep_mul, mul_assoc, ih, hρb_σ]
  have hσ_idem : σ * σ = σ := by
    conv_lhs => rw [show σ = (p : K)⁻¹ • ∑ j ∈ Finset.range p, (ρ (b ^ j)).toLinearMap from rfl]
    rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ hρb_pow_σ j,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_smul]
  let πTop : Module.End K V := 1 - σ
  have hπ_idem : πTop * πTop = πTop := by
    dsimp only [πTop]; rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hσ_idem]; abel
  have hπ_ne : πTop ≠ 0 := fun h0 ↦ hb_ne <| hρ <| (LinearEquiv.ext fun v ↦ by
    have h1 := hρb_σ; rw [(sub_eq_zero.mp h0).symm, mul_one] at h1
    exact congrArg (fun f : Module.End K V ↦ f v) h1).trans (map_one ρ).symm
  have ha_comm_π : (ρ a.1).toLinearMap * πTop = πTop * (ρ a.1).toLinearMap := by
    have hσc : (ρ a.1).toLinearMap * σ = σ * (ρ a.1).toLinearMap := by
      dsimp only [σ]; rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [toLinearMap_rep_mul, toLinearMap_rep_mul, show a.1 * b ^ j = b ^ j * a.1 by
          dsimp only [b]; rw [← pow_mul]; exact (Commute.self_pow a.1 _).eq]
    dsimp only [πTop]; rw [mul_sub, sub_mul, mul_one, one_mul, hσc]
  have ha_pow_comm : ∀ k : ℕ, (ρ (a.1 ^ k)).toLinearMap * πTop = πTop * (ρ (a.1 ^ k)).toLinearMap :=
    fun k ↦ by
      induction k with
      | zero => rw [pow_zero, toLinearMap_rep_one, one_mul, mul_one]
      | succ k ihk =>
        rw [pow_succ', ← toLinearMap_rep_mul, mul_assoc, ihk, ← mul_assoc, ha_comm_π, mul_assoc]
  let W := LinearMap.range πTop
  let T : Module.End K W := (ρ a.1).toLinearMap.restrict (mapsTo_range_of_commute ha_comm_π)
  have hT_pow : ∀ k : ℕ, T ^ k = (ρ (a.1 ^ k)).toLinearMap.restrict
      (mapsTo_range_of_commute (ha_pow_comm k)) := fun k ↦ by
    induction k with
    | zero => ext ⟨x, hx⟩; simp
    | succ k ihk =>
      ext ⟨x, hx⟩; rw [pow_succ', mul_apply_eq_comp, ihk]
      change (ρ a.1) ((ρ (a.1 ^ k)) x) = (ρ (a.1 ^ (k + 1))) x; rw [pow_succ', map_mul]; rfl
  have hT_cyc : Polynomial.aeval T (Polynomial.cyclotomic (p ^ c) K) = 0 := by
    rw [show Polynomial.cyclotomic (p ^ c) K = ∑ j ∈ Finset.range p, (X ^ (p ^ (c - 1))) ^ j by
      rw [show c = (c - 1) + 1 by omega]; exact Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out,
      map_sum]
    ext ⟨_, ⟨v, rfl⟩⟩
    simp only [LinearMap.sum_apply, map_pow, Polynomial.aeval_X, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, Submodule.coe_sum]
    have h0 : σ (πTop v) = 0 := by
      have h0' : σ * πTop = 0 := by dsimp only [πTop]; rw [mul_sub, mul_one, hσ_idem, sub_self]
      exact congrArg (fun f : Module.End K V ↦ f v) h0'
    have hstep : ∀ j ∈ Finset.range p,
        (((T ^ p ^ (c - 1)) ^ j) ⟨πTop v, ⟨v, rfl⟩⟩ : V) = (ρ (b ^ j)).toLinearMap (πTop v) :=
      fun j _ ↦ by
        rw [← pow_mul, hT_pow]; change (ρ (a.1 ^ (p ^ (c - 1) * j))) _ = _; rw [pow_mul]; rfl
    rw [Finset.sum_congr rfl hstep,
      show ∑ j ∈ Finset.range p, (ρ (b ^ j)).toLinearMap (πTop v) = (p : K) • σ (πTop v) by
        dsimp only [σ]; rw [LinearMap.smul_apply, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_smul, LinearMap.sum_apply],
      h0, smul_zero]
  have hT_tr : ∀ k : ℕ, ∃ q : ℚ, LinearMap.trace K W (T ^ k) = (q : K) := fun k ↦ by
    rw [hT_pow k, trace_restrict_range_of_idempotent hπ_idem (ha_pow_comm k)]
    dsimp only [πTop, σ]
    rw [mul_sub, mul_one, mul_smul_comm, Finset.mul_sum, map_sub, map_smul, map_sum]
    obtain ⟨q₀, hq₀⟩ := htr (a.1 ^ k); choose qf hqf using fun j : Fin p ↦ htr (a.1 ^ k * b ^ j.1)
    refine ⟨q₀ - (p : ℚ)⁻¹ * ∑ j : Fin p, qf j, ?_⟩
    rw [hq₀, ← Fin.sum_univ_eq_sum_range, smul_eq_mul,
      show ∑ j : Fin p, LinearMap.trace K V ((ρ (a.1 ^ k)).toLinearMap *
          (ρ (b ^ j.1)).toLinearMap) = ((∑ j : Fin p, qf j : ℚ) : K) by
        push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [toLinearMap_rep_mul, hqf j]]
    push_cast; rfl
  have htot_le : (p - 1) * p ^ (c - 1) ≤ m := by
    have h1 := PaperLib.Nat.totient_le_finrank_of_aeval_cyclotomic_eq_zero (pow_pos hp.out.pos c)
      (finrank_range_pos_of_ne_zero hπ_ne) T hT_cyc hT_tr
    rw [Nat.totient_prime_pow hp.out hc1, mul_comm] at h1
    exact le_trans h1 (hm ▸ Submodule.finrank_le W)
  exact le_trans hP_upper (PaperLib.Nat.two_mul_sub_one_le_padicValNat_minkowskiNumber hc1 htot_le)

private lemma pGroup_partition_step.{w, u, v} {K : Type w} [Field K] [CharZero K]
    {p m : ℕ} [hp : Fact p.Prime] {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hm : Module.finrank K V = m) {P : Type v} [Group P] [Finite P] (hP : IsPGroup p P)
    (ρ : P →* (V ≃ₗ[K] V)) (hρ : Function.Injective ρ)
    (ih : ∀ m' < m, ∀ {V' : Type u} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'],
      Module.finrank K V' = m' → ∀ {P' : Type v} [Group P'] [Finite P'], IsPGroup p P' →
        ∀ (ρ' : P' →* (V' ≃ₗ[K] V')), Function.Injective ρ' →
          (∀ g : P', ∃ q : ℚ, LinearMap.trace K V' (ρ' g).toLinearMap = (q : K)) →
          padicValNat p (Nat.card P') ≤ padicValNat p (PaperLib.Nat.minkowskiNumber m'))
    {e : Module.End K V} (he : e * e = e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hcomm : ∀ g : P, (ρ g).toLinearMap * e = e * (ρ g).toLinearMap)
    (htr : ∀ g : P, ∃ q : ℚ, LinearMap.trace K V (ρ g).toLinearMap = (q : K))
    (htr_e : ∀ g : P, ∃ q : ℚ, LinearMap.trace K V ((ρ g).toLinearMap * e) = (q : K)) :
    padicValNat p (Nat.card P) ≤ padicValNat p (PaperLib.Nat.minkowskiNumber m) := by
  have h1me : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, he]; abel
  have hcomm2 : ∀ g : P, (ρ g).toLinearMap * (1 - e) = (1 - e) * (ρ g).toLinearMap := fun g ↦ by
    rw [mul_sub, sub_mul, mul_one, one_mul, hcomm g]
  let W₁ := LinearMap.range e; let W₂ := LinearMap.range (1 - e)
  have hm₁_pos : 0 < Module.finrank K W₁ := finrank_range_pos_of_ne_zero he0
  have hm₂_pos : 0 < Module.finrank K W₂ := finrank_range_pos_of_ne_zero (sub_ne_zero.mpr he1.symm)
  have hsum_dim : Module.finrank K W₁ + Module.finrank K W₂ = m := Nat.cast_injective (R := K) <| by
    push_cast
    rw [← trace_idempotent_eq_finrank_range he, ← trace_idempotent_eq_finrank_range h1me,
      ← map_add, add_sub_cancel, ← hm, LinearMap.trace_one]
  let ρ₁ := subgroupRepRestrict ρ W₁ (fun g x hx ↦ mapsTo_range_of_commute (hcomm g) x hx)
  let ρ₂ := subgroupRepRestrict ρ W₂ (fun g x hx ↦ mapsTo_range_of_commute (hcomm2 g) x hx)
  let diag : P →* (P ⧸ ρ₁.ker) × (P ⧸ ρ₂.ker) :=
    (QuotientGroup.mk' ρ₁.ker).prod (QuotientGroup.mk' ρ₂.ker)
  have hdiag_inj : Function.Injective diag := by
    rw [← MonoidHom.ker_eq_bot_iff]; ext g
    simp only [MonoidHom.mem_ker, diag, MonoidHom.prod_apply, Prod.mk_eq_one, Subgroup.mem_bot]
    refine ⟨fun ⟨hg₁, hg₂⟩ ↦ hρ ((LinearEquiv.ext fun v ↦ ?_).trans (map_one ρ).symm),
      fun hg ↦ by subst hg; exact ⟨map_one _, map_one _⟩⟩
    have h1 : ρ g (e v) = e v :=
      congrArg (fun f : W₁ ≃ₗ[K] W₁ ↦ (f ⟨e v, ⟨v, rfl⟩⟩).1) ((QuotientGroup.eq_one_iff g).mp hg₁)
    have h2 : ρ g ((1 - e) v) = (1 - e) v :=
      congrArg (fun f : W₂ ≃ₗ[K] W₂ ↦ (f ⟨(1 - e) v, ⟨v, rfl⟩⟩).1)
        ((QuotientGroup.eq_one_iff g).mp hg₂)
    conv_lhs => rw [show v = e v + (1 - e) v by simp]
    rw [map_add, h1, h2, show e v + (1 - e) v = v by simp]; rfl
  have hdvd_prod : Nat.card P ∣ Nat.card (P ⧸ ρ₁.ker) * Nat.card (P ⧸ ρ₂.ker) := by
    rw [Nat.card_congr (Equiv.ofInjective diag hdiag_inj), ← Nat.card_prod]
    exact Subgroup.card_subgroup_dvd_card diag.range
  have hb₁ := ih (Module.finrank K W₁) (by omega) rfl (hP.to_quotient ρ₁.ker)
    (QuotientGroup.kerLift ρ₁) (QuotientGroup.kerLift_injective ρ₁) fun q ↦
      let ⟨g, hg⟩ := QuotientGroup.mk'_surjective ρ₁.ker q
      let ⟨r, hr⟩ := htr_e g; ⟨r, hg ▸ hr ▸ trace_restrict_range_of_idempotent he (hcomm g)⟩
  have hb₂ := ih (Module.finrank K W₂) (by omega) rfl (hP.to_quotient ρ₂.ker)
    (QuotientGroup.kerLift ρ₂) (QuotientGroup.kerLift_injective ρ₂) fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ρ₂.ker q
      obtain ⟨r, hr⟩ := htr g; obtain ⟨r₁, hr₁⟩ := htr_e g; refine ⟨r - r₁, ?_⟩
      change LinearMap.trace K W₂ ((ρ₂ g).toLinearMap) = _
      rw [show (ρ₂ g).toLinearMap = (ρ g).toLinearMap.restrict (mapsTo_range_of_commute (hcomm2 g))
        from rfl, trace_restrict_range_of_idempotent h1me (hcomm2 g), mul_sub, mul_one, map_sub,
        hr, hr₁]; push_cast; rfl
  calc padicValNat p (Nat.card P)
      ≤ padicValNat p (Nat.card (P ⧸ ρ₁.ker)) + padicValNat p (Nat.card (P ⧸ ρ₂.ker)) := by
        rw [← padicValNat_mul_eq Nat.card_pos.ne' Nat.card_pos.ne']
        exact padicValNat_le_of_dvd Nat.card_pos.ne'
          (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') hdvd_prod
    _ ≤ padicValNat p (PaperLib.Nat.minkowskiNumber (Module.finrank K W₁)) +
          padicValNat p (PaperLib.Nat.minkowskiNumber (Module.finrank K W₂)) := add_le_add hb₁ hb₂
    _ ≤ padicValNat p (PaperLib.Nat.minkowskiNumber (Module.finrank K W₁ + Module.finrank K W₂)) :=
        by
          simp only [PaperLib.Nat.padicValNat_minkowskiNumber]
          exact PaperLib.Nat.minkowskiExponent_add_le p _ _
    _ = padicValNat p (PaperLib.Nat.minkowskiNumber m) := by rw [hsum_dim]

private lemma pGroup_imprimitive_step.{w, u, v} {K : Type w} [Field K] [CharZero K]
    {p m : ℕ} [hp : Fact p.Prime] {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hm : Module.finrank K V = m) {P : Type v} [Group P] [Finite P] (hP : IsPGroup p P)
    (ρ : P →* (V ≃ₗ[K] V)) (hρ : Function.Injective ρ)
    (ih : ∀ m' < m, ∀ {V' : Type u} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'],
      Module.finrank K V' = m' → ∀ {P' : Type v} [Group P'] [Finite P'], IsPGroup p P' →
        ∀ (ρ' : P' →* (V' ≃ₗ[K] V')), Function.Injective ρ' →
          (∀ g : P', ∃ q : ℚ, LinearMap.trace K V' (ρ' g).toLinearMap = (q : K)) →
          padicValNat p (Nat.card P') ≤ padicValNat p (PaperLib.Nat.minkowskiNumber m'))
    {ι : Type v} [MulAction P ι] (π : ι → Module.End K V) (S : Finset ι)
    (hπ_idem : ∀ i : ι, π i * π i = π i) (hπ_sum_S : ∑ i ∈ S, π i = 1)
    (hconj_π : ∀ (g : P) (i : ι), (ρ g).toLinearMap * π i * (ρ g⁻¹).toLinearMap = π (g • i))
    (htr_π : ∀ (g : P) (i : ι), ∃ q : ℚ, LinearMap.trace K V ((ρ g).toLinearMap * π i) = (q : K))
    (hS_inv : ∀ (g : P) (i : ι), i ∈ S → g • i ∈ S)
    (s₀ : ι) (hπ_s0_ne : π s₀ ≠ 0)
    (hS_trans : ∀ s ∈ S, ∃ g : P, g • s₀ = s) (hS_card_ge2 : 2 ≤ S.card) :
    padicValNat p (Nat.card P) ≤ padicValNat p (PaperLib.Nat.minkowskiNumber m) := by
  classical
  let d := Module.finrank K (LinearMap.range (π s₀))
  have hmaps_conj : ∀ (g : P) (i : ι) (x : V), x ∈ LinearMap.range (π i) →
      ρ g x ∈ LinearMap.range (π (g • i)) := by
    rintro g i _ ⟨v, rfl⟩; refine ⟨ρ g v, ?_⟩
    have h2 : (ρ g⁻¹) (ρ g v) = v :=
      show (ρ g⁻¹ * ρ g) v = v by rw [← map_mul, inv_mul_cancel, map_one]; rfl
    simpa [mul_apply_eq_comp, h2] using
      (congrArg (fun f : Module.End K V ↦ f (ρ g v)) (hconj_π g i)).symm
  have hdim_eq : ∀ s ∈ S, Module.finrank K (LinearMap.range (π s)) = d := fun s hs ↦ by
    obtain ⟨g, rfl⟩ := hS_trans s hs
    exact (LinearEquiv.ofLinearMap ((ρ g).toLinearMap.restrict (hmaps_conj g s₀))
      ((ρ g).symm.toLinearMap.restrict fun x hx ↦ by
        rw [rep_symm_eq_inv]; simpa [inv_smul_smul] using hmaps_conj g⁻¹ (g • s₀) x hx)
      (by ext ⟨x, hx⟩; simp) (by ext ⟨x, hx⟩; simp)).finrank_eq.symm
  have hm_eq : m = S.card * d := Nat.cast_injective (R := K) <| calc
    (m : K) = LinearMap.trace K V 1 := by rw [← hm, LinearMap.trace_one]
    _ = ∑ s ∈ S, LinearMap.trace K V (π s) := by rw [← hπ_sum_S, map_sum]
    _ = ∑ s ∈ S, (Module.finrank K (LinearMap.range (π s)) : K) :=
          Finset.sum_congr rfl fun s _ ↦ trace_idempotent_eq_finrank_range (hπ_idem s)
    _ = ((S.card * d : ℕ) : K) := by rw [Finset.sum_congr rfl fun s hs ↦ by rw [hdim_eq s hs]]; simp
  have hd_pos : 1 ≤ d := finrank_range_pos_of_ne_zero hπ_s0_ne
  let _ : MulAction P S :=
    { smul := fun g s ↦ ⟨g • s.1, hS_inv g s.1 s.2⟩
      one_smul := fun s ↦ Subtype.ext (one_smul P s.1)
      mul_smul := fun g₁ g₂ s ↦ Subtype.ext (mul_smul g₁ g₂ s.1) }
  let permHom : P →* Equiv.Perm S := MulAction.toPermHom P S; let N : Subgroup P := permHom.ker
  have hQ_bound : padicValNat p (Nat.card (P ⧸ N)) ≤ padicValNat p (Nat.factorial S.card) := by
    refine padicValNat_le_of_dvd Nat.card_pos.ne' (Nat.factorial_ne_zero S.card) ?_
    have hperm : Nat.card (Equiv.Perm S) = Nat.factorial S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange permHom).toEquiv, ← hperm]
    exact Subgroup.card_subgroup_dvd_card permHom.range
  have hN_comm : ∀ (n : N) (s : S), (ρ n.1).toLinearMap * π s.1 = π s.1 * (ρ n.1).toLinearMap :=
    fun n s ↦ rep_comm_of_conj_eq ρ (by
      have hconj := hconj_π n.1 s.1
      rwa [show n.1 • s.1 = s.1 from congrArg (fun σ : Equiv.Perm S ↦ (σ s).1) n.2] at hconj)
  let ρN : ∀ s : S, N →* (LinearMap.range (π s.1) ≃ₗ[K] LinearMap.range (π s.1)) :=
    fun s ↦ subgroupRepRestrict (ρ.comp N.subtype) (LinearMap.range (π s.1))
      (fun n x hx ↦ mapsTo_range_of_commute (hN_comm n s) x hx)
  let diagN : N →* ∀ s : S, N ⧸ (ρN s).ker := MonoidHom.pi fun s ↦ QuotientGroup.mk' (ρN s).ker
  have hdiagN_inj : Function.Injective diagN := by
    rw [← MonoidHom.ker_eq_bot_iff]; ext n; simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
    refine ⟨fun hn ↦ Subtype.ext (hρ ((LinearEquiv.ext fun v ↦ ?_).trans (map_one ρ).symm)),
      fun hn ↦ by subst hn; exact map_one diagN⟩
    have hv : v = ∑ s ∈ S, π s v := by
      simpa [LinearMap.sum_apply] using (congrArg (fun f : Module.End K V ↦ f v) hπ_sum_S).symm
    have hfix : ∀ s ∈ S, ρ n.1 (π s v) = π s v := fun s hs ↦
      congrArg (fun f : LinearMap.range (π s) ≃ₗ[K] LinearMap.range (π s) ↦ (f ⟨π s v, ⟨v, rfl⟩⟩).1)
        ((QuotientGroup.eq_one_iff n).mp (congrFun hn ⟨s, hs⟩))
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_congr rfl hfix, ← hv]; rfl
  have hN_dvd : Nat.card N ∣ ∏ s : S, Nat.card (N ⧸ (ρN s).ker) := by
    rw [Nat.card_congr (Equiv.ofInjective diagN hdiagN_inj), ← Nat.card_pi]
    exact Subgroup.card_subgroup_dvd_card diagN.range
  have hN_each : ∀ s : S,
      padicValNat p (Nat.card (N ⧸ (ρN s).ker)) ≤
        padicValNat p (PaperLib.Nat.minkowskiNumber d) := fun s ↦
    ih d (by rw [hm_eq]; nlinarith) (hdim_eq s.1 s.2) ((hP.to_subgroup N).to_quotient (ρN s).ker)
      (QuotientGroup.kerLift (ρN s)) (QuotientGroup.kerLift_injective (ρN s)) fun q ↦ by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ q; obtain ⟨r, hr⟩ := htr_π n.1 s.1
        exact ⟨r, hr ▸ trace_restrict_range_of_idempotent (hπ_idem s.1) (hN_comm n s)⟩
  have hN_bound :
      padicValNat p (Nat.card N) ≤ S.card * padicValNat p (PaperLib.Nat.minkowskiNumber d) := by
    have h1 := padicValNat_le_of_dvd (p := p) Nat.card_pos.ne'
      (Finset.prod_ne_zero_iff.mpr fun s _ ↦ Nat.card_pos.ne') hN_dvd
    simp only [padicValNat_eq_factorization] at h1 ⊢
    rw [Nat.factorization_prod_apply fun s _ ↦ Nat.card_pos.ne'] at h1
    simp_rw [← padicValNat_eq_factorization] at h1 ⊢
    exact le_trans h1 (le_trans (Finset.sum_le_sum fun s _ ↦ hN_each s) (by simp))
  calc padicValNat p (Nat.card P)
      = padicValNat p (Nat.card (P ⧸ N)) + padicValNat p (Nat.card N) := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N,
          padicValNat_mul_eq Nat.card_pos.ne' Nat.card_pos.ne']
    _ ≤ padicValNat p (Nat.factorial S.card) +
          S.card * padicValNat p (PaperLib.Nat.minkowskiNumber d) :=
          add_le_add hQ_bound hN_bound
    _ ≤ padicValNat p (PaperLib.Nat.minkowskiNumber (S.card * d)) :=
          PaperLib.Nat.padicValNat_factorial_add_mul_le_minkowskiNumber (by omega) hd_pos
    _ = padicValNat p (PaperLib.Nat.minkowskiNumber m) := by rw [hm_eq]

private lemma sup_eq_top_of_index_prime_ne {E : Type*} [Group E] {p : ℕ} [hp : Fact p.Prime]
    {H₁ H₂ : Subgroup E} (h1 : H₁.index = p) (h2 : H₂.index = p) (hne : H₁ ≠ H₂) :
    H₁ ⊔ H₂ = ⊤ := by
  have hrel := Subgroup.relIndex_mul_index (le_sup_left : H₁ ≤ H₁ ⊔ H₂); rw [h1] at hrel
  rcases hp.out.eq_one_or_self_of_dvd _ ⟨_, hrel.symm⟩ with h | hp'
  · have hle2 : H₂ ≤ H₁ := le_trans le_sup_right (Subgroup.relIndex_eq_one.mp h)
    have hrel2 := Subgroup.relIndex_mul_index hle2; rw [h2, h1] at hrel2
    exact (hne (le_antisymm (Subgroup.relIndex_eq_one.mp
      (Nat.eq_of_mul_eq_mul_right hp.out.pos (by simpa using hrel2))) hle2)).elim
  · rw [hp'] at hrel
    exact Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_left hp.out.pos (by simpa using hrel))

private lemma elemAbelian_idempotent_system.{w, u, v} {K : Type w} {V : Type u} {P : Type v}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (ρ : P →* (V ≃ₗ[K] V)) (hρ : Function.Injective ρ)
    (htr : ∀ g : P, ∃ q : ℚ, LinearMap.trace K V (ρ g).toLinearMap = (q : K))
    (E : Subgroup P) [E.Normal] (hE_comm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x)
    (hE_pow : ∀ x ∈ E, x ^ p = 1) (hE_card : p ^ 2 ≤ Nat.card E) :
    ∃ (ι : Type v) (_ : Fintype ι) (_ : MulAction P ι) (π : ι → Module.End K V),
      (∀ i, π i * π i = π i) ∧ (∀ i j, i ≠ j → π i * π j = 0) ∧ (∑ i : ι, π i = 1) ∧
      (∀ g i, (ρ g).toLinearMap * π i * (ρ g⁻¹).toLinearMap = π (g • i)) ∧
      (∀ g i, ∃ q : ℚ, LinearMap.trace K V ((ρ g).toLinearMap * π i) = (q : K)) ∧
      (∀ i, π i ≠ 1) := by
  classical
  let _ : CommGroup E :=
    { (inferInstance : Group E) with mul_comm := fun x y ↦ Subtype.ext (hE_comm x.1 x.2 y.1 y.2) }
  have : Fintype E := Fintype.ofFinite E; let ρE : E →* (V ≃ₗ[K] V) := ρ.comp E.subtype
  let _ : Module (ZMod p) (Additive E) := zmodModuleOfPowEqOne fun x ↦ Subtype.ext (hE_pow x.1 x.2)
  obtain ⟨ℋ, hDec, hℋ_mem, hℋ_idx, hsum_idem⟩ := elemAbelian_dual_sum_idem (p := p) ρE
  let _ : ∀ H : Subgroup E, DecidablePred (· ∈ H) := hDec; have havg_mul := subgroupAvg_mul ρE
  let conjSub : P → Subgroup E → Subgroup E := fun g H ↦ H.map (conjAut E g).toMonoidHom
  have hconj_inv : ∀ (g : P) (x : E), conjAut E g (conjAut E g⁻¹ x) = x := fun g x ↦ by
    change (conjAut E g * conjAut E g⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  have hconj_inv' : ∀ (g : P) (x : E), conjAut E g⁻¹ (conjAut E g x) = x := fun g x ↦ by
    change (conjAut E g⁻¹ * conjAut E g) x = x; rw [← map_mul, inv_mul_cancel, map_one]; rfl
  have hconj_mem : ∀ (g : P) (H : Subgroup E), H ∈ ℋ → conjSub g H ∈ ℋ := fun g H hH ↦ by
    obtain ⟨f, hf, rfl⟩ := (hℋ_mem H).mp hH
    let cLin : Additive E →ₗ[ZMod p] Additive E :=
      { toFun := fun v ↦ Additive.ofMul ((conjAut E g⁻¹) (Additive.toMul v))
        map_add' := fun _ _ ↦ map_mul (conjAut E g⁻¹) _ _
        map_smul' := fun c v ↦ by
          change Additive.ofMul ((conjAut E g⁻¹) ((Additive.toMul v) ^ c.val)) =
            c.val • Additive.ofMul ((conjAut E g⁻¹) (Additive.toMul v)); rw [map_pow]; rfl }
    refine (hℋ_mem _).mpr ⟨f.comp cLin, fun h0 ↦ hf (LinearMap.ext fun v ↦ by
      have h1 := congrArg (fun l : Module.Dual (ZMod p) (Additive E) ↦
        l (Additive.ofMul ((conjAut E g) (Additive.toMul v)))) h0
      change f (Additive.ofMul ((conjAut E g⁻¹) ((conjAut E g) (Additive.toMul v)))) = 0 at h1
      rwa [hconj_inv'] at h1), ?_⟩
    ext y; change f (Additive.ofMul ((conjAut E g⁻¹) y)) = 0 ↔ y ∈ conjSub g _
    simp only [conjSub, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun hy ↦ ⟨(conjAut E g⁻¹) y, hy, hconj_inv g y⟩, fun ⟨x, hx, hxy⟩ ↦ by
      rwa [← hxy, hconj_inv']⟩
  let ι := Option ℋ; let π : ι → Module.End K V
    | none => subgroupAvg ρE ⊤ | some H => subgroupAvg ρE H.1 - subgroupAvg ρE ⊤
  let act : MulAction P ι :=
    { smul := fun g ↦ Option.map fun H : ℋ ↦ ⟨conjSub g H.1, hconj_mem g H.1 H.2⟩
      one_smul := by rintro (rfl | H) <;> [rfl; exact congrArg some (Subtype.ext (by
        ext x; simp [conjSub, conjAut]))]
      mul_smul := fun g₁ g₂ ↦ by rintro (rfl | H) <;> [rfl; exact congrArg some (Subtype.ext (by
        change H.1.map (conjAut E (g₁ * g₂)).toMonoidHom =
          (H.1.map (conjAut E g₂).toMonoidHom).map (conjAut E g₁).toMonoidHom
        rw [Subgroup.map_map, map_mul]; rfl))] }
  refine ⟨ι, inferInstance, act, π, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (rfl | H) <;> dsimp only [π]
    · rw [havg_mul, sup_idem]
    · simp only [mul_sub, sub_mul, havg_mul, sup_idem, sup_top_eq, top_sup_eq]; abel
  · rintro (rfl | H₁) (rfl | H₂) hne
    · exact (hne rfl).elim
    · dsimp only [π]; simp only [mul_sub, havg_mul, top_sup_eq, sup_idem, sub_self]
    · dsimp only [π]; simp only [sub_mul, havg_mul, sup_top_eq, sup_idem, sub_self]
    · have hsup := sup_eq_top_of_index_prime_ne (hℋ_idx H₁.1 H₁.2) (hℋ_idx H₂.1 H₂.2)
        fun h ↦ hne (congrArg some (Subtype.ext h))
      dsimp only [π]; simp only [mul_sub, sub_mul, havg_mul, hsup, sup_top_eq, top_sup_eq, sup_idem]
      abel
  · rw [Fintype.sum_option]; change subgroupAvg ρE ⊤ + ∑ H : ℋ, _ = 1
    rwa [Finset.sum_coe_sort ℋ fun H ↦ subgroupAvg ρE H - subgroupAvg ρE ⊤]
  · intro g i
    have hconj_avg : ∀ H : Subgroup E,
        (ρ g).toLinearMap * subgroupAvg ρE H * (ρ g⁻¹).toLinearMap =
          subgroupAvg ρE (conjSub g H) := fun H ↦ by
      dsimp only [subgroupAvg]
      rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
        Nat.card_congr (MulEquiv.subgroupMap (conjAut E g) H).toEquiv]; congr 1
      refine Finset.sum_nbij (fun x ↦ conjAut E g x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, (Finset.mem_filter.mp hx).2, rfl⟩)
        (fun _ _ _ _ h ↦ (conjAut E g).injective h)
        (fun y hy ↦ let ⟨x, hx, hxy⟩ := (Finset.mem_filter.mp hy).2
          ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), hxy⟩)
        fun x _ ↦ by
          change (ρ g).toLinearMap * (ρ x.1).toLinearMap * (ρ g⁻¹).toLinearMap =
            (ρ (g * x.1 * g⁻¹)).toLinearMap; rw [toLinearMap_rep_mul, toLinearMap_rep_mul]
    have htop : conjSub g ⊤ = ⊤ := by
      ext x; simp only [conjSub, Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
      exact ⟨(conjAut E g).symm x, (conjAut E g).apply_symm_apply x⟩
    cases i with
    | none => change _ * subgroupAvg ρE ⊤ * _ = subgroupAvg ρE ⊤; rw [hconj_avg ⊤, htop]
    | some H => dsimp only [π]; rw [mul_sub, sub_mul, hconj_avg H.1, hconj_avg ⊤, htop]; rfl
  · intro g i
    have htr_avg : ∀ H : Subgroup E,
        ∃ q : ℚ, LinearMap.trace K V ((ρ g).toLinearMap * subgroupAvg ρE H) = (q : K) := fun H ↦ by
      dsimp only [subgroupAvg]; rw [mul_smul_comm, Finset.mul_sum, map_smul, map_sum]
      choose qf hqf using fun x : E ↦ htr (g * x.1)
      refine ⟨(Nat.card H : ℚ)⁻¹ * ∑ x ∈ Finset.univ.filter (· ∈ H), qf x, ?_⟩
      push_cast; rw [smul_eq_mul]; congr 1
      exact Finset.sum_congr rfl fun x _ ↦ by
        change LinearMap.trace K V ((ρ g).toLinearMap * (ρ x.1).toLinearMap) = _
        rw [toLinearMap_rep_mul, hqf x]
    cases i with
    | none => exact htr_avg ⊤
    | some H =>
      obtain ⟨q₁, hq₁⟩ := htr_avg H.1; obtain ⟨q₂, hq₂⟩ := htr_avg ⊤
      exact ⟨q₁ - q₂, by dsimp only [π]; rw [mul_sub, map_sub, hq₁, hq₂]; push_cast; rfl⟩
  · intro i hi
    have htriv : ∀ H : Subgroup E, subgroupAvg ρE H = 1 → Nat.card H = 1 := fun H hH1 ↦ by
      rw [Nat.card_eq_one_iff_unique]
      have hmul : ∀ x : H, (ρ x.1.1).toLinearMap = 1 := fun x ↦ by
        simpa [hH1, ρE] using subgroupAvg_mul_left ρE x.2
      exact ⟨⟨fun x y ↦ Subtype.ext (Subtype.ext (hρ (LinearEquiv.ext fun v ↦
        (congrArg (fun f : Module.End K V ↦ f v) (hmul x)).trans
        (congrArg (fun f : Module.End K V ↦ f v) (hmul y)).symm)))⟩, ⟨1⟩⟩
    cases i with
    | none =>
      have h1 := htriv ⊤ hi; rw [Nat.card_congr Subgroup.topEquiv.toEquiv] at h1
      nlinarith [hp.out.two_le]
    | some H =>
      have hi' : subgroupAvg ρE H.1 - subgroupAvg ρE ⊤ = 1 := hi
      have htop0 : subgroupAvg ρE ⊤ = 0 := by
        have h1 := congrArg (fun f : Module.End K V ↦ subgroupAvg ρE ⊤ * f) hi'
        simp only [mul_sub, havg_mul, top_sup_eq, sup_idem, sub_self, mul_one] at h1; exact h1.symm
      rw [htop0, sub_zero] at hi'
      have hE_eq := Subgroup.index_mul_card H.1
      rw [hℋ_idx H.1 H.2, htriv H.1 hi', mul_one] at hE_eq; nlinarith [hp.out.two_le]

private lemma padicValNat_card_le_minkowskiNumber_of_isPGroup.{w, u, v}
    {K : Type w} [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime] :
    ∀ m : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = m →
      ∀ {P : Type v} [Group P] [Finite P], IsPGroup p P →
        ∀ (ρ : P →* (V ≃ₗ[K] V)), Function.Injective ρ →
          (∀ g : P, ∃ q : ℚ, LinearMap.trace K V (ρ g).toLinearMap = (q : K)) →
          padicValNat p (Nat.card P) ≤ padicValNat p (PaperLib.Nat.minkowskiNumber m) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ _ _ hm P _ _ hP ρ hρ htr; classical
    have : Fintype P := Fintype.ofFinite P
    by_cases hm0 : m = 0
    · subst hm0; have : Subsingleton V := Module.finrank_zero_iff.mp hm
      have hsubP : Subsingleton P := ⟨fun _ _ ↦ hρ (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)⟩
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hsubP, ⟨1⟩⟩, padicValNat_eq_factorization,
        Nat.factorization_one, Finsupp.zero_apply]; exact Nat.zero_le _
    obtain ⟨A, hA_norm, hA_comm, hA_cent⟩ := exists_maximal_abelian_normal_subgroup hP
    have : A.Normal := hA_norm
    by_cases hA_cyc : IsCyclic A
    · exact pGroup_cyclic_case hm hP ρ hρ htr A hA_cent hA_cyc
    · have hE_card_ge := sq_le_card_pTorsion_of_not_isCyclic (hP.to_subgroup A)
        (fun x y ↦ Subtype.ext (hA_comm x.1 x.2 y.1 y.2)) hA_cyc
      let E : Subgroup P :=
        { carrier := {x : P | x ∈ A ∧ x ^ p = 1}
          mul_mem' := fun {x y} hx hy ↦ ⟨A.mul_mem hx.1 hy.1, by
            rw [Commute.mul_pow (hA_comm x hx.1 y hy.1) p, hx.2, hy.2, mul_one]⟩
          one_mem' := ⟨A.one_mem, one_pow p⟩
          inv_mem' := fun {x} hx ↦ ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
      have : E.Normal := ⟨fun x hx g ↦
        ⟨hA_norm.conj_mem x hx.1 g, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩
      have hE_card : p ^ 2 ≤ Nat.card E := by
        rwa [← Nat.card_congr ⟨fun a : {a : A // a ^ p = 1} ↦ ⟨a.1.1, a.1.2,
          by simpa using congrArg Subtype.val a.2⟩,
          fun x ↦ ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
      obtain ⟨ι, _, _, π, hπ_idem, hπ_orth, hπ_sum, hconj_π, htr_π, hπ_ne1⟩ :=
        elemAbelian_idempotent_system ρ hρ htr E (fun x hx y hy ↦ hA_comm x hx.1 y hy.1)
          (fun _ hx ↦ hx.2) hE_card
      let S : Finset ι := Finset.univ.filter (fun i ↦ π i ≠ 0)
      have hS_ne : S.Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
        have h10 : (1 : Module.End K V) = 0 := hπ_sum ▸ Finset.sum_eq_zero fun i _ ↦
          by_contra fun hne ↦
            Finset.notMem_empty i (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have : Subsingleton V := ⟨fun v₁ v₂ ↦ by
          rw [show v₁ = 0 from congrArg (fun f : Module.End K V ↦ f v₁) h10,
            show v₂ = 0 from congrArg (fun f : Module.End K V ↦ f v₂) h10]⟩
        exact hm0 (hm.symm.trans Module.finrank_zero_of_subsingleton)
      have hS_inv : ∀ (g : P) (i : ι), i ∈ S → g • i ∈ S := fun g i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, fun h0 ↦ hi.2 ?_⟩
        have hgl : (ρ g⁻¹).toLinearMap * (ρ g).toLinearMap = 1 := by
          rw [toLinearMap_rep_mul, inv_mul_cancel, toLinearMap_rep_one]
        calc π i = (ρ g⁻¹).toLinearMap * ((ρ g).toLinearMap * π i * (ρ g⁻¹).toLinearMap) *
              (ρ g).toLinearMap := by
                simp only [← mul_assoc]; rw [hgl, one_mul, mul_assoc, hgl, mul_one]
          _ = 0 := by rw [hconj_π g i, h0, mul_zero, zero_mul]
      have hπ_sum_S : ∑ i ∈ S, π i = 1 :=
        hπ_sum ▸ Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
          rw [Finset.mem_filter] at hi; push Not at hi; exact hi (Finset.mem_univ i)
      obtain ⟨s₀, hs₀⟩ := hS_ne
      let O : Finset ι := Finset.univ.image (fun g : P ↦ g • s₀)
      have hO_sub : O ⊆ S := fun i hi ↦
        let ⟨g, _, hg⟩ := Finset.mem_image.mp hi; hg ▸ hS_inv g s₀ hs₀
      by_cases hOS : O ≠ S
      · let e : Module.End K V := ∑ i ∈ O, π i
        have he_mul : ∀ j : ι, e * π j = if j ∈ O then π j else 0 := fun j ↦ by
          dsimp only [e]; rw [Finset.sum_mul]; split_ifs with hj
          · rw [Finset.sum_eq_single j (fun i _ hij ↦ hπ_orth i j hij) (fun h ↦ (h hj).elim),
              hπ_idem j]
          · exact Finset.sum_eq_zero fun i hi ↦ hπ_orth i j fun hij ↦ hj (hij ▸ hi)
        have he_idem : e * e = e := by
          change e * ∑ j ∈ O, π j = ∑ j ∈ O, π j; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [he_mul j, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
        have he_ne0 : e ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hs₀).2 <| by
          have hs0_O : s₀ ∈ O := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, one_smul P s₀⟩
          have h1 := he_mul s₀
          rw [ite_eq_left_iff.mpr fun h ↦ (h hs0_O).elim, h0, zero_mul] at h1; exact h1.symm
        have he_ne1 : e ≠ 1 := fun h1 ↦ by
          obtain ⟨j, hjS, hjO⟩ := Finset.exists_of_ssubset
            ⟨hO_sub, fun h ↦ hOS (Finset.Subset.antisymm hO_sub h)⟩
          have h0 := he_mul j; rw [ite_eq_right_iff.mpr fun h ↦ (hjO h).elim, h1, one_mul] at h0
          exact (Finset.mem_filter.mp hjS).2 h0
        have he_comm : ∀ g : P, (ρ g).toLinearMap * e = e * (ρ g).toLinearMap := fun g ↦
          rep_comm_of_conj_eq ρ (by
            dsimp only [e]; rw [Finset.mul_sum, Finset.sum_mul,
              Finset.sum_congr rfl fun i _ ↦ hconj_π g i]
            refine Finset.sum_nbij (g • ·)
              (fun i hi ↦ let ⟨h, _, hh⟩ := Finset.mem_image.mp hi
                Finset.mem_image.mpr ⟨g * h, Finset.mem_univ _, by rw [mul_smul, hh]⟩)
              (fun _ _ _ _ h ↦ by simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) h)
              (fun i hi ↦ let ⟨h, _, hh⟩ := Finset.mem_image.mp hi
                ⟨(g⁻¹ * h) • s₀, Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨g⁻¹ * h, Finset.mem_univ _, rfl⟩), by simp [← mul_smul, hh]⟩) (fun _ _ ↦ rfl))
        have htr_e : ∀ g : P, ∃ q : ℚ, LinearMap.trace K V ((ρ g).toLinearMap * e) = (q : K) :=
          fun g ↦ by
            dsimp only [e]; rw [Finset.mul_sum, map_sum]; choose qf hqf using fun i : ι ↦ htr_π g i
            exact ⟨∑ i ∈ O, qf i, by push_cast; exact Finset.sum_congr rfl fun i _ ↦ hqf i⟩
        exact pGroup_partition_step hm hP ρ hρ ih he_idem he_ne0 he_ne1 he_comm htr htr_e
      · push Not at hOS
        have hS_trans : ∀ s ∈ S, ∃ g : P, g • s₀ = s := fun s hs ↦
          let ⟨g, _, hg⟩ := Finset.mem_image.mp (hOS.symm ▸ hs); ⟨g, hg⟩
        have hS_card_ge2 : 2 ≤ S.card := by
          by_contra hlt2; obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp
            (show S.card = 1 by have := Finset.card_pos.mpr ⟨s₀, hs₀⟩; omega)
          exact hπ_ne1 i₀ (by rw [← hπ_sum_S, hi₀, Finset.sum_singleton])
        exact pGroup_imprimitive_step hm hP ρ hρ ih π S hπ_idem hπ_sum_S hconj_π htr_π
          hS_inv s₀ (Finset.mem_filter.mp hs₀).2 hS_trans hS_card_ge2

/-! ### Minkowski--Schur--Serre divisibility theorem and specializations -/

namespace PaperLib.Nat

/-- **Minkowski--Schur--Serre theorem** (vector-space form): for any field $K$ of characteristic
zero, any finite-dimensional $K$-vector space $V$, any finite group $G$, and any faithful
representation $\rho : G \to \mathrm{GL}(V)$ whose traces lie in $\mathbb{Q}$, the order $|G|$
divides the Minkowski number $M(\dim_K V)$. -/
theorem card_dvd_minkowskiNumber_of_linearEquiv_rational_trace
    {K V G : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Group G] [Finite G] (ρ : G →* (V ≃ₗ[K] V)) (hρ : Function.Injective ρ)
    (htr : ∀ g : G, ∃ q : ℚ, LinearMap.trace K V (ρ g).toLinearMap = (q : K)) :
    Nat.card G ∣ minkowskiNumber (Module.finrank K V) := by
  rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' (minkowskiNumber_ne_zero _)]
  intro p; by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have hP_val : padicValNat p (Nat.card P) = (Nat.card G).factorization p := by
      rw [P.card_eq_multiplicity, padicValNat_eq_factorization, Nat.factorization_pow_self hp]
    have hbound := padicValNat_card_le_minkowskiNumber_of_isPGroup (p := p) (Module.finrank K V)
      rfl P.isPGroup (ρ.comp (P : Subgroup G).subtype) (hρ.comp Subtype.coe_injective)
      (fun g ↦ htr g.1)
    rwa [hP_val, padicValNat_eq_factorization] at hbound
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Minkowski--Schur--Serre theorem** (matrix form): for any field $K$ of characteristic zero,
any finite group $G$, and any faithful matrix representation $\rho : G \to \mathrm{GL}_m(K)$ whose
traces lie in $\mathbb{Q}$, the order $|G|$ divides the Minkowski number $M(m)$. -/
theorem card_dvd_minkowskiNumber_of_rational_trace {K G : Type*} [Field K] [CharZero K] [Group G]
    [Finite G] {m : ℕ} (ρ : G →* GL (Fin m) K) (hρ : Function.Injective ρ)
    (htr : ∀ g : G, ∃ q : ℚ, (ρ g : Matrix (Fin m) (Fin m) K).trace = (q : K)) :
    Nat.card G ∣ minkowskiNumber m := by
  let toEquiv : GL (Fin m) K ≃* ((Fin m → K) ≃ₗ[K] (Fin m → K)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)
  have h1 := card_dvd_minkowskiNumber_of_linearEquiv_rational_trace
    (toEquiv.toMonoidHom.comp ρ) (toEquiv.injective.comp hρ) fun g ↦ by
      obtain ⟨q, hq⟩ := htr g; refine ⟨q, ?_⟩; rw [← hq]
      have htoLin : ((toEquiv (ρ g)) : (Fin m → K) →ₗ[K] (Fin m → K)) =
          Matrix.toLin' (ρ g : Matrix (Fin m) (Fin m) K) := by ext v i; simp [toEquiv]
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, htoLin, Matrix.trace_toLin'_eq]
  simpa [Module.finrank_fin_fun] using h1

/-- Every finite group admitting a faithful representation into $\mathrm{GL}_m(\mathbb{Q})$ has
order dividing $M(m)$. -/
theorem card_dvd_minkowskiNumber_of_injective_GL_rat {G : Type*} [Group G] [Finite G] {m : ℕ}
    (ρ : G →* GL (Fin m) ℚ) (hρ : Function.Injective ρ) : Nat.card G ∣ minkowskiNumber m :=
  card_dvd_minkowskiNumber_of_rational_trace ρ hρ fun g ↦
    ⟨(ρ g : Matrix (Fin m) (Fin m) ℚ).trace, by simp⟩

/-- Every finite subgroup of $\mathrm{GL}_m(\mathbb{Q})$ has order dividing $M(m)$. -/
theorem card_dvd_minkowskiNumber_of_subgroup_GL_rat {m : ℕ} (G : Subgroup (GL (Fin m) ℚ))
    [Finite G] : Nat.card G ∣ minkowskiNumber m :=
  card_dvd_minkowskiNumber_of_injective_GL_rat G.subtype Subtype.coe_injective

/-- Every finite group admitting a faithful representation into $\mathrm{GL}_m(\mathbb{Z})$ has
order dividing $M(m)$. -/
theorem card_dvd_minkowskiNumber_of_injective_GL_int {G : Type*} [Group G] [Finite G] {m : ℕ}
    (ρ : G →* GL (Fin m) ℤ) (hρ : Function.Injective ρ) : Nat.card G ∣ minkowskiNumber m := by
  let mapGL : GL (Fin m) ℤ →* GL (Fin m) ℚ := Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom
  have hmap : Function.Injective mapGL := fun _ _ hAB ↦ Units.ext <| Matrix.ext fun i j ↦
    Int.cast_injective (congrArg (fun U : GL (Fin m) ℚ ↦ (U : Matrix (Fin m) (Fin m) ℚ) i j) hAB)
  exact card_dvd_minkowskiNumber_of_injective_GL_rat (mapGL.comp ρ) (hmap.comp hρ)

/-- Every finite subgroup of $\mathrm{GL}_m(\mathbb{Z})$ has order dividing $M(m)$. -/
theorem card_dvd_minkowskiNumber_of_subgroup_GL_int {m : ℕ} (G : Subgroup (GL (Fin m) ℤ))
    [Finite G] : Nat.card G ∣ minkowskiNumber m :=
  card_dvd_minkowskiNumber_of_injective_GL_int G.subtype Subtype.coe_injective

/-- Every finite group acting faithfully by $\mathbb{Z}$-linear automorphisms on a finitely
generated free $\mathbb{Z}$-module $M$ has order dividing $M(\mathrm{rank}_{\mathbb{Z}} M)$. -/
theorem card_dvd_minkowskiNumber_of_linearEquiv_int {G M : Type*} [Group G] [Finite G]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (ρ : G →* (M ≃ₗ[ℤ] M))
    (hρ : Function.Injective ρ) : Nat.card G ∣ minkowskiNumber (Module.finrank ℤ M) := by
  classical
  let b0 := Module.Free.chooseBasis ℤ M
  let b := b0.reindex (Finite.equivFinOfCardEq (Module.finrank_eq_nat_card_basis b0).symm)
  let toGL := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ M).symm.trans
    (Matrix.GeneralLinearGroup.toLin' b).symm
  exact card_dvd_minkowskiNumber_of_injective_GL_int (toGL.toMonoidHom.comp ρ)
    (toGL.injective.comp hρ)

/-! ### Concrete sharpness witnesses in $\mathrm{GL}_2(\mathbb{Z})$ -/

private def dihedralGLHom {n : ℕ} [NeZero n] (r s : GL (Fin 2) ℤ)
    (hr : r ^ n = 1) (hs : s * s = 1) (hconj : s * r * s = r⁻¹) :
    DihedralGroup n →* GL (Fin 2) ℤ where
  toFun | .r i => r ^ i.val | .sr i => s * r ^ i.val
  map_one' := by change r ^ (0 : ZMod n).val = 1; simp
  map_mul' g₁ g₂ := by
    have hpow : ∀ k : ℕ, r ^ (k % n) = r ^ k := fun k ↦ by
      conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, hr, one_pow, mul_one]
    have hconj_pow : ∀ k : ℕ, s * r ^ k * s = r⁻¹ ^ k := fun k ↦ by
      induction k with
      | zero => simpa using hs
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih, ← hconj]; simp only [← mul_assoc]
        rw [mul_assoc (s * r ^ k) s s, hs, mul_one]
    have hsr : ∀ i : ZMod n, s * r ^ i.val * s = r ^ (-i).val := fun i ↦ (hconj_pow i.val).trans <|
      by rw [inv_pow, ← mul_right_inj (r ^ i.val), mul_inv_cancel, ← pow_add, ← hpow,
        ← ZMod.val_add, add_neg_cancel, ZMod.val_zero, pow_zero]
    cases g₁ <;> cases g₂ <;> rename_i i j
    · change r ^ (i + j).val = r ^ i.val * r ^ j.val; rw [ZMod.val_add, hpow, pow_add]
    · change s * r ^ (j - i).val = r ^ i.val * (s * r ^ j.val)
      rw [sub_eq_add_neg, add_comm, ZMod.val_add, hpow, pow_add, ← hsr i]
      simp only [← mul_assoc, hs, one_mul]
    · change s * r ^ (i + j).val = (s * r ^ i.val) * r ^ j.val
      rw [ZMod.val_add, hpow, pow_add, mul_assoc]
    · change r ^ (j - i).val = (s * r ^ i.val) * (s * r ^ j.val)
      rw [sub_eq_add_neg, add_comm, ZMod.val_add, hpow, pow_add, ← hsr i, mul_assoc, mul_assoc]

/-- Sharpness witness in $\mathrm{GL}_2(\mathbb{Z})$: $D_4$ embeds as a subgroup of order $8$. -/
theorem exists_subgroup_GL_int_two_card_eight :
    ∃ G : Subgroup (GL (Fin 2) ℤ), Finite G ∧ Nat.card G = 8 := by
  let r4 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 0]]
  let s4 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]
  let f := dihedralGLHom (n := 4) ⟨r4, -r4, by decide, by decide⟩ ⟨s4, s4, by decide, by decide⟩
    (Units.ext (by decide)) (Units.ext (by decide)) (Units.ext (by decide))
  have hinj : Function.Injective f := fun g₁ g₂ h ↦ by
    have hv := congrArg Units.val h; cases g₁ <;> cases g₂ <;>
      (rename_i i j; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hv (by decide))
  exact ⟨f.range, inferInstance,
    (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm.trans DihedralGroup.nat_card⟩

/-- Sharpness witness in $\mathrm{GL}_2(\mathbb{Z})$: $D_6$ embeds as a subgroup of order $12$. -/
theorem exists_subgroup_GL_int_two_card_twelve :
    ∃ G : Subgroup (GL (Fin 2) ℤ), Finite G ∧ Nat.card G = 12 := by
  let r6 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 1]]
  let r6i : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![-1, 0]]
  let s6 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
  let f := dihedralGLHom (n := 6) ⟨r6, r6i, by decide, by decide⟩ ⟨s6, s6, by decide, by decide⟩
    (Units.ext (by decide)) (Units.ext (by decide)) (Units.ext (by decide))
  have hinj : Function.Injective f := fun g₁ g₂ h ↦ by
    have hv := congrArg Units.val h; cases g₁ <;> cases g₂ <;>
      (rename_i i j; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hv (by decide))
  exact ⟨f.range, inferInstance,
    (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm.trans DihedralGroup.nat_card⟩

/-- The least common multiple of the realized orders $8$ and $12$ in $\mathrm{GL}_2(\mathbb{Z})$
equals $M(2) = 24$. -/
theorem lcm_eight_twelve_eq_minkowskiNumber_two : Nat.lcm 8 12 = minkowskiNumber 2 := by decide

/-- The set-level least common multiple of the orders of all finite subgroups of
$\mathrm{GL}_2(\mathbb{Z})$ equals $M(2) = 24$. -/
theorem setLcm_card_subgroup_GL_int_two :
    setLcm {n : ℕ | ∃ G : Subgroup (GL (Fin 2) ℤ), Finite G ∧ Nat.card G = n} =
      minkowskiNumber 2 := by
  refine setLcm_eq_of_isSetLcm (minkowskiNumber_pos 2) ((isSetLcm_iff _ _).mpr ⟨?_, ?_⟩)
  · rintro n ⟨G, hG, rfl⟩; exact card_dvd_minkowskiNumber_of_subgroup_GL_int G
  · intro k hk; rw [← lcm_eight_twelve_eq_minkowskiNumber_two]
    exact Nat.lcm_dvd (hk 8 exists_subgroup_GL_int_two_card_eight)
      (hk 12 exists_subgroup_GL_int_two_card_twelve)

end PaperLib.Nat
