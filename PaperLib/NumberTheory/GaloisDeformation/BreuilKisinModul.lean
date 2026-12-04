module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-Height Breuil-Kisin Modules and Kisin's Flat Framed Lifting Quotients

This module formalizes Mark Kisin's finite-$E$-height Breuil-Kisin $\varphi$-modules over
$\mathfrak{S}_R = R\llbracket u \rrbracket$ and the closed reduced $p$-torsion-free framed Galois
lifting quotients $R^{\square, \le h}$, following M. Kisin (2006, *Progr. Math.* 253, pp. 459-496)
and M. Kisin (2008, *J. Amer. Math. Soc.* 21, pp. 513-546, Sections 1-2 and Proposition 1.6.4):
Frobenius lifts (`frobPoly`, `frobSeries`), pure Eisenstein polynomials (`pureEisenstein`),
cokernel height (`frobSpan`, `HasHeightLe`), framed rank-$d$ lattices (`BreuilKisinLattice`,
`IsFiniteHeight`, `semilinearFrob`, `adjugateLattice`), stability under `shiftHeight`, `baseChange`,
`directSum`, `tensorLattice`, and `dualLattice`, morphisms and generic-fiber rigidity
(`BreuilKisinHom`, `IsFrobMorphism`, `compHom`, `transMat_unique_of_mod_u_eq`), Kisin's cut-out
ideals (`defectIdeal`, `primeSaturation`, `kisinIdeal`, `kisinQuotHom`), framed lifting algebras
(`FramedLiftAlgebra`, `IsHeightLift`, `mapFramedLift`), rank-$2$/$3$ ground producers, and
four `sharpness_*` counterexamples.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.BreuilKisinModul

open Polynomial

/-! ### 1. Coefficient Frobenius Lifts and Pure Eisenstein Polynomials -/

/-- Polynomial Frobenius lift $\varphi_{\mathrm{poly}}$ on $R[u]$ sending $u \mapsto u^p$. -/
noncomputable def frobPoly {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) : R[X] →+* R[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp σ) (Polynomial.X ^ p)

/-- On constant polynomials, `frobPoly σ p` applies the coefficient endomorphism `σ`. -/
@[scoped simp]
theorem frobPoly_C {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) (r : R) :
    frobPoly σ p (Polynomial.C r) = Polynomial.C (σ r) := by
  change Polynomial.eval₂ (Polynomial.C.comp σ) (Polynomial.X ^ p) (Polynomial.C r) = _
  rw [Polynomial.eval₂_C, RingHom.comp_apply]

/-- On the indeterminate $u$, `frobPoly σ p` raises $u$ to the $p$-th power $u^p$. -/
@[scoped simp]
theorem frobPoly_X {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) :
    frobPoly σ p Polynomial.X = Polynomial.X ^ p := by
  change Polynomial.eval₂ (Polynomial.C.comp σ) (Polynomial.X ^ p) Polynomial.X = _
  rw [Polynomial.eval₂_X]

/-- Breuil-Kisin Frobenius $\varphi_{\mathfrak{S}}$ on $R\llbracket u \rrbracket$ ($u \to u^p$). -/
noncomputable def frobSeries {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [hp : NeZero p] :
    PowerSeries R →+* PowerSeries R :=
  (PowerSeries.expand p hp.out).toRingHom.comp (PowerSeries.map σ)

/-- On constant power series, `frobSeries σ p` applies `σ` to the constant scalar. -/
@[scoped simp]
theorem frobSeries_C {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [hp : NeZero p] (r : R) :
    frobSeries σ p (PowerSeries.C r) = PowerSeries.C (σ r) := by
  change PowerSeries.expand p hp.out (PowerSeries.map σ (PowerSeries.C r)) = PowerSeries.C (σ r)
  rw [PowerSeries.map_C, PowerSeries.expand_C]

/-- On the uniformizer variable $u$, `frobSeries σ p` sends $u \mapsto u^p$. -/
@[scoped simp]
theorem frobSeries_X {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [hp : NeZero p] :
    frobSeries σ p PowerSeries.X = PowerSeries.X ^ p := by
  change PowerSeries.expand p hp.out (PowerSeries.map σ PowerSeries.X) = PowerSeries.X ^ p
  rw [PowerSeries.map_X, PowerSeries.expand_X]

/-- Evaluating a Frobenius-twisted power series modulo $u$ applies `σ` to its constant term. -/
@[scoped simp]
theorem constantCoeff_frobSeries {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [hp : NeZero p]
    (f : PowerSeries R) :
    PowerSeries.constantCoeff (frobSeries σ p f) = σ (PowerSeries.constantCoeff f) := by
  change PowerSeries.constantCoeff (PowerSeries.expand p hp.out (PowerSeries.map σ f)) = _
  rw [PowerSeries.constantCoeff_expand p hp.out, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Embedding $R[u] \to R\llbracket u \rrbracket$ intertwines `frobPoly` and `frobSeries`. -/
theorem coe_frobPoly_eq_frobSeries {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [hp : NeZero p]
    (P : R[X]) :
    ((frobPoly σ p P : R[X]) : PowerSeries R) = frobSeries σ p (P : PowerSeries R) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, Polynomial.coe_add, Polynomial.coe_add, map_add, hP, hQ]
  | monomial n a =>
    have hmon : (Polynomial.monomial n a : R[X]) = Polynomial.C a * Polynomial.X ^ n :=
      Polynomial.C_mul_X_pow_eq_monomial.symm
    rw [hmon, map_mul, map_pow, frobPoly_C, frobPoly_X, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, frobSeries_C,
      frobSeries_X, ← pow_mul, mul_comm p n]

/-- Base change along $\alpha \colon R \to+* S$ intertwining $\sigma_R, \sigma_S$ commutes with
`frobSeries`. -/
theorem map_frobSeries_comm {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (σR : R →+* R) (σS : S →+* S) (p : ℕ) [hp : NeZero p] (hα : α.comp σR = σS.comp α)
    (f : PowerSeries R) :
    PowerSeries.map α (frobSeries σR p f) = frobSeries σS p (PowerSeries.map α f) := by
  ext n
  change PowerSeries.coeff n (PowerSeries.map α
      (PowerSeries.expand p hp.out (PowerSeries.map σR f))) =
    PowerSeries.coeff n (PowerSeries.expand p hp.out (PowerSeries.map σS (PowerSeries.map α f)))
  rw [PowerSeries.coeff_map]
  by_cases hdvd : p ∣ n
  · rcases hdvd with ⟨q, rfl⟩
    rw [PowerSeries.coeff_expand_mul p hp.out, PowerSeries.coeff_expand_mul p hp.out,
      PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact RingHom.congr_fun hα (PowerSeries.coeff q f)
  · rw [PowerSeries.coeff_expand_of_not_dvd p hp.out _ hdvd,
      PowerSeries.coeff_expand_of_not_dvd p hp.out _ hdvd, map_zero]

/-- $u$-adic Frobenius degree expansion: if $p \ge 2$, $k \ge 1$, and $g$ vanishes below degree $k$,
then $\varphi_{\mathfrak{S}}(g)$ vanishes in degree $k$. -/
theorem coeff_frobSeries_zero_of_lt {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ)
    [hp : NeZero p] (hp2 : 2 ≤ p) {g : PowerSeries R} {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ m : ℕ, m < k → PowerSeries.coeff m g = 0) :
    PowerSeries.coeff k (frobSeries σ p g) = 0 := by
  change PowerSeries.coeff k (PowerSeries.expand p hp.out (PowerSeries.map σ g)) = 0
  by_cases hdvd : p ∣ k
  · rcases hdvd with ⟨q, rfl⟩
    rw [PowerSeries.coeff_expand_mul p hp.out, PowerSeries.coeff_map]
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [mul_zero] at hk
      omega
    · have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      rw [hvan q (by nlinarith), map_zero]
  · exact PowerSeries.coeff_expand_of_not_dvd p hp.out (PowerSeries.map σ g) hdvd

/-- Pure Eisenstein polynomial $E_{e, \varpi}(u) = u^e + \varpi \in R[u]$. -/
noncomputable def pureEisenstein {R : Type*} [CommRing R] (e : ℕ) (ϖ : R) : R[X] :=
  Polynomial.X ^ e + Polynomial.C ϖ

/-- For $e \ge 1$, the constant term of `pureEisenstein e ϖ` equals the uniformizer scalar `ϖ`. -/
@[scoped simp]
theorem pureEisenstein_coeff_zero {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e) (ϖ : R) :
    (pureEisenstein e ϖ).coeff 0 = ϖ := by
  have hne : (0 : ℕ) ≠ e := by omega
  rw [pureEisenstein, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_add, Polynomial.coeff_C_zero]

private theorem degree_C_lt_X_pow {R : Type*} [CommRing R] [Nontrivial R] {e : ℕ} (he : 1 ≤ e)
    (ϖ : R) : (Polynomial.C ϖ).degree < (Polynomial.X ^ e : R[X]).degree :=
  calc
    (Polynomial.C ϖ).degree ≤ 0 := Polynomial.degree_C_le
    _ < (e : WithBot ℕ) := by exact_mod_cast (show 0 < e by omega)
    _ = (Polynomial.X ^ e : R[X]).degree := (Polynomial.degree_X_pow e).symm

/-- For every $e \ge 1$ and $\varpi \in R$, `pureEisenstein e ϖ` is monic. -/
theorem pureEisenstein_monic {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e) (ϖ : R) :
    (pureEisenstein e ϖ).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow e) (degree_C_lt_X_pow he ϖ)

/-- Over a nontrivial commutative ring $R$, `pureEisenstein e ϖ` has degree $e$ when $e \ge 1$. -/
theorem pureEisenstein_degree {R : Type*} [CommRing R] [Nontrivial R] {e : ℕ} (he : 1 ≤ e)
    (ϖ : R) : (pureEisenstein e ϖ).degree = (e : WithBot ℕ) := by
  rw [pureEisenstein, Polynomial.degree_add_eq_left_of_degree_lt (degree_C_lt_X_pow he ϖ),
    Polynomial.degree_X_pow]

/-- When $e \ge 1$, $P \neq \top$, and $\varpi \in P \setminus P^2$, `pureEisenstein e ϖ` is
Eisenstein at $P$. -/
theorem pureEisenstein_isEisensteinAt {R : Type*} [CommRing R] {P : Ideal R} {e : ℕ} {ϖ : R}
    (he : 1 ≤ e) (hP : P ≠ ⊤) (hmem : ϖ ∈ P) (hnot : ϖ ∉ P ^ 2) :
    (pureEisenstein e ϖ).IsEisensteinAt P := by
  have hnt : Nontrivial R :=
    ⟨⟨0, 1, fun h01 ↦ hP ((Ideal.eq_top_iff_one P).mpr (h01 ▸ P.zero_mem))⟩⟩
  refine Polynomial.Monic.isEisensteinAt_of_mem_of_notMem (pureEisenstein_monic he ϖ) hP ?_ ?_
  · intro n hn
    have hdeg : (pureEisenstein e ϖ).natDegree = e :=
      Polynomial.natDegree_eq_of_degree_eq_some (pureEisenstein_degree he ϖ)
    have hne : n ≠ e := by omega
    rw [pureEisenstein, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_add]
    by_cases hn0 : n = 0
    · subst hn0
      rw [Polynomial.coeff_C_zero]
      exact hmem
    · rw [Polynomial.coeff_C_of_ne_zero hn0]
      exact P.zero_mem
  · exact (pureEisenstein_coeff_zero he ϖ).symm ▸ hnot

private theorem constantCoeff_coe_poly {R : Type*} [CommRing R] (E : R[X]) :
    PowerSeries.constantCoeff (E : PowerSeries R) = E.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]

/-- Any polynomial $E(u) \in R[u]$ of degree $\ge 1$ that is Eisenstein at $P \neq \top$ maps to a
non-unit in $R\llbracket u \rrbracket$. -/
theorem not_isUnit_coe_of_eisenstein {R : Type*} [CommRing R] {P : Ideal R} {E : R[X]}
    (hP : P ≠ ⊤) (hdeg : 1 ≤ E.degree) (hE : E.IsEisensteinAt P) :
    ¬ IsUnit (E : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe_poly]
  intro hu
  have hpos : 0 < E.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) hdeg)
  exact hP (Ideal.eq_top_of_isUnit_mem P (hE.mem hpos) hu)

/-! ### 2. Module-Theoretic Cokernel Height and Framed Breuil-Kisin Lattices -/

/-- Submodule of $M$ spanned by the image of a $\varphi_{\mathfrak{S}}$-semilinear Frobenius map. -/
noncomputable def frobSpan {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} [NeZero p]
    {M : Type*} [AddCommGroup M] [Module (PowerSeries R) M]
    (φM : M →ₛₗ[frobSeries σ p] M) : Submodule (PowerSeries R) M :=
  Submodule.span (PowerSeries R) (Set.range φM)

/-- Every Frobenius value $\varphi_M(m)$ belongs to `frobSpan φM`. -/
theorem apply_mem_frobSpan {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} [NeZero p]
    {M : Type*} [AddCommGroup M] [Module (PowerSeries R) M]
    (φM : M →ₛₗ[frobSeries σ p] M) (m : M) : φM m ∈ frobSpan φM :=
  Submodule.subset_span ⟨m, rfl⟩

/-- Coordinate-free finite-$E$-height condition $E(u)^h \mathrm{coker}(1 \otimes \varphi_M) = 0$. -/
def HasHeightLe {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} [NeZero p]
    (E : R[X]) (h : ℕ) {M : Type*} [AddCommGroup M] [Module (PowerSeries R) M]
    (φM : M →ₛₗ[frobSeries σ p] M) : Prop :=
  ∀ m : M, ((E : PowerSeries R) ^ h) • m ∈ frobSpan φM

/-- Module-theoretic height monotonicity: height $\le h_1$ implies $\le h_2$ when $h_1 \le h_2$. -/
theorem hasHeightLe_mono {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} [NeZero p]
    {E : R[X]} {h₁ h₂ : ℕ} {M : Type*} [AddCommGroup M] [Module (PowerSeries R) M]
    {φM : M →ₛₗ[frobSeries σ p] M} (hle : h₁ ≤ h₂) (hM : HasHeightLe E h₁ φM) :
    HasHeightLe E h₂ φM := fun m ↦ by
  rw [(Nat.sub_add_cancel hle).symm, pow_add, mul_smul]
  exact Submodule.smul_mem (frobSpan φM) ((E : PowerSeries R) ^ (h₂ - h₁)) (hM m)

/-- Framed rank-$d$ Breuil-Kisin lattice over $\mathfrak{S}_R = R\llbracket u \rrbracket$ carrying
$E(u)$, height $h$, Frobenius matrix $A_\varphi$, and $E(u)^h$-isogeny inverse $B_\psi$. -/
structure BreuilKisinLattice (R : Type*) [CommRing R] (d : ℕ) where
  /-- Underlying Eisenstein polynomial $E(u) \in R[u]$. -/
  eisenstein : R[X]
  /-- Nonnegative integer height bound $h$. -/
  height : ℕ
  /-- Matrix $A_\varphi$ of the linearized Frobenius $1 \otimes \varphi_M$ in the framed basis. -/
  matPhi : Matrix (Fin d) (Fin d) (PowerSeries R)
  /-- Explicit $E(u)^h$-isogeny inverse matrix $B_\psi$ representing $\psi_M$. -/
  matPsi : Matrix (Fin d) (Fin d) (PowerSeries R)

/-- Kisin's finite-$E$-height ($\le h$) condition: $\deg E \ge 1$ and $B_\psi$ is a two-sided
$E(u)^h$-isogeny inverse to $A_\varphi$. -/
def IsFiniteHeight {R : Type*} [CommRing R] {d : ℕ} (L : BreuilKisinLattice R d) : Prop :=
  1 ≤ L.eisenstein.degree ∧
    L.matPhi * L.matPsi = ((L.eisenstein : PowerSeries R) ^ L.height) • 1 ∧
    L.matPsi * L.matPhi = ((L.eisenstein : PowerSeries R) ^ L.height) • 1

/-- For any finite-$E$-height lattice of rank $d$, $\det(A_\varphi) \det(B_\psi) = E(u)^{d h}$. -/
theorem det_mul_of_isFiniteHeight {R : Type*} [CommRing R] {d : ℕ} {L : BreuilKisinLattice R d}
    (hL : IsFiniteHeight L) :
    L.matPhi.det * L.matPsi.det = (L.eisenstein : PowerSeries R) ^ (d * L.height) := by
  rw [← Matrix.det_mul, hL.2.1, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    ← pow_mul, mul_comm L.height d]

/-- Semilinear Frobenius endomorphism on $\mathfrak{S}_R^{\oplus d}$ sending
$v \mapsto A_\varphi \cdot \varphi_{\mathfrak{S}}(v)$. -/
noncomputable def semilinearFrob {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p]
    {d : ℕ} (L : BreuilKisinLattice R d) :
    (Fin d → PowerSeries R) →ₛₗ[frobSeries σ p] (Fin d → PowerSeries R) :=
  ⟨⟨fun v i ↦ ∑ j : Fin d, L.matPhi i j * frobSeries σ p (v j), fun v w ↦ funext fun i ↦
    (Finset.sum_congr rfl fun j _ ↦ (congrArg (L.matPhi i j * ·)
      ((frobSeries σ p).map_add (v j) (w j))).trans
        (mul_add (L.matPhi i j) _ _)).trans Finset.sum_add_distrib⟩,
    fun c v ↦ funext fun i ↦
      (Finset.sum_congr rfl fun j _ ↦ (congrArg (L.matPhi i j * ·)
        ((frobSeries σ p).map_mul c (v j))).trans
          (mul_left_comm (L.matPhi i j) (frobSeries σ p c) (frobSeries σ p (v j)))).trans
        (Finset.mul_sum Finset.univ (fun j ↦ L.matPhi i j * frobSeries σ p (v j))
          (frobSeries σ p c)).symm⟩

/-- On the $j$-th standard basis vector, `semilinearFrob` extracts column $j$ of `L.matPhi`. -/
@[scoped simp]
theorem semilinearFrob_single_one {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p]
    {d : ℕ} (L : BreuilKisinLattice R d) (i j : Fin d) :
    semilinearFrob σ p L (Pi.single j 1) i = L.matPhi i j := by
  change ∑ k : Fin d, L.matPhi i k *
    frobSeries σ p ((Pi.single j (1 : PowerSeries R) : Fin d → PowerSeries R) k) = _
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, map_one, mul_one]
  · intro k _ hkj
    rw [Pi.single_eq_of_ne hkj, map_zero, mul_zero]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

/-- Every lattice satisfying `IsFiniteHeight L` has module height at most `L.height`. -/
theorem finiteHeight_imp_hasHeightLe {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p]
    {d : ℕ} {L : BreuilKisinLattice R d} (hL : IsFiniteHeight L) :
    HasHeightLe L.eisenstein L.height (semilinearFrob σ p L) := by
  intro v
  let w : Fin d → PowerSeries R := L.matPsi.mulVec v
  have hmem : ∑ k : Fin d, w k • semilinearFrob σ p L (Pi.single k 1) ∈
      frobSpan (semilinearFrob σ p L) :=
    Submodule.sum_mem (frobSpan (semilinearFrob σ p L)) fun k _ ↦
      Submodule.smul_mem _ (w k) (apply_mem_frobSpan (semilinearFrob σ p L) (Pi.single k 1))
  have heq : ∑ k : Fin d, w k • semilinearFrob σ p L (Pi.single k 1) =
      ((L.eisenstein : PowerSeries R) ^ L.height) • v := funext fun i ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, semilinearFrob_single_one]
    have hmul : ∑ k : Fin d, w k * L.matPhi i k = L.matPhi.mulVec (L.matPsi.mulVec v) i :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm (w k) (L.matPhi i k)
    rw [hmul, Matrix.mulVec_mulVec, hL.2.1]
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  exact heq ▸ hmem

/-- Adjugate constructor building a `BreuilKisinLattice` from $A$ via $B_\psi = \mathrm{adj}(A)$. -/
noncomputable def adjugateLattice {R : Type*} [CommRing R] {d : ℕ} (E : R[X]) (h : ℕ)
    (A : Matrix (Fin d) (Fin d) (PowerSeries R)) : BreuilKisinLattice R d where
  eisenstein := E
  height := h
  matPhi := A
  matPsi := A.adjugate

/-- Determinant criterion: if $\deg E \ge 1$ and $\det(A) = E(u)^h$, `adjugateLattice E h A` has
finite $E$-height $\le h$. -/
theorem isFiniteHeight_adjugateLattice {R : Type*} [CommRing R] {d : ℕ} {E : R[X]} {h : ℕ}
    {A : Matrix (Fin d) (Fin d) (PowerSeries R)} (hdeg : 1 ≤ E.degree)
    (hdet : A.det = (E : PowerSeries R) ^ h) :
    IsFiniteHeight (adjugateLattice E h A) := by
  refine ⟨hdeg, ?_, ?_⟩
  · change A * A.adjugate = ((E : PowerSeries R) ^ h) • 1
    rw [Matrix.mul_adjugate, hdet]
  · change A.adjugate * A = ((E : PowerSeries R) ^ h) • 1
    rw [Matrix.adjugate_mul, hdet]

/-! ### 3. Base Change, Height Shifts, Direct Sums, Tensor Products, and Cartier Duality -/

/-- Shifting the height bound of `L` upward by $\delta \in \mathbb{N}$ via $E(u)^\delta B_\psi$. -/
noncomputable def shiftHeight {R : Type*} [CommRing R] {d : ℕ} (L : BreuilKisinLattice R d)
    (δ : ℕ) : BreuilKisinLattice R d where
  eisenstein := L.eisenstein
  height := L.height + δ
  matPhi := L.matPhi
  matPsi := ((L.eisenstein : PowerSeries R) ^ δ) • L.matPsi

/-- The height parameter of `shiftHeight L δ` is `L.height + δ`. -/
@[scoped simp]
theorem shiftHeight_height {R : Type*} [CommRing R] {d : ℕ} (L : BreuilKisinLattice R d)
    (δ : ℕ) : (shiftHeight L δ).height = L.height + δ := rfl

/-- Shifting the height bound upward by $\delta$ preserves `IsFiniteHeight`. -/
theorem isFiniteHeight_shiftHeight {R : Type*} [CommRing R] {d : ℕ} {L : BreuilKisinLattice R d}
    (δ : ℕ) (hL : IsFiniteHeight L) : IsFiniteHeight (shiftHeight L δ) := by
  refine ⟨hL.1, ?_, ?_⟩
  · change L.matPhi * (((L.eisenstein : PowerSeries R) ^ δ) • L.matPsi) =
      ((L.eisenstein : PowerSeries R) ^ (L.height + δ)) • 1
    rw [Matrix.mul_smul, hL.2.1, smul_smul, pow_add, mul_comm]
  · change (((L.eisenstein : PowerSeries R) ^ δ) • L.matPsi) * L.matPhi =
      ((L.eisenstein : PowerSeries R) ^ (L.height + δ)) • 1
    rw [Matrix.smul_mul, hL.2.2, smul_smul, pow_add, mul_comm]

/-- Framed height monotonicity: if $L.\mathrm{height} \le h_2$, an upward shift realizes $h_2$. -/
theorem exists_shiftHeight_of_le {R : Type*} [CommRing R] {d : ℕ} {L : BreuilKisinLattice R d}
    {h₂ : ℕ} (hle : L.height ≤ h₂) (hL : IsFiniteHeight L) :
    ∃ δ : ℕ, (shiftHeight L δ).height = h₂ ∧ IsFiniteHeight (shiftHeight L δ) :=
  ⟨h₂ - L.height, by simp [Nat.add_sub_of_le hle], isFiniteHeight_shiftHeight (h₂ - L.height) hL⟩

/-- Base change of a framed Breuil-Kisin lattice along a ring homomorphism $f \colon R \to+* S$. -/
noncomputable def baseChange {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (L : BreuilKisinLattice R d) : BreuilKisinLattice S d where
  eisenstein := L.eisenstein.map f
  height := L.height
  matPhi := L.matPhi.map (PowerSeries.map f)
  matPsi := L.matPsi.map (PowerSeries.map f)

/-- Base change preserves the integer height parameter. -/
@[scoped simp]
theorem baseChange_height {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (L : BreuilKisinLattice R d) : (baseChange f L).height = L.height := rfl

private theorem coe_map_poly_eq_map_coe {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : R[X]) : ((E.map f : S[X]) : PowerSeries S) = PowerSeries.map f (E : PowerSeries R) := by
  ext n
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

private theorem map_smul_one_eq {α β : Type*} [Semiring α] [Semiring β] (g : α →+* β)
    (d : ℕ) (c : α) :
    (c • (1 : Matrix (Fin d) (Fin d) α)).map g = g c • (1 : Matrix (Fin d) (Fin d) β) := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Base change along $f \colon R \to+* S$ into nontrivial $S$ preserves `IsFiniteHeight` when
`L.eisenstein` is monic. -/
theorem isFiniteHeight_baseChange {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (f : R →+* S) {d : ℕ} {L : BreuilKisinLattice R d} (hmon : L.eisenstein.Monic)
    (hL : IsFiniteHeight L) : IsFiniteHeight (baseChange f L) := by
  have hdeg : (L.eisenstein.map f).degree = L.eisenstein.degree := by
    apply Polynomial.degree_map_eq_of_leadingCoeff_ne_zero f
    rw [hmon.leadingCoeff, map_one]
    exact one_ne_zero
  have hcoe : ((L.eisenstein.map f : S[X]) : PowerSeries S) ^ L.height =
      PowerSeries.map f ((L.eisenstein : PowerSeries R) ^ L.height) := by
    rw [coe_map_poly_eq_map_coe, map_pow]
  refine ⟨hdeg ▸ hL.1, ?_, ?_⟩
  · change L.matPhi.map (PowerSeries.map f) * L.matPsi.map (PowerSeries.map f) =
      (((L.eisenstein.map f : S[X]) : PowerSeries S) ^ L.height) • 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hL.2.1,
      RingHom.mapMatrix_apply, map_smul_one_eq, hcoe]
  · change L.matPsi.map (PowerSeries.map f) * L.matPhi.map (PowerSeries.map f) =
      (((L.eisenstein.map f : S[X]) : PowerSeries S) ^ L.height) • 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hL.2.2,
      RingHom.mapMatrix_apply, map_smul_one_eq, hcoe]

/-- Block-diagonal direct sum of two framed Breuil-Kisin lattices at combined height $h_1 + h_2$. -/
noncomputable def directSum {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (L₁ : BreuilKisinLattice R d₁) (L₂ : BreuilKisinLattice R d₂) :
    BreuilKisinLattice R (d₁ + d₂) where
  eisenstein := L₁.eisenstein
  height := L₁.height + L₂.height
  matPhi := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks L₁.matPhi 0 0 L₂.matPhi)
  matPsi := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (((L₁.eisenstein : PowerSeries R) ^ L₂.height) • L₁.matPsi) 0 0
      (((L₁.eisenstein : PowerSeries R) ^ L₁.height) • L₂.matPsi))

private theorem reindex_mul_sq {α ι κ : Type*} [Fintype ι] [Fintype κ] [Semiring α]
    (e : ι ≃ κ) (M N : Matrix ι ι α) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.reindex_apply]
    exact Equiv.sum_comp e.symm fun k ↦ M (e.symm i) k * N k (e.symm j)

private theorem reindex_smul_one {α ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Semiring α]
    (e : ι ≃ κ) (c : α) :
    Matrix.reindex e e (c • (1 : Matrix ι ι α)) = c • (1 : Matrix κ κ α) :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply]

private theorem fromBlocks_smul_one {α : Type*} [Semiring α] (d₁ d₂ : ℕ) (c : α) :
    Matrix.fromBlocks (c • (1 : Matrix (Fin d₁) (Fin d₁) α)) 0 0
      (c • (1 : Matrix (Fin d₂) (Fin d₂) α)) =
      c • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) α) :=
  Matrix.ext fun i j ↦ by
    rcases i with i | i
    · rcases j with j | j
      · simp [Matrix.one_apply]
      · simp
    · rcases j with j | j
      · simp
      · simp [Matrix.one_apply]

/-- Stability of finite $E$-height under direct sums sharing the same Eisenstein polynomial. -/
theorem isFiniteHeight_directSum {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    {L₁ : BreuilKisinLattice R d₁} {L₂ : BreuilKisinLattice R d₂}
    (hE : L₁.eisenstein = L₂.eisenstein) (h₁ : IsFiniteHeight L₁) (h₂ : IsFiniteHeight L₂) :
    IsFiniteHeight (directSum L₁ L₂) := by
  refine ⟨h₁.1, ?_, ?_⟩
  · change Matrix.reindex finSumFinEquiv finSumFinEquiv _ *
      Matrix.reindex finSumFinEquiv finSumFinEquiv _ =
      ((L₁.eisenstein : PowerSeries R) ^ (L₁.height + L₂.height)) • 1
    rw [reindex_mul_sq, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.mul_smul, Matrix.mul_smul, h₁.2.1, h₂.2.1, ← hE, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm L₂.height L₁.height, fromBlocks_smul_one, reindex_smul_one]
  · change Matrix.reindex finSumFinEquiv finSumFinEquiv _ *
      Matrix.reindex finSumFinEquiv finSumFinEquiv _ =
      ((L₁.eisenstein : PowerSeries R) ^ (L₁.height + L₂.height)) • 1
    rw [reindex_mul_sq, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.smul_mul, Matrix.smul_mul, h₁.2.2, h₂.2.2, ← hE, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm L₂.height L₁.height, fromBlocks_smul_one, reindex_smul_one]

/-- Kronecker tensor product of two framed Breuil-Kisin lattices at height $h_1 + h_2$. -/
noncomputable def tensorLattice {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (L₁ : BreuilKisinLattice R d₁) (L₂ : BreuilKisinLattice R d₂) :
    BreuilKisinLattice R (d₁ * d₂) where
  eisenstein := L₁.eisenstein
  height := L₁.height + L₂.height
  matPhi := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) L₁.matPhi L₂.matPhi)
  matPsi := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) L₁.matPsi L₂.matPsi)

private theorem kronecker_smul_one {α : Type*} [CommRing α] (d₁ d₂ : ℕ) (c₁ c₂ : α) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (c₁ • (1 : Matrix (Fin d₁) (Fin d₁) α))
        (c₂ • (1 : Matrix (Fin d₂) (Fin d₂) α))) =
      (c₁ * c₂) • (1 : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) α) :=
  Matrix.ext fun i j ↦ by
    rcases finProdFinEquiv.surjective i with ⟨⟨i₁, i₂⟩, rfl⟩
    rcases finProdFinEquiv.surjective j with ⟨⟨j₁, j₂⟩, rfl⟩
    by_cases h1 : i₁ = j₁
    · subst h1
      by_cases h2 : i₂ = j₂
      · subst h2
        simp
      · simp [h2]
    · simp [h1]

/-- Additivity of height under tensor products of Breuil-Kisin lattices sharing $E(u)$. -/
theorem isFiniteHeight_tensorLattice {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    {L₁ : BreuilKisinLattice R d₁} {L₂ : BreuilKisinLattice R d₂}
    (hE : L₁.eisenstein = L₂.eisenstein) (h₁ : IsFiniteHeight L₁) (h₂ : IsFiniteHeight L₂) :
    IsFiniteHeight (tensorLattice L₁ L₂) := by
  refine ⟨h₁.1, ?_, ?_⟩
  · change Matrix.reindex finProdFinEquiv finProdFinEquiv _ *
      Matrix.reindex finProdFinEquiv finProdFinEquiv _ =
      ((L₁.eisenstein : PowerSeries R) ^ (L₁.height + L₂.height)) • 1
    rw [reindex_mul_sq, ← Matrix.mul_kronecker_mul, h₁.2.1, h₂.2.1, ← hE, kronecker_smul_one,
      ← pow_add]
  · change Matrix.reindex finProdFinEquiv finProdFinEquiv _ *
      Matrix.reindex finProdFinEquiv finProdFinEquiv _ =
      ((L₁.eisenstein : PowerSeries R) ^ (L₁.height + L₂.height)) • 1
    rw [reindex_mul_sq, ← Matrix.mul_kronecker_mul, h₁.2.2, h₂.2.2, ← hE, kronecker_smul_one,
      ← pow_add]

/-- Cartier dual Breuil-Kisin lattice $M^\vee(h)$ swapping and transposing `matPhi`, `matPsi`. -/
def dualLattice {R : Type*} [CommRing R] {d : ℕ} (L : BreuilKisinLattice R d) :
    BreuilKisinLattice R d where
  eisenstein := L.eisenstein
  height := L.height
  matPhi := L.matPsi.transpose
  matPsi := L.matPhi.transpose

/-- Cartier duality `dualLattice` is an exact involution. -/
@[scoped simp]
theorem dualLattice_involutive {R : Type*} [CommRing R] {d : ℕ} (L : BreuilKisinLattice R d) :
    dualLattice (dualLattice L) = L := by
  cases L
  rfl

/-- Cartier duality preserves `IsFiniteHeight` in both directions. -/
theorem isFiniteHeight_dualLattice_iff {R : Type*} [CommRing R] {d : ℕ}
    (L : BreuilKisinLattice R d) : IsFiniteHeight (dualLattice L) ↔ IsFiniteHeight L := by
  constructor
  · intro hD
    exact ⟨hD.1,
      by simpa [dualLattice, Matrix.transpose_mul] using congrArg Matrix.transpose hD.2.1,
      by simpa [dualLattice, Matrix.transpose_mul] using congrArg Matrix.transpose hD.2.2⟩
  · intro hL
    refine ⟨hL.1, ?_, ?_⟩
    · change L.matPsi.transpose * L.matPhi.transpose =
        ((L.eisenstein : PowerSeries R) ^ L.height) • 1
      rw [← Matrix.transpose_mul, hL.2.1, Matrix.transpose_smul, Matrix.transpose_one]
    · change L.matPhi.transpose * L.matPsi.transpose =
        ((L.eisenstein : PowerSeries R) ^ L.height) • 1
      rw [← Matrix.transpose_mul, hL.2.2, Matrix.transpose_smul, Matrix.transpose_one]

/-! ### 4. Morphisms of Breuil-Kisin Lattices and Generic-Fiber Rigidity -/

/-- Framed morphism record between rank-$d$ Frobenius matrices over $R\llbracket u \rrbracket$. -/
structure BreuilKisinHom (R : Type*) [CommRing R] (d : ℕ) where
  /-- Source linearized Frobenius matrix $A_1 \in M_d(R\llbracket u \rrbracket)$. -/
  sourcePhi : Matrix (Fin d) (Fin d) (PowerSeries R)
  /-- Target linearized Frobenius matrix $A_2 \in M_d(R\llbracket u \rrbracket)$. -/
  targetPhi : Matrix (Fin d) (Fin d) (PowerSeries R)
  /-- Transition matrix $T \in M_d(R\llbracket u \rrbracket)$ on the underlying framed modules. -/
  transMat : Matrix (Fin d) (Fin d) (PowerSeries R)

/-- Frobenius intertwining condition $A_2 \cdot \varphi_{\mathfrak{S}}(T) = T \cdot A_1$. -/
def IsFrobMorphism {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p] {d : ℕ}
    (H : BreuilKisinHom R d) : Prop :=
  H.targetPhi * H.transMat.map (frobSeries σ p) = H.transMat * H.sourcePhi

/-- Composition of Breuil-Kisin morphisms via matrix multiplication of transition matrices. -/
noncomputable def compHom {R : Type*} [CommRing R] {d : ℕ} (H₂ H₁ : BreuilKisinHom R d) :
    BreuilKisinHom R d where
  sourcePhi := H₁.sourcePhi
  targetPhi := H₂.targetPhi
  transMat := H₂.transMat * H₁.transMat

/-- Composition of Frobenius-intertwining morphisms with matching middle matrix is intertwining. -/
theorem isFrobMorphism_compHom {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p] {d : ℕ}
    {H₂ H₁ : BreuilKisinHom R d} (hmid : H₂.sourcePhi = H₁.targetPhi)
    (h₂ : IsFrobMorphism σ p H₂) (h₁ : IsFrobMorphism σ p H₁) :
    IsFrobMorphism σ p (compHom H₂ H₁) := by
  unfold IsFrobMorphism compHom
  dsimp only
  have hmap : (H₂.transMat * H₁.transMat).map (frobSeries σ p) =
      H₂.transMat.map (frobSeries σ p) * H₁.transMat.map (frobSeries σ p) := by
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  rw [hmap, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc, hmid, h₁, Matrix.mul_assoc]

/-- Equivalence between coordinate-wise intertwining of `semilinearFrob` and
$A_2 \cdot \varphi_{\mathfrak{S}}(T) = T \cdot A_1$. -/
theorem semilinearFrob_intertwines_iff {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p]
    {d : ℕ} (L₁ L₂ : BreuilKisinLattice R d) (T : Matrix (Fin d) (Fin d) (PowerSeries R)) :
    (∀ v : Fin d → PowerSeries R,
      semilinearFrob σ p L₂ (T.mulVec v) = T.mulVec (semilinearFrob σ p L₁ v)) ↔
      L₂.matPhi * T.map (frobSeries σ p) = T * L₁.matPhi := by
  constructor
  · intro hint
    refine Matrix.ext fun i j ↦ ?_
    let ej : Fin d → PowerSeries R := Pi.single j 1
    have hj := congrFun (hint ej) i
    have hmul1 : T.mulVec ej = fun k ↦ T k j := funext fun k ↦ by
      change ∑ m : Fin d, T k m * ej m = T k j
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · exact fun m _ hmj ↦ by simp [ej, Pi.single_eq_of_ne hmj]
      · exact fun hj_mem ↦ False.elim (hj_mem (Finset.mem_univ j))
    rw [hmul1] at hj
    have hlhs : semilinearFrob σ p L₂ (fun k ↦ T k j) i =
        (L₂.matPhi * T.map (frobSeries σ p)) i j := by simp [semilinearFrob, Matrix.mul_apply]
    have hrhs : (T.mulVec (semilinearFrob σ p L₁ ej)) i = (T * L₁.matPhi) i j := by
      simp [ej, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [← hlhs, hj, hrhs]
  · intro hmat v
    refine funext fun i ↦ ?_
    simp only [semilinearFrob, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
    have hmap_sum : ∀ k : Fin d, frobSeries σ p (∑ j : Fin d, T k j * v j) =
        ∑ j : Fin d, frobSeries σ p (T k j) * frobSeries σ p (v j) := fun k ↦ by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_mul (frobSeries σ p) (T k j) (v j)
    simp_rw [hmap_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrFun (congrFun hmat i) j
    simp only [Matrix.mul_apply, Matrix.map_apply] at hij
    have hlhs_j : ∑ x : Fin d, L₂.matPhi i x * (frobSeries σ p (T x j) * frobSeries σ p (v j)) =
        (∑ x : Fin d, L₂.matPhi i x * frobSeries σ p (T x j)) * frobSeries σ p (v j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hrhs_j : ∑ x : Fin d, T i x * (L₁.matPhi x j * frobSeries σ p (v j)) =
        (∑ x : Fin d, T i x * L₁.matPhi x j) * frobSeries σ p (v j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hlhs_j, hrhs_j, hij]

private theorem coeff_mul_zero_of_le {R : Type*} [CommRing R] {f g h : PowerSeries R} {k : ℕ}
    (hg : ∀ m : ℕ, m ≤ k → PowerSeries.coeff m g = 0) :
    PowerSeries.coeff k (f * g * h) = 0 := by
  have hfg : ∀ m : ℕ, m ≤ k → PowerSeries.coeff m (f * g) = 0 := fun m hm ↦ by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hx
    rw [hg x.2 (by omega), mul_zero]
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  rw [hfg x.1 (by omega), zero_mul]

/-- Kisin's $u$-adic Frobenius-contraction rigidity theorem: if $p \ge 2$, $L_1$ has finite
$E$-height, and $E(0)^{h_1}$ is regular in $R$, morphisms with equal mod-$u$ reduction agree. -/
theorem transMat_unique_of_mod_u_eq {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p]
    (hp2 : 2 ≤ p) {d : ℕ} {L₁ L₂ : BreuilKisinLattice R d} (hL₁ : IsFiniteHeight L₁)
    (hreg : ∀ r : R, (L₁.eisenstein.coeff 0 ^ L₁.height) * r = 0 → r = 0)
    {H₁ H₂ : BreuilKisinHom R d} (hs₁ : H₁.sourcePhi = L₁.matPhi)
    (hs₂ : H₂.sourcePhi = L₁.matPhi) (ht₁ : H₁.targetPhi = L₂.matPhi)
    (ht₂ : H₂.targetPhi = L₂.matPhi) (hm₁ : IsFrobMorphism σ p H₁)
    (hm₂ : IsFrobMorphism σ p H₂)
    (hmod : H₁.transMat.map PowerSeries.constantCoeff =
      H₂.transMat.map PowerSeries.constantCoeff) :
    H₁.transMat = H₂.transMat := by
  let D : Matrix (Fin d) (Fin d) (PowerSeries R) := H₁.transMat - H₂.transMat
  have hD_inter : L₂.matPhi * D.map (frobSeries σ p) = D * L₁.matPhi := by
    have e1 : L₂.matPhi * H₁.transMat.map (frobSeries σ p) = H₁.transMat * L₁.matPhi := by
      simpa [IsFrobMorphism, hs₁, ht₁] using hm₁
    have e2 : L₂.matPhi * H₂.transMat.map (frobSeries σ p) = H₂.transMat * L₁.matPhi := by
      simpa [IsFrobMorphism, hs₂, ht₂] using hm₂
    have hsub : D.map (frobSeries σ p) =
        H₁.transMat.map (frobSeries σ p) - H₂.transMat.map (frobSeries σ p) :=
      Matrix.ext fun _ _ ↦ by simp [D, map_sub]
    rw [hsub, Matrix.mul_sub, e1, e2, ← Matrix.sub_mul]
  have hD_eq : ((L₁.eisenstein : PowerSeries R) ^ L₁.height) • D =
      L₂.matPhi * D.map (frobSeries σ p) * L₁.matPsi := by
    calc
      ((L₁.eisenstein : PowerSeries R) ^ L₁.height) • D
          = D * (((L₁.eisenstein : PowerSeries R) ^ L₁.height) • 1) := by
              rw [Matrix.mul_smul, Matrix.mul_one]
      _ = D * (L₁.matPhi * L₁.matPsi) := by rw [hL₁.2.1]
      _ = (D * L₁.matPhi) * L₁.matPsi := (Matrix.mul_assoc D L₁.matPhi L₁.matPsi).symm
      _ = L₂.matPhi * D.map (frobSeries σ p) * L₁.matPsi := by rw [hD_inter]
  have hD_van : ∀ k : ℕ, ∀ i j : Fin d, PowerSeries.coeff k (D i j) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i j
      rcases eq_or_ne k 0 with rfl | hk0
      · have hc := congrFun (congrFun hmod i) j
        simp only [Matrix.map_apply] at hc
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        change PowerSeries.constantCoeff (H₁.transMat i j - H₂.transMat i j) = 0
        rw [map_sub, hc, sub_self]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hfrob_van : ∀ a b : Fin d, ∀ m : ℕ, m ≤ k →
            PowerSeries.coeff m (frobSeries σ p (D a b)) = 0 := fun a b m hm ↦ by
          rcases eq_or_ne m 0 with rfl | hm0
          · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_frobSeries,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih 0 hk1 a b, map_zero]
          · exact coeff_frobSeries_zero_of_lt σ p hp2 (Nat.one_le_iff_ne_zero.mpr hm0)
              fun q hqm ↦ ih q (lt_of_lt_of_le hqm hm) a b
        have hrhs0 : PowerSeries.coeff k
            ((L₂.matPhi * D.map (frobSeries σ p) * L₁.matPsi) i j) = 0 := by
          simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, map_sum]
          exact Finset.sum_eq_zero fun b _ ↦
            Finset.sum_eq_zero fun a _ ↦ coeff_mul_zero_of_le (hfrob_van a b)
        have hlhs_eq : PowerSeries.coeff k
            ((((L₁.eisenstein : PowerSeries R) ^ L₁.height) • D) i j) =
            (L₁.eisenstein.coeff 0 ^ L₁.height) * PowerSeries.coeff k (D i j) := by
          simp only [Matrix.smul_apply, smul_eq_mul]
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
          · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_coe_poly]
          · intro x hx hne
            have hsum := Finset.mem_antidiagonal.mp hx
            have hx2_lt : x.2 < k := by
              by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [ih x.2 hx2_lt i j, mul_zero]
          · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add k)))
        exact hreg _ (by rw [← hlhs_eq, hD_eq, hrhs0])
  ext i j n
  have h0 : PowerSeries.coeff n (H₁.transMat i j - H₂.transMat i j) = 0 := hD_van n i j
  rwa [map_sub, sub_eq_zero] at h0

/-! ### 5. Scheme-Theoretic Cut-Out Ideal and Kisin's Reduced Flat Quotient -/

/-- Cut-out ideal $I_{\le h}(L) \trianglelefteq A$ generated by all power-series coefficients of
the left and right height-$\le h$ defect matrices of `L`. -/
noncomputable def defectIdeal {A : Type*} [CommRing A] {d : ℕ} (L : BreuilKisinLattice A d) :
    Ideal A :=
  Ideal.span {a : A | ∃ (i j : Fin d) (n : ℕ),
    a = PowerSeries.coeff n
      ((L.matPhi * L.matPsi - ((L.eisenstein : PowerSeries A) ^ L.height) • 1) i j) ∨
    a = PowerSeries.coeff n
      ((L.matPsi * L.matPhi - ((L.eisenstein : PowerSeries A) ^ L.height) • 1) i j)}

/-- When `L` already satisfies `IsFiniteHeight`, its height-defect ideal vanishes. -/
@[scoped simp]
theorem defectIdeal_eq_bot_of_finite {A : Type*} [CommRing A] {d : ℕ}
    {L : BreuilKisinLattice A d} (hL : IsFiniteHeight L) : defectIdeal L = ⊥ := by
  rw [defectIdeal, Ideal.span_eq_bot]
  rintro a ⟨i, j, n, ha | ha⟩
  · rw [ha, hL.2.1, sub_self, Matrix.zero_apply, map_zero]
  · rw [ha, hL.2.2, sub_self, Matrix.zero_apply, map_zero]

/-- Assuming $\deg E \ge 1$, `defectIdeal L = ⊥` if and only if `IsFiniteHeight L` holds. -/
theorem defectIdeal_eq_bot_iff {A : Type*} [CommRing A] {d : ℕ} {L : BreuilKisinLattice A d}
    (hdeg : 1 ≤ L.eisenstein.degree) : defectIdeal L = ⊥ ↔ IsFiniteHeight L := by
  refine ⟨fun hbot ↦ ⟨hdeg, ?_, ?_⟩, defectIdeal_eq_bot_of_finite⟩
  · rw [← sub_eq_zero]
    ext i j n
    rw [Matrix.zero_apply, map_zero]
    have hmem : PowerSeries.coeff n
        ((L.matPhi * L.matPsi - ((L.eisenstein : PowerSeries A) ^ L.height) • 1) i j) ∈
        defectIdeal L := Ideal.subset_span ⟨i, j, n, Or.inl rfl⟩
    rwa [hbot, Ideal.mem_bot] at hmem
  · rw [← sub_eq_zero]
    ext i j n
    rw [Matrix.zero_apply, map_zero]
    have hmem : PowerSeries.coeff n
        ((L.matPsi * L.matPhi - ((L.eisenstein : PowerSeries A) ^ L.height) • 1) i j) ∈
        defectIdeal L := Ideal.subset_span ⟨i, j, n, Or.inr rfl⟩
    rwa [hbot, Ideal.mem_bot] at hmem

/-- Universal closed-subscheme property of `defectIdeal L` along $f \colon A \to+* B$. -/
theorem isFiniteHeight_baseChange_iff_ker {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (f : A →+* B) {d : ℕ} {L : BreuilKisinLattice A d} (hmon : L.eisenstein.Monic)
    (hdeg : 1 ≤ L.eisenstein.degree) :
    IsFiniteHeight (baseChange f L) ↔ defectIdeal L ≤ RingHom.ker f := by
  have hdegB : 1 ≤ (L.eisenstein.map f).degree := by
    have hd : (L.eisenstein.map f).degree = L.eisenstein.degree := by
      apply Polynomial.degree_map_eq_of_leadingCoeff_ne_zero f
      rw [hmon.leadingCoeff, map_one]
      exact one_ne_zero
    exact hd ▸ hdeg
  have hcoe : ((L.eisenstein.map f : B[X]) : PowerSeries B) ^ L.height =
      PowerSeries.map f ((L.eisenstein : PowerSeries A) ^ L.height) := by
    rw [coe_map_poly_eq_map_coe, map_pow]
  have hmap_sub : ∀ M N : Matrix (Fin d) (Fin d) (PowerSeries A),
      M.map (PowerSeries.map f) * N.map (PowerSeries.map f) -
        (((L.eisenstein.map f : B[X]) : PowerSeries B) ^ L.height) • 1 =
      (M * N - ((L.eisenstein : PowerSeries A) ^ L.height) • 1).map (PowerSeries.map f) := by
    intro M N
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hcoe,
      ← map_smul_one_eq (PowerSeries.map f) d, ← RingHom.mapMatrix_apply, ← map_sub,
      RingHom.mapMatrix_apply]
  have hlhs_map := hmap_sub L.matPhi L.matPsi
  have hrhs_map := hmap_sub L.matPsi L.matPhi
  rw [defectIdeal, Ideal.span_le]
  constructor
  · rintro hB a ⟨i, j, n, rfl | rfl⟩
    · rw [SetLike.mem_coe, RingHom.mem_ker, ← PowerSeries.coeff_map]
      have hij := congrFun (congrFun (hlhs_map.symm.trans (sub_eq_zero.mpr hB.2.1)) i) j
      simp only [Matrix.map_apply, Matrix.zero_apply] at hij
      rw [hij, map_zero]
    · rw [SetLike.mem_coe, RingHom.mem_ker, ← PowerSeries.coeff_map]
      have hij := congrFun (congrFun (hrhs_map.symm.trans (sub_eq_zero.mpr hB.2.2)) i) j
      simp only [Matrix.map_apply, Matrix.zero_apply] at hij
      rw [hij, map_zero]
  · intro hker
    refine ⟨hdegB, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
    · change L.matPhi.map (PowerSeries.map f) * L.matPsi.map (PowerSeries.map f) -
        (((L.eisenstein.map f : B[X]) : PowerSeries B) ^ L.height) • 1 = 0
      rw [hlhs_map]
      ext i j n
      rw [Matrix.map_apply, PowerSeries.coeff_map, Matrix.zero_apply, map_zero]
      exact RingHom.mem_ker.mp (hker ⟨i, j, n, Or.inl rfl⟩)
    · change L.matPsi.map (PowerSeries.map f) * L.matPhi.map (PowerSeries.map f) -
        (((L.eisenstein.map f : B[X]) : PowerSeries B) ^ L.height) • 1 = 0
      rw [hrhs_map]
      ext i j n
      rw [Matrix.map_apply, PowerSeries.coeff_map, Matrix.zero_apply, map_zero]
      exact RingHom.mem_ker.mp (hker ⟨i, j, n, Or.inr rfl⟩)

/-- The $p$-saturation $\{a \in A \mid \exists k \in \mathbb{N}, p^k a \in I\}$ of $I$. -/
def primeSaturation {A : Type*} [CommRing A] (p : ℕ) (I : Ideal A) : Ideal A :=
  ⟨⟨⟨{a : A | ∃ k : ℕ, ((p : A) ^ k) * a ∈ I}, fun {a b} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦
    ⟨k₁ + k₂, (mul_add ((p : A) ^ (k₁ + k₂)) a b).symm ▸ I.add_mem
      ((mul_assoc ((p : A) ^ k₂) ((p : A) ^ k₁) a).symm.trans
        (congrArg (· * a) ((pow_add (p : A) k₂ k₁).symm.trans
          (congrArg ((p : A) ^ ·) (add_comm k₂ k₁)))) ▸
        I.mul_mem_left ((p : A) ^ k₂) hk₁)
      ((mul_assoc ((p : A) ^ k₁) ((p : A) ^ k₂) b).symm.trans
        (congrArg (· * b) (pow_add (p : A) k₁ k₂).symm) ▸
        I.mul_mem_left ((p : A) ^ k₁) hk₂)⟩⟩,
    ⟨0, (mul_zero ((p : A) ^ 0)).symm ▸ I.zero_mem⟩⟩,
    fun c {a} ⟨k, hk⟩ ↦ ⟨k, (smul_eq_mul c a).symm ▸
      (mul_left_comm ((p : A) ^ k) c a).symm ▸ I.mul_mem_left c hk⟩⟩

/-- Every ideal $I$ is contained in its $p$-saturation `primeSaturation p I`. -/
theorem le_primeSaturation {A : Type*} [CommRing A] (p : ℕ) (I : Ideal A) :
    I ≤ primeSaturation p I := fun _ ha ↦ ⟨0, by simpa using ha⟩

/-- Kisin's flat reduced cut-out ideal $\sqrt{\mathrm{sat}_p(I_{\le h}(L))} \trianglelefteq A$. -/
noncomputable def kisinIdeal {A : Type*} [CommRing A] (p : ℕ) {d : ℕ}
    (L : BreuilKisinLattice A d) : Ideal A :=
  (primeSaturation p (defectIdeal L)).radical

/-- The height-defect ideal `defectIdeal L` is contained in `kisinIdeal p L`. -/
theorem defectIdeal_le_kisinIdeal {A : Type*} [CommRing A] (p : ℕ) {d : ℕ}
    (L : BreuilKisinLattice A d) : defectIdeal L ≤ kisinIdeal p L :=
  le_trans (le_primeSaturation p (defectIdeal L)) Ideal.le_radical

/-- The radical ideal `kisinIdeal p L` remains $p$-saturated: $(p : A) \cdot a \in I_{\mathrm{Kis}}$
implies $a \in I_{\mathrm{Kis}}$. -/
theorem kisinIdeal_prime_regular {A : Type*} [CommRing A] (p : ℕ) {d : ℕ}
    (L : BreuilKisinLattice A d) {a : A} (ha : (p : A) * a ∈ kisinIdeal p L) :
    a ∈ kisinIdeal p L := by
  rcases ha with ⟨n, k, hpk⟩
  refine ⟨n, k + n, ?_⟩
  have hpow : ((p : A) ^ (k + n)) * a ^ n = ((p : A) ^ k) * ((p : A) * a) ^ n := by
    rw [pow_add, mul_pow]
    ring
  exact hpow ▸ hpk

/-- Canonical projection $A \to+* A \⧸ \mathrm{kisinIdeal}\,p\,L$ onto $R^{\square, \le h}$. -/
noncomputable def kisinQuotHom {A : Type*} [CommRing A] (p : ℕ) {d : ℕ}
    (L : BreuilKisinLattice A d) : A →+* A ⧸ kisinIdeal p L :=
  Ideal.Quotient.mk (kisinIdeal p L)

/-- Kisin's finite-height quotient ring $A \⧸ \mathrm{kisinIdeal}\,p\,L$ is reduced. -/
theorem isReduced_kisinQuotient {A : Type*} [CommRing A] (p : ℕ) {d : ℕ}
    (L : BreuilKisinLattice A d) : IsReduced (A ⧸ kisinIdeal p L) := by
  refine ⟨fun x ⟨n, hn⟩ ↦ Quotient.inductionOn' x (fun a ha ↦ ?_) hn⟩
  change (Ideal.Quotient.mk (kisinIdeal p L) a) ^ n = 0 at ha
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at ha
  have hmem : a ∈ (kisinIdeal p L).radical := ⟨n, ha⟩
  rw [kisinIdeal, Ideal.radical_idem] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

/-- Kisin's finite-height quotient ring $A \⧸ \mathrm{kisinIdeal}\,p\,L$ is $p$-torsion-free. -/
theorem torsionFree_kisinQuotient {A : Type*} [CommRing A] (p : ℕ) {d : ℕ}
    (L : BreuilKisinLattice A d) (x : A ⧸ kisinIdeal p L)
    (hx : (p : A ⧸ kisinIdeal p L) * x = 0) : x = 0 := by
  refine Quotient.inductionOn' x (fun a ha ↦ ?_) hx
  change (p : A ⧸ kisinIdeal p L) * Ideal.Quotient.mk (kisinIdeal p L) a = 0 at ha
  have hcast : (p : A ⧸ kisinIdeal p L) = Ideal.Quotient.mk (kisinIdeal p L) (p : A) :=
    (map_natCast (Ideal.Quotient.mk (kisinIdeal p L)) p).symm
  rw [hcast, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (kisinIdeal_prime_regular p L ha)

/-- If $A \⧸ \mathrm{kisinIdeal}\,p\,L$ is nontrivial and `L.eisenstein` is monic of degree $\ge 1$,
the base-changed lattice over $R^{\square, \le h}$ has finite height $\le h$. -/
theorem isFiniteHeight_kisinQuotient {A : Type*} [CommRing A] (p : ℕ) {d : ℕ}
    {L : BreuilKisinLattice A d} [Nontrivial (A ⧸ kisinIdeal p L)] (hmon : L.eisenstein.Monic)
    (hdeg : 1 ≤ L.eisenstein.degree) : IsFiniteHeight (baseChange (kisinQuotHom p L) L) := by
  rw [isFiniteHeight_baseChange_iff_ker (kisinQuotHom p L) hmon hdeg, kisinQuotHom, Ideal.mk_ker]
  exact defectIdeal_le_kisinIdeal p L

/-- Universal property of Kisin's reduced $p$-flat quotient (Kisin 2008, Proposition 1.6.4). -/
theorem kisinQuotient_universal {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    [IsReduced B] (p : ℕ) (hpB : ∀ b : B, (p : B) * b = 0 → b = 0) (f : A →+* B) {d : ℕ}
    {L : BreuilKisinLattice A d} (hmon : L.eisenstein.Monic) (hdeg : 1 ≤ L.eisenstein.degree) :
    IsFiniteHeight (baseChange f L) ↔
      ∃ g : (A ⧸ kisinIdeal p L) →+* B, g.comp (kisinQuotHom p L) = f := by
  rw [isFiniteHeight_baseChange_iff_ker f hmon hdeg]
  constructor
  · intro hdef
    have hkisin : kisinIdeal p L ≤ RingHom.ker f := by
      intro a ⟨n, k, hpk⟩
      have hfk : f (((p : A) ^ k) * a ^ n) = 0 := hdef hpk
      clear hpk
      rw [map_mul, map_pow, map_natCast, map_pow] at hfk
      have hpow0 : f a ^ n = 0 := by
        induction k with
        | zero => simpa using hfk
        | succ k ih =>
          have hassoc : (p : B) * ((p : B) ^ k * f a ^ n) = (p : B) ^ (k + 1) * f a ^ n := by
            rw [pow_succ']
            ring
          exact ih (hpB ((p : B) ^ k * f a ^ n) (hassoc.trans hfk))
      exact RingHom.mem_ker.mpr (IsReduced.eq_zero (f a) ⟨n, hpow0⟩)
    exact ⟨Ideal.Quotient.lift (kisinIdeal p L) f hkisin, Ideal.Quotient.lift_comp_mk _ _ _⟩
  · rintro ⟨g, rfl⟩ a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, kisinQuotHom,
      Ideal.Quotient.eq_zero_iff_mem.mpr (defectIdeal_le_kisinIdeal p L ha), map_zero]

/-- Uniqueness of the factoring homomorphism out of $A \⧸ \mathrm{kisinIdeal}\,p\,L$. -/
theorem kisinQuotient_factor_unique {A B : Type*} [CommRing A] [CommRing B] (p : ℕ) {d : ℕ}
    (L : BreuilKisinLattice A d) {g₁ g₂ : (A ⧸ kisinIdeal p L) →+* B}
    (heq : g₁.comp (kisinQuotHom p L) = g₂.comp (kisinQuotHom p L)) : g₁ = g₂ := by
  ext x
  exact RingHom.congr_fun heq x

/-- Framed Galois lifting algebra over $(A, k)$ pairing augmentation $\pi_A$, lifting matrix
$\rho_A \in M_d(A)$, residual matrix $\bar{\rho} \in M_d(k)$, and a Breuil-Kisin lattice. -/
structure FramedLiftAlgebra (A k : Type*) [CommRing A] [CommRing k] (d : ℕ) where
  /-- Augmentation homomorphism $\pi_A \colon A \to+* k$ onto the residue ring. -/
  augHom : A →+* k
  /-- Framed Galois lifting matrix $\rho_A \in M_d(A)$. -/
  liftMat : Matrix (Fin d) (Fin d) A
  /-- Residual Galois representation matrix $\bar{\rho} \in M_d(k)$. -/
  resMat : Matrix (Fin d) (Fin d) k
  /-- Candidate Breuil-Kisin lattice over $A\llbracket u \rrbracket$. -/
  lattice : BreuilKisinLattice A d

/-- Admissibility of a framed finite-height Galois lifting over $(A, k)$. -/
def IsHeightLift {A k : Type*} [CommRing A] [CommRing k] {d : ℕ}
    (F : FramedLiftAlgebra A k d) : Prop :=
  Function.Surjective F.augHom ∧ IsUnit F.liftMat.det ∧
    F.liftMat.map F.augHom = F.resMat ∧ IsFiniteHeight F.lattice

/-- Pushforward of a `FramedLiftAlgebra` along an augmented algebra map $f \colon A \to+* B$. -/
noncomputable def mapFramedLift {A B k : Type*} [CommRing A] [CommRing B] [CommRing k]
    (f : A →+* B) (πB : B →+* k) {d : ℕ} (F : FramedLiftAlgebra A k d) :
    FramedLiftAlgebra B k d where
  augHom := πB
  liftMat := F.liftMat.map f
  resMat := F.resMat
  lattice := baseChange f F.lattice

/-- Functoriality of `IsHeightLift` under augmented base change along $f \colon A \to+* B$. -/
theorem isHeightLift_mapFramedLift {A B k : Type*} [CommRing A] [CommRing B] [CommRing k]
    [Nontrivial B] (f : A →+* B) (πB : B →+* k) {d : ℕ} {F : FramedLiftAlgebra A k d}
    (hsurj : Function.Surjective πB) (hcomp : πB.comp f = F.augHom)
    (hmon : F.lattice.eisenstein.Monic) (hF : IsHeightLift F) :
    IsHeightLift (mapFramedLift f πB F) := by
  refine ⟨hsurj, ?_, ?_, isFiniteHeight_baseChange f hmon hF.2.2.2⟩
  · dsimp only [mapFramedLift]
    have hdet : (F.liftMat.map f).det = f F.liftMat.det := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    exact hdet ▸ hF.2.1.map f
  · refine Matrix.ext fun i j ↦ ?_
    simp only [mapFramedLift, Matrix.map_apply]
    have hpt : πB (f (F.liftMat i j)) = F.augHom (F.liftMat i j) :=
      RingHom.congr_fun hcomp (F.liftMat i j)
    rw [hpt, ← hF.2.2.1, Matrix.map_apply]

/-! ### 6. Concrete Non-Diagonal Higher-Rank Ground Producers and Sharpness Theorems -/

private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  rintro ⟨_ | _ | n, hn⟩
  · exact h0
  · exact h1
  · omega
private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  rintro ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega
private theorem mat2_ext {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N :=
  Matrix.ext <| fin2_all (fin2_all h00 h01) (fin2_all h10 h11)
private theorem mat3_ext {α : Type*} {M N : Matrix (Fin 3) (Fin 3) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N :=
  Matrix.ext <| fin3_all (fin3_all h00 h01 h02) (fin3_all h10 h11 h12) (fin3_all h20 h21 h22)
private theorem mat2_mul_eq {S : Type*} [CommRing S] (a b c d x y z w : S) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![x, y], ![z, w]] =
      Matrix.of ![![a * x + b * z, a * y + b * w], ![c * x + d * z, c * y + d * w]] :=
  mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
private theorem mat2_smul_one {S : Type*} [CommRing S] (c : S) :
    c • (1 : Matrix (Fin 2) (Fin 2) S) = Matrix.of ![![c, 0], ![0, c]] :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)
private theorem mat2_of_eq {S : Type*} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : S}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] = Matrix.of ![![a₂, b₂], ![c₂, d₂]] := by
  rw [ha, hb, hc, hd]
private theorem mat3_mul_eq {S : Type*} [CommRing S]
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ : S) :
    Matrix.of ![![a₀₀, a₀₁, a₀₂], ![a₁₀, a₁₁, a₁₂], ![a₂₀, a₂₁, a₂₂]] *
        Matrix.of ![![b₀₀, b₀₁, b₀₂], ![b₁₀, b₁₁, b₁₂], ![b₂₀, b₂₁, b₂₂]] =
      Matrix.of ![![a₀₀ * b₀₀ + a₀₁ * b₁₀ + a₀₂ * b₂₀, a₀₀ * b₀₁ + a₀₁ * b₁₁ + a₀₂ * b₂₁,
          a₀₀ * b₀₂ + a₀₁ * b₁₂ + a₀₂ * b₂₂],
        ![a₁₀ * b₀₀ + a₁₁ * b₁₀ + a₁₂ * b₂₀, a₁₀ * b₀₁ + a₁₁ * b₁₁ + a₁₂ * b₂₁,
          a₁₀ * b₀₂ + a₁₁ * b₁₂ + a₁₂ * b₂₂],
        ![a₂₀ * b₀₀ + a₂₁ * b₁₀ + a₂₂ * b₂₀, a₂₀ * b₀₁ + a₂₁ * b₁₁ + a₂₂ * b₂₁,
          a₂₀ * b₀₂ + a₂₁ * b₁₂ + a₂₂ * b₂₂]] :=
  mat3_ext (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
private theorem mat3_smul_one {S : Type*} [CommRing S] (c : S) :
    c • (1 : Matrix (Fin 3) (Fin 3) S) = Matrix.of ![![c, 0, 0], ![0, c, 0], ![0, 0, c]] :=
  mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
private theorem mat3_of_eq {S : Type*}
    {a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ : S}
    (h00 : a₀₀ = b₀₀) (h01 : a₀₁ = b₀₁) (h02 : a₀₂ = b₀₂) (h10 : a₁₀ = b₁₀) (h11 : a₁₁ = b₁₁)
    (h12 : a₁₂ = b₁₂) (h20 : a₂₀ = b₂₀) (h21 : a₂₁ = b₂₁) (h22 : a₂₂ = b₂₂) :
    Matrix.of ![![a₀₀, a₀₁, a₀₂], ![a₁₀, a₁₁, a₁₂], ![a₂₀, a₂₁, a₂₂]] =
      Matrix.of ![![b₀₀, b₀₁, b₀₂], ![b₁₀, b₁₁, b₁₂], ![b₂₀, b₂₁, b₂₂]] := by
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
private theorem pureEisenstein_const {e : ℕ} (he : 1 ≤ e) (ϖ : ℤ) :
    PowerSeries.constantCoeff ((pureEisenstein e ϖ : ℤ[X]) : PowerSeries ℤ) = ϖ := by
  rw [constantCoeff_coe_poly, pureEisenstein_coeff_zero he ϖ]
private theorem ne_of_const_ne {d : ℕ} {M N : Matrix (Fin d) (Fin d) (PowerSeries ℤ)}
    (i j : Fin d) (h : PowerSeries.constantCoeff (M i j) ≠ PowerSeries.constantCoeff (N i j)) :
    M ≠ N := fun heq ↦ h (congrArg PowerSeries.constantCoeff (congrFun (congrFun heq i) j))

/-- Non-diagonal rank-$2$ Breuil-Kisin lattice over $\mathbb{Z}\llbracket u \rrbracket$ at $p = 3$
with $E(u) = u^2 + 3$ and height $h = 2$. -/
noncomputable def unipotentRankTwo : BreuilKisinLattice ℤ 2 where
  eisenstein := pureEisenstein 2 3
  height := 2
  matPhi := Matrix.of ![![((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ),
      PowerSeries.X * ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 2],
    ![((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ),
      (1 + PowerSeries.X) * ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 2]]
  matPsi := Matrix.of ![![(1 + PowerSeries.X) * ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ),
      -PowerSeries.X * ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ)], ![-1, 1]]

/-- Ground verification that `unipotentRankTwo` satisfies `IsFiniteHeight`. -/
theorem unipotentRankTwo_finiteHeight : IsFiniteHeight unipotentRankTwo := by
  refine ⟨?_, ?_, ?_⟩
  · rw [unipotentRankTwo, pureEisenstein_degree (by norm_num) (3 : ℤ)]
    norm_num
  · dsimp only [unipotentRankTwo]
    rw [mat2_mul_eq, mat2_smul_one]
    exact mat2_of_eq (by ring) (by ring) (by ring) (by ring)
  · dsimp only [unipotentRankTwo]
    rw [mat2_mul_eq, mat2_smul_one]
    exact mat2_of_eq (by ring) (by ring) (by ring) (by ring)

/-- Ground verification of all four fields and non-diagonality of `unipotentRankTwo`. -/
theorem unipotentRankTwo_entries :
    unipotentRankTwo.eisenstein = pureEisenstein 2 3 ∧ unipotentRankTwo.height = 2 ∧
      unipotentRankTwo.matPhi 0 1 ≠ 0 ∧ unipotentRankTwo.matPsi 1 0 = -1 := by
  refine ⟨rfl, rfl, fun hzero ↦ ?_, rfl⟩
  have hc1 := congrArg (PowerSeries.coeff (R := ℤ) 1) hzero
  change PowerSeries.coeff (R := ℤ) 1
      (PowerSeries.X * ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 2) =
    PowerSeries.coeff (R := ℤ) 1 0 at hc1
  rw [map_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_pow, pureEisenstein_const (by norm_num) 3] at hc1
  norm_num at hc1

/-- Coordinate-free module height $\le 2$ for `unipotentRankTwo` at $p = 3$. -/
theorem unipotentRankTwo_moduleHeight :
    HasHeightLe unipotentRankTwo.eisenstein unipotentRankTwo.height
      (semilinearFrob (RingHom.id ℤ) 3 unipotentRankTwo) :=
  finiteHeight_imp_hasHeightLe (RingHom.id ℤ) 3 unipotentRankTwo_finiteHeight

/-- Non-diagonal rank-$3$ Breuil-Kisin lattice over $\mathbb{Z}\llbracket u \rrbracket$ at $p = 5$
with $E(u) = u^3 + 5$ and height $h = 3$ across elementary-divisor weights $(0, 1, 3)$. -/
noncomputable def shearRankThree : BreuilKisinLattice ℤ 3 where
  eisenstein := pureEisenstein 3 5
  height := 3
  matPhi := Matrix.of ![![1, PowerSeries.X * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ),
      PowerSeries.X ^ 2 * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3],
    ![0, ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ),
      PowerSeries.X * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3],
    ![0, 0, ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3]]
  matPsi := Matrix.of ![![((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3,
      -PowerSeries.X * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3, 0],
    ![0, ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 2,
      -PowerSeries.X * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 2], ![0, 0, 1]]

/-- Ground verification that `shearRankThree` satisfies `IsFiniteHeight`. -/
theorem shearRankThree_finiteHeight : IsFiniteHeight shearRankThree := by
  refine ⟨?_, ?_, ?_⟩
  · rw [shearRankThree, pureEisenstein_degree (by norm_num) (5 : ℤ)]
    norm_num
  · dsimp only [shearRankThree]
    rw [mat3_mul_eq, mat3_smul_one]
    exact mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  · dsimp only [shearRankThree]
    rw [mat3_mul_eq, mat3_smul_one]
    exact mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)

/-- Ground verification of all four fields and non-diagonality of `shearRankThree`. -/
theorem shearRankThree_entries :
    shearRankThree.eisenstein = pureEisenstein 3 5 ∧ shearRankThree.height = 3 ∧
      shearRankThree.matPhi 0 2 ≠ 0 ∧ shearRankThree.matPsi 1 2 ≠ 0 := by
  refine ⟨rfl, rfl, fun h02 ↦ ?_, fun h12 ↦ ?_⟩
  · have hc2 := congrArg (PowerSeries.coeff (R := ℤ) 2) h02
    change PowerSeries.coeff (R := ℤ) 2
        (PowerSeries.X ^ 2 * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3) =
      PowerSeries.coeff (R := ℤ) 2 0 at hc2
    have hpow : PowerSeries.X ^ 2 * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3 =
        PowerSeries.X * (PowerSeries.X *
          ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3) := by ring
    rw [map_zero, hpow, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      pureEisenstein_const (by norm_num) 5] at hc2
    norm_num at hc2
  · have hc1 := congrArg (PowerSeries.coeff (R := ℤ) 1) h12
    change PowerSeries.coeff (R := ℤ) 1
        (-PowerSeries.X * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 2) =
      PowerSeries.coeff (R := ℤ) 1 0 at hc1
    have hneg : -PowerSeries.X * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 2 =
        PowerSeries.X * (-(((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 2)) := by ring
    rw [map_zero, hneg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_neg, map_pow, pureEisenstein_const (by norm_num) 5] at hc1
    norm_num at hc1

/-- Non-diagonal rank-$2$ Frobenius gauge morphism over $\mathbb{Z}\llbracket u \rrbracket$ at
$p = 3$ with pairwise distinct `sourcePhi`, `targetPhi`, and `transMat`. -/
noncomputable def gaugeRankTwo : BreuilKisinHom ℤ 2 where
  sourcePhi := unipotentRankTwo.matPhi
  targetPhi := Matrix.of ![![1, PowerSeries.X], ![0, 1]] * unipotentRankTwo.matPhi *
    Matrix.of ![![1, -(PowerSeries.X ^ 3)], ![0, 1]]
  transMat := Matrix.of ![![1, PowerSeries.X], ![0, 1]]

/-- Ground verification that `gaugeRankTwo` satisfies `IsFrobMorphism` at $p = 3$. -/
theorem gaugeRankTwo_morphism : IsFrobMorphism (RingHom.id ℤ) 3 gaugeRankTwo := by
  unfold IsFrobMorphism gaugeRankTwo
  dsimp only
  have hmap : (Matrix.of ![![(1 : PowerSeries ℤ), PowerSeries.X], ![0, 1]]).map
      (frobSeries (RingHom.id ℤ) 3) = Matrix.of ![![1, PowerSeries.X ^ 3], ![0, 1]] :=
    mat2_ext (by simp) (by simp) (by simp) (by simp)
  have hinv : Matrix.of ![![(1 : PowerSeries ℤ), -(PowerSeries.X ^ 3)], ![0, 1]] *
      Matrix.of ![![1, PowerSeries.X ^ 3], ![0, 1]] = 1 := by
    rw [mat2_mul_eq, ← one_smul (PowerSeries ℤ) (1 : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ)),
      mat2_smul_one]
    exact mat2_of_eq (by ring) (by ring) (by ring) (by ring)
  rw [hmap, Matrix.mul_assoc _ (Matrix.of ![![(1 : PowerSeries ℤ), -(PowerSeries.X ^ 3)], ![0, 1]]),
    hinv, Matrix.mul_one]

/-- Ground verification that all three matrix fields of `gaugeRankTwo` are pairwise distinct. -/
theorem gaugeRankTwo_distinct :
    gaugeRankTwo.sourcePhi ≠ gaugeRankTwo.targetPhi ∧
      gaugeRankTwo.sourcePhi ≠ gaugeRankTwo.transMat ∧
      gaugeRankTwo.targetPhi ≠ gaugeRankTwo.transMat := by
  have ht00 : gaugeRankTwo.targetPhi 0 0 =
      (1 + PowerSeries.X) * ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ) := by
    unfold gaugeRankTwo unipotentRankTwo
    dsimp only
    rw [mat2_mul_eq, mat2_mul_eq]
    dsimp
    ring
  refine ⟨fun hst ↦ ?_, ne_of_const_ne 0 0 ?_, ne_of_const_ne 0 0 ?_⟩
  · have h00 := congrFun (congrFun hst 0) 0
    rw [ht00] at h00
    have hc1 := congrArg (PowerSeries.coeff (R := ℤ) 1) h00
    change PowerSeries.coeff (R := ℤ) 1 ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ) =
      PowerSeries.coeff (R := ℤ) 1
        ((1 + PowerSeries.X) * ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ)) at hc1
    have hlhs : PowerSeries.coeff (R := ℤ) 1
        ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ) = 0 := by
      rw [Polynomial.coeff_coe, pureEisenstein, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (by omega), zero_add, Polynomial.coeff_C_of_ne_zero (by omega)]
    rw [add_mul, one_mul, map_add, hlhs, zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, pureEisenstein_const (by norm_num) 3] at hc1
    omega
  · change PowerSeries.constantCoeff ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ) ≠
      PowerSeries.constantCoeff (1 : PowerSeries ℤ)
    rw [map_one, pureEisenstein_const (by norm_num) 3]
    omega
  · rw [ht00]
    change PowerSeries.constantCoeff
        ((1 + PowerSeries.X) * ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ)) ≠
      PowerSeries.constantCoeff (1 : PowerSeries ℤ)
    rw [map_mul, map_add, map_one, PowerSeries.constantCoeff_X, add_zero,
      pureEisenstein_const (by norm_num) 3]
    omega

/-- Non-diagonal rank-$3$ Frobenius gauge morphism over $\mathbb{Z}\llbracket u \rrbracket$ at
$p = 5$ with pairwise distinct `sourcePhi`, `targetPhi`, and `transMat`. -/
noncomputable def gaugeRankThree : BreuilKisinHom ℤ 3 where
  sourcePhi := shearRankThree.matPhi
  targetPhi := Matrix.of ![![1, 0, PowerSeries.X], ![0, 1, 0], ![0, 0, 1]] *
    shearRankThree.matPhi * Matrix.of ![![1, 0, -(PowerSeries.X ^ 5)], ![0, 1, 0], ![0, 0, 1]]
  transMat := Matrix.of ![![1, 0, PowerSeries.X], ![0, 1, 0], ![0, 0, 1]]

/-- Ground verification that `gaugeRankThree` satisfies `IsFrobMorphism` at $p = 5$. -/
theorem gaugeRankThree_morphism : IsFrobMorphism (RingHom.id ℤ) 5 gaugeRankThree := by
  unfold IsFrobMorphism gaugeRankThree
  dsimp only
  have hmap : (Matrix.of ![![(1 : PowerSeries ℤ), 0, PowerSeries.X], ![0, 1, 0], ![0, 0, 1]]).map
      (frobSeries (RingHom.id ℤ) 5) =
      Matrix.of ![![1, 0, PowerSeries.X ^ 5], ![0, 1, 0], ![0, 0, 1]] :=
    mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  have hinv : Matrix.of ![![(1 : PowerSeries ℤ), 0, -(PowerSeries.X ^ 5)], ![0, 1, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, PowerSeries.X ^ 5], ![0, 1, 0], ![0, 0, 1]] = 1 := by
    rw [mat3_mul_eq, ← one_smul (PowerSeries ℤ) (1 : Matrix (Fin 3) (Fin 3) (PowerSeries ℤ)),
      mat3_smul_one]
    exact mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  rw [hmap, Matrix.mul_assoc _
    (Matrix.of ![![(1 : PowerSeries ℤ), 0, -(PowerSeries.X ^ 5)], ![0, 1, 0], ![0, 0, 1]]),
    hinv, Matrix.mul_one]

/-- Ground verification that all three matrix fields of `gaugeRankThree` are pairwise distinct. -/
theorem gaugeRankThree_distinct :
    gaugeRankThree.sourcePhi ≠ gaugeRankThree.targetPhi ∧
      gaugeRankThree.sourcePhi ≠ gaugeRankThree.transMat ∧
      gaugeRankThree.targetPhi ≠ gaugeRankThree.transMat := by
  have ht02 : gaugeRankThree.targetPhi 0 2 = -(PowerSeries.X ^ 5) +
      (PowerSeries.X ^ 2 + PowerSeries.X) *
        ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3 := by
    unfold gaugeRankThree shearRankThree
    dsimp only
    rw [mat3_mul_eq, mat3_mul_eq]
    dsimp
    ring
  have ht11 : gaugeRankThree.targetPhi 1 1 =
      ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) := by
    unfold gaugeRankThree shearRankThree
    dsimp only
    rw [mat3_mul_eq, mat3_mul_eq]
    dsimp
    ring
  refine ⟨fun hst ↦ ?_, ne_of_const_ne 1 1 ?_, ne_of_const_ne 1 1 ?_⟩
  · have h02 := congrFun (congrFun hst 0) 2
    rw [ht02] at h02
    have hc1 := congrArg (PowerSeries.coeff (R := ℤ) 1) h02
    change PowerSeries.coeff (R := ℤ) 1
        (PowerSeries.X ^ 2 * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3) =
      PowerSeries.coeff (R := ℤ) 1 (-(PowerSeries.X ^ 5) +
        (PowerSeries.X ^ 2 + PowerSeries.X) *
          ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3) at hc1
    have hlhs : PowerSeries.coeff (R := ℤ) 1
        (PowerSeries.X ^ 2 * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3) = 0 := by
      have hpow : PowerSeries.X ^ 2 * ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3 =
          PowerSeries.X * (PowerSeries.X *
            ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ^ 3) := by ring
      rw [hpow, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    have hx5 : PowerSeries.coeff (R := ℤ) 1 (PowerSeries.X ^ 5) = 0 := by
      rw [PowerSeries.coeff_X_pow]
      simp
    rw [add_mul, map_add, map_neg, hx5, neg_zero, zero_add, map_add, hlhs, zero_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      pureEisenstein_const (by norm_num) 5] at hc1
    norm_num at hc1
  · change PowerSeries.constantCoeff ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ≠
      PowerSeries.constantCoeff (1 : PowerSeries ℤ)
    rw [map_one, pureEisenstein_const (by norm_num) 5]
    omega
  · rw [ht11]
    change PowerSeries.constantCoeff ((pureEisenstein 3 (5 : ℤ) : ℤ[X]) : PowerSeries ℤ) ≠
      PowerSeries.constantCoeff (1 : PowerSeries ℤ)
    rw [map_one, pureEisenstein_const (by norm_num) 5]
    omega

/-- Non-diagonal rank-$2$ framed Galois lifting algebra over $(\mathbb{Z}, \mathbb{Z}/3\mathbb{Z})$
paired with `unipotentRankTwo`. -/
noncomputable def liftRankTwo : FramedLiftAlgebra ℤ (ZMod 3) 2 where
  augHom := Int.castRingHom (ZMod 3)
  liftMat := Matrix.of ![![1, 4], ![1, 5]]
  resMat := Matrix.of ![![1, 1], ![1, 2]]
  lattice := unipotentRankTwo

/-- Ground verification that `liftRankTwo` satisfies `IsHeightLift`. -/
theorem liftRankTwo_heightLift : IsHeightLift liftRankTwo := by
  refine ⟨ZMod.intCast_surjective, ?_, mat2_ext (by simp [liftRankTwo]) ?_
    (by simp [liftRankTwo]) ?_, unipotentRankTwo_finiteHeight⟩
  · exact (show liftRankTwo.liftMat.det = 1 by simp [liftRankTwo, Matrix.det_fin_two]) ▸ isUnit_one
  · simp only [liftRankTwo, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.coe_castRingHom]
    rw [show (4 : ℤ) = 1 + (3 : ℕ) by norm_num, Int.cast_add, Int.cast_one, Int.cast_natCast,
      ZMod.natCast_self, add_zero]
  · simp only [liftRankTwo, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.coe_castRingHom]
    rw [show (5 : ℤ) = 2 + (3 : ℕ) by norm_num, Int.cast_add, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_self, add_zero]

/-- Ground verification exercising all four fields of `liftRankTwo`. -/
theorem liftRankTwo_entries :
    liftRankTwo.liftMat 0 1 = 4 ∧ liftRankTwo.resMat 0 1 = 1 ∧
      liftRankTwo.augHom 3 = 0 ∧ liftRankTwo.lattice.height = 2 :=
  ⟨rfl, rfl, by exact_mod_cast ZMod.natCast_self 3, rfl⟩

/-- Non-diagonal rank-$3$ framed Galois lifting algebra over $(\mathbb{Z}, \mathbb{Z}/5\mathbb{Z})$
paired with `shearRankThree`. -/
noncomputable def liftRankThree : FramedLiftAlgebra ℤ (ZMod 5) 3 where
  augHom := Int.castRingHom (ZMod 5)
  liftMat := Matrix.of ![![1, 6, 2], ![0, 1, 7], ![0, 0, 1]]
  resMat := Matrix.of ![![1, 1, 2], ![0, 1, 2], ![0, 0, 1]]
  lattice := shearRankThree

/-- Ground verification that `liftRankThree` satisfies `IsHeightLift`. -/
theorem liftRankThree_heightLift : IsHeightLift liftRankThree := by
  refine ⟨ZMod.intCast_surjective, ?_, mat3_ext
    (by simp [liftRankThree]) ?_ (by simp [liftRankThree])
    (by simp [liftRankThree]) (by simp [liftRankThree]) ?_
    (by simp [liftRankThree]) (by simp [liftRankThree]) (by simp [liftRankThree]),
    shearRankThree_finiteHeight⟩
  · exact (show liftRankThree.liftMat.det = 1 by
      simp [liftRankThree, Matrix.det_fin_three]) ▸ isUnit_one
  · simp only [liftRankThree, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.coe_castRingHom]
    rw [show (6 : ℤ) = 1 + (5 : ℕ) by norm_num, Int.cast_add, Int.cast_one, Int.cast_natCast,
      ZMod.natCast_self, add_zero]
  · simp only [liftRankThree, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Int.coe_castRingHom]
    rw [show (7 : ℤ) = 2 + (5 : ℕ) by norm_num, Int.cast_add, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_self, add_zero]

/-- Ground verification exercising all four fields of `liftRankThree`. -/
theorem liftRankThree_entries :
    liftRankThree.liftMat 0 1 = 6 ∧ liftRankThree.resMat 1 2 = 2 ∧
      liftRankThree.augHom 5 = 0 ∧ liftRankThree.lattice.height = 3 :=
  ⟨rfl, rfl, by exact_mod_cast ZMod.natCast_self 5, rfl⟩

/-- **Sharpness 1 (Height bound $h = 2$ vs $h = 1$)**: `unipotentRankTwo` has finite height
$\le 2$, but admits no height-$\le 1$ inverse matrix over $\mathbb{Z}\llbracket u \rrbracket$. -/
theorem sharpness_height_bound_strict :
    IsFiniteHeight unipotentRankTwo ∧
      ¬ ∃ B : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ),
        unipotentRankTwo.matPhi * B =
          ((unipotentRankTwo.eisenstein : PowerSeries ℤ) ^ 1) • 1 := by
  refine ⟨unipotentRankTwo_finiteHeight, fun ⟨B, hB⟩ ↦ ?_⟩
  have hmul : (unipotentRankTwo.matPsi * unipotentRankTwo.matPhi) * B =
      unipotentRankTwo.matPsi * (((unipotentRankTwo.eisenstein : PowerSeries ℤ) ^ 1) • 1) := by
    rw [Matrix.mul_assoc, hB]
  rw [unipotentRankTwo_finiteHeight.2.2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at hmul
  have h11 := congrArg (PowerSeries.constantCoeff (R := ℤ)) (congrFun (congrFun hmul 1) 1)
  have hpsi11 : unipotentRankTwo.matPsi 1 1 = 1 := by simp [unipotentRankTwo]
  have heis : unipotentRankTwo.eisenstein = pureEisenstein 2 (3 : ℤ) := rfl
  have hh : unipotentRankTwo.height = 2 := rfl
  simp only [Matrix.smul_apply, smul_eq_mul, heis, hh, hpsi11, pow_one, mul_one, map_mul,
    map_pow] at h11
  rw [pureEisenstein_const (by norm_num) 3] at h11
  omega

/-- **Sharpness 2 (Failure of mod-$u$ uniqueness in characteristic $p$ without inverting $p$)**:
over $\mathbb{Z}/3\mathbb{Z}$ at $p = 3$, there exist a finite-height ($\le 2$) rank-$2$ lattice
$L$ and $T \neq I_2$ intertwining `L.matPhi` with $T(0) = I_2$. -/
theorem sharpness_char_p_nonuniqueness :
    ∃ (L : BreuilKisinLattice (ZMod 3) 2) (T : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod 3))),
      IsFiniteHeight L ∧
        L.matPhi * T.map (frobSeries (RingHom.id (ZMod 3)) 3) = T * L.matPhi ∧
        T.map PowerSeries.constantCoeff = 1 ∧ T ≠ 1 := by
  let L : BreuilKisinLattice (ZMod 3) 2 :=
    { eisenstein := Polynomial.X, height := 2
      matPhi := Matrix.of ![![1, PowerSeries.X ^ 2 - 1], ![0, PowerSeries.X ^ 2]]
      matPsi := Matrix.of ![![PowerSeries.X ^ 2, 1 - PowerSeries.X ^ 2], ![0, 1]] }
  let T : Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod 3)) := Matrix.of ![![1, PowerSeries.X], ![0, 1]]
  refine ⟨L, T, ⟨by rw [Polynomial.degree_X], ?_, ?_⟩, ?_,
    mat2_ext (by simp [T]) (by simp [T]) (by simp [T]) (by simp [T]), fun hT1 ↦ ?_⟩
  · simp only [L, Polynomial.coe_X]
    rw [mat2_mul_eq, mat2_smul_one]
    exact mat2_of_eq (by ring) (by ring) (by ring) (by ring)
  · simp only [L, Polynomial.coe_X]
    rw [mat2_mul_eq, mat2_smul_one]
    exact mat2_of_eq (by ring) (by ring) (by ring) (by ring)
  · have hmap : T.map (frobSeries (RingHom.id (ZMod 3)) 3) =
        Matrix.of ![![1, PowerSeries.X ^ 3], ![0, 1]] :=
      mat2_ext (by simp [T]) (by simp [T]) (by simp [T]) (by simp [T])
    rw [hmap]
    simp only [L, T]
    rw [mat2_mul_eq, mat2_mul_eq]
    exact mat2_of_eq (by ring) (by ring) (by ring) (by ring)
  · have h01 := congrArg (PowerSeries.coeff (R := ZMod 3) 1) (congrFun (congrFun hT1 0) 1)
    rw [Matrix.one_apply_ne (by simp : (0 : Fin 2) ≠ 1), map_zero] at h01
    change PowerSeries.coeff (R := ZMod 3) 1 PowerSeries.X = 0 at h01
    rw [PowerSeries.coeff_one_X] at h01
    exact one_ne_zero h01

/-- **Sharpness 3 (Eisenstein constant-term divisibility vs unit constant term)**: in
$\mathbb{Z}\llbracket u \rrbracket$, $u^2 + 1$ is a unit whereas $u^2 + 3$ is not a unit. -/
theorem sharpness_non_eisenstein_unit_const :
    IsUnit ((pureEisenstein 2 (1 : ℤ) : ℤ[X]) : PowerSeries ℤ) ∧
      ¬ IsUnit ((pureEisenstein 2 (3 : ℤ) : ℤ[X]) : PowerSeries ℤ) := by
  refine ⟨?_, fun hu ↦ ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, pureEisenstein_const (by norm_num) 1]
    exact isUnit_one
  · rw [PowerSeries.isUnit_iff_constantCoeff, pureEisenstein_const (by norm_num) 3] at hu
    rcases Int.isUnit_iff.mp hu with h1 | hm1
    · omega
    · omega

/-- **Sharpness 4 (Necessity of radical saturation in Kisin's flat reduced quotient)**: over
$\mathbb{Z}[\varepsilon] / (\varepsilon^2)$, the raw quotient by `defectIdeal` is not reduced,
whereas Kisin's quotient by `kisinIdeal` is reduced. -/
theorem sharpness_defect_ideal_unreduced :
    ¬ IsReduced (DualNumber ℤ ⧸
        defectIdeal (baseChange (algebraMap ℤ (DualNumber ℤ)) unipotentRankTwo)) ∧
      IsReduced (DualNumber ℤ ⧸
        kisinIdeal 3 (baseChange (algebraMap ℤ (DualNumber ℤ)) unipotentRankTwo)) := by
  refine ⟨?_, isReduced_kisinQuotient 3 _⟩
  intro hred
  have hbot : defectIdeal (baseChange (algebraMap ℤ (DualNumber ℤ)) unipotentRankTwo) = ⊥ :=
    defectIdeal_eq_bot_of_finite (isFiniteHeight_baseChange (algebraMap ℤ (DualNumber ℤ))
      (pureEisenstein_monic (by norm_num) (3 : ℤ)) unipotentRankTwo_finiteHeight)
  let q : DualNumber ℤ ⧸
      defectIdeal (baseChange (algebraMap ℤ (DualNumber ℤ)) unipotentRankTwo) :=
    Ideal.Quotient.mk _ DualNumber.eps
  have hq_sq : q ^ 2 = 0 := by
    change (Ideal.Quotient.mk _ (DualNumber.eps : DualNumber ℤ)) ^ 2 = 0
    rw [← map_pow, sq, DualNumber.eps_mul_eps, map_zero]
  have hmem : (DualNumber.eps : DualNumber ℤ) ∈
      defectIdeal (baseChange (algebraMap ℤ (DualNumber ℤ)) unipotentRankTwo) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (hred.eq_zero q ⟨2, hq_sq⟩)
  rw [hbot, Ideal.mem_bot] at hmem
  have hsnd := congrArg TrivSqZeroExt.snd hmem
  simp only [DualNumber.eps, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at hsnd
  exact one_ne_zero hsnd

end NumberTheory.GaloisDeformation.BreuilKisinModul
