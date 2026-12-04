module

public import PaperLib.AlgebraicGeometry.AbelianVarieties.MessingCrystalTrivialization
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Matrix-Valued Katz Differential Operators, PEL Symmetries, and `p`-Adic Congruences

This module develops N. M. Katz's universal Serre-Tate coordinate differential operators on
ordinary PEL formal deformation spaces in arbitrary finite signature `(I, J)` (N. M. Katz,
*p-adic L-functions for CM fields*, Invent. Math. **49** (1978), 199-297, Sec. 2-3, and
*Surfaces Algebriques*, Springer LNM **868** (1981), Sec. 3-4, and E. Eischen, M. Harris, J. Li, and
C. Skinner, *p-adic L-functions for unitary groups*, Forum Math. Pi **8** (2020), e9, Sec. 2-3).
-/

@[expose] public section

namespace AlgebraicGeometry.AbelianVarieties

open MvPowerSeries

/-! ### Section 1: Matrix-Valued Katz Operators and Unit-Root-Projected Gauss-Manin Connection -/

section KatzOperators

variable {I J U V W R S : Type*} [CommRing R]

/-- Power-series coefficient formula for `D_u` at `d` (`\label{lem:ptm-deriv-foundations}`). -/
theorem katzTheta_coeff_serreTateDeriv (u : I × J) (f : MvPowerSeries (I × J) R)
    (d : (I × J) →₀ ℕ) : coeff d (serreTateDeriv u f) =
      coeff (d + Finsupp.single u 1) f * (d u + 1 : R) + coeff d f * (d u : R) := by
  classical
  change coeff d (((1 : MvPowerSeries (I × J) R) + X u) * pderiv u f) = _
  rw [ add_mul, one_mul, map_add, coeff_pderiv, X_def, coeff_monomial_mul ]
  split_ifs with hle
  · have hdu : 1 ≤ d u := by simpa using hle u
    have hsub : d - Finsupp.single u 1 + Finsupp.single u 1 = d := tsub_add_cancel_of_le hle
    have hval : (d - Finsupp.single u (1 : ℕ)) u = d u - 1 := by simp
    rw [ one_mul, coeff_pderiv, hsub, hval, Nat.cast_sub hdu, Nat.cast_one, sub_add_cancel ]
  · have hdu0 : d u = 0 := by
      by_contra hne
      refine hle fun w ↦ ?_
      by_cases hw : w = u
      · subst hw
        simpa using Nat.one_le_iff_ne_zero.mpr hne
      · simp [hw]
    rw [ hdu0, Nat.cast_zero, mul_zero, add_zero ]
/-- Pairwise commutativity `D_u ∘ D_v = D_v ∘ D_u` (`\label{lem:ptm-deriv-foundations}`). -/
theorem katzTheta_comm (u v : I × J) (f : MvPowerSeries (I × J) R) :
    serreTateDeriv u (serreTateDeriv v f) = serreTateDeriv v (serreTateDeriv u f) := by
  classical
  by_cases huv : u = v
  · subst huv
    rfl
  · ext d
    rw [ katzTheta_coeff_serreTateDeriv, katzTheta_coeff_serreTateDeriv,
      katzTheta_coeff_serreTateDeriv, katzTheta_coeff_serreTateDeriv,
      katzTheta_coeff_serreTateDeriv, katzTheta_coeff_serreTateDeriv ]
    have h1 : (d + Finsupp.single u (1 : ℕ)) v = d v := by simp [huv]
    have h2 : (d + Finsupp.single v (1 : ℕ)) u = d u := by simp [Ne.symm huv]
    have h3 : d + Finsupp.single v 1 + Finsupp.single u 1 =
        d + Finsupp.single u 1 + Finsupp.single v 1 := by abel
    rw [ h1, h2, h3 ]
    ring
/-- Base-change naturality of `serreTateDeriv` (`\label{lem:ptm-deriv-foundations}`). -/
theorem katzTheta_serreTateDeriv_map [CommRing S] (φ : R →+* S)
    (u : I × J) (f : MvPowerSeries (I × J) R) :
    serreTateDeriv u (map φ f) = map φ (serreTateDeriv u f) := by
  ext d
  simp [katzTheta_coeff_serreTateDeriv, coeff_map]
/-- Explicit formula `q_u = 1 + X u` (`\label{lem:ptm-deriv-foundations}`). -/
theorem pelQExp_serreTateQ_eq (u : I × J) : serreTateQ R u = 1 + X u := rfl
/-- Explicit product formula for `q^ν` (`\label{lem:ptm-deriv-foundations}`). -/
theorem pelQExp_serreTateMonomial_eq [Fintype I] [Fintype J] (ν : Matrix I J ℕ) :
    serreTateMonomial R ν =
      ∏ u : I × J, ((1 : MvPowerSeries (I × J) R) + X u) ^ (ν u.1 u.2) := rfl
/-- Action of `serreTateDeriv u` on `q_v = 1 + t_v` (`\label{lem:ptm-deriv-foundations}`). -/
theorem katzTheta_deriv_serreTateQ [DecidableEq I] [DecidableEq J] (u v : I × J) :
    serreTateDeriv u (serreTateQ R v) = if v = u then serreTateQ R u else 0 := by
  change ((1 : MvPowerSeries (I × J) R) + X u) * pderiv u (1 + X v) = _
  rw [ map_add, pderiv_one, zero_add ]
  split_ifs with hvu
  · subst hvu
    rw [ pderiv_X_self, mul_one ]
    rfl
  · rw [ pderiv_X_of_ne hvu, mul_zero ]
/-- Identity law `q^0 = 1` (`\label{lem:ptm-deriv-foundations}`). -/
@[scoped simp] theorem pelQExp_serreTateMonomial_zero [Fintype I] [Fintype J] :
    serreTateMonomial R (0 : Matrix I J ℕ) = 1 := by
  rw [ pelQExp_serreTateMonomial_eq ]
  simp
/-- Multiplicative law `q^(μ + ν) = q^μ * q^ν` (`\label{lem:ptm-deriv-foundations}`). -/
theorem pelQExp_serreTateMonomial_add [Fintype I] [Fintype J] (μ ν : Matrix I J ℕ) :
    serreTateMonomial R (μ + ν) = serreTateMonomial R μ * serreTateMonomial R ν := by
  simp only [pelQExp_serreTateMonomial_eq, Matrix.add_apply, pow_add, Finset.prod_mul_distrib]
/-- Constant coefficient `constantCoeff (q^ν) = 1` (`\label{lem:ptm-deriv-foundations}`). -/
@[scoped simp]
theorem pelQExp_constantCoeff_serreTateMonomial [Fintype I] [Fintype J] (ν : Matrix I J ℕ) :
    constantCoeff (serreTateMonomial R ν) = 1 := by
  rw [ pelQExp_serreTateMonomial_eq, map_prod ]
  simp
private theorem ptm_deriv_finset_prod {ι : Type*} [CommRing S] [Algebra R S] [DecidableEq ι]
    (D : Derivation R S S) (s : Finset ι) (g : ι → S) :
    D (∏ k ∈ s, g k) = ∑ j ∈ s, (∏ k ∈ s.erase j, g k) * D (g j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [ Finset.prod_cons, D.leibniz, smul_eq_mul, smul_eq_mul, ih, Finset.mul_sum,
      Finset.sum_cons, Finset.erase_cons, add_comm ]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ Finset.erase_cons_of_ne hat (fun h ↦ hat (h ▸ hj)), Finset.prod_cons ]
    ring
/-- Logarithmic eigenvalue `D_u(q^ν) = ν_{u.1, u.2} · q^ν` (`\label{lem:ptm-deriv-foundations}`). -/
theorem katzTheta_deriv_serreTateMonomial [Fintype I] [Fintype J]
    (u : I × J) (ν : Matrix I J ℕ) : serreTateDeriv u (serreTateMonomial R ν) =
      (ν u.1 u.2 : MvPowerSeries (I × J) R) * serreTateMonomial R ν := by
  classical
  have hfactor : ∀ w : I × J,
      serreTateDeriv u (((1 : MvPowerSeries (I × J) R) + X w) ^ (ν w.1 w.2)) =
        if w = u then (ν u.1 u.2 : MvPowerSeries (I × J) R) * (1 + X u) ^ (ν u.1 u.2) else 0 := by
    intro w
    split_ifs with hwu
    · subst hwu
      cases ν w.1 w.2 with
      | zero => simp
      | succ m =>
        change ((1 : MvPowerSeries (I × J) R) + X w) * pderiv w ((1 + X w) ^ (m + 1)) = _
        rw [ pderiv_pow, map_add, pderiv_one, pderiv_X_self, zero_add, mul_one, Nat.add_sub_cancel ]
        push_cast
        ring
    · change ((1 : MvPowerSeries (I × J) R) + X u) * pderiv u ((1 + X w) ^ (ν w.1 w.2)) = 0
      rw [ pderiv_pow, map_add, pderiv_one, pderiv_X_of_ne hwu, add_zero, mul_zero, mul_zero ]
  rw [ pelQExp_serreTateMonomial_eq, ptm_deriv_finset_prod, Finset.sum_eq_single u ]
  · rw [ hfactor u, ite_eq_left rfl ]
    have hprod := Finset.mul_prod_erase Finset.univ
      (fun w : I × J ↦ ((1 : MvPowerSeries (I × J) R) + X w) ^ (ν w.1 w.2)) (Finset.mem_univ u)
    rw [ ← hprod ]
    ring
  · intro w _hw hwu
    rw [ hfactor w, ite_eq_right hwu, mul_zero ]
  · exact fun hu ↦ absurd (Finset.mem_univ u) hu

/-- Unit-root-projected Gauss-Manin operator (`\label{def:ptm-projected-gauss-manin}`). -/
noncomputable def katzProjectedConn [Fintype I] (L : Matrix I J (MvPowerSeries (I × J) R))
    (u : I × J) (x : I → MvPowerSeries (I × J) R) : I → MvPowerSeries (I × J) R :=
  unitRootProj (gaussManinStep L u (hodgeIncl x))
/-- Iterated Gauss-Manin chain along `us` (`\label{def:ptm-projected-gauss-manin}`). -/
noncomputable def katzGaussManinChain [Fintype I] (L : Matrix I J (MvPowerSeries (I × J) R))
    (us : List (I × J)) (v : I ⊕ J → MvPowerSeries (I × J) R) : I ⊕ J → MvPowerSeries (I × J) R :=
  us.foldr (gaussManinStep L) v

/-- **Unit-Root-Projected Gauss-Manin Connection Theorem** (Katz 1978, Sec. 2.3): `unitRootProj`
annihilates Kodaira-Spencer curvature `∑_i x_i D_u(L_{i, j})`
(`\label{thm:ptm-projected-gauss-manin}`). -/
@[scoped simp] theorem unitRootProj_gaussManinStep_hodgeIncl [Fintype I]
    (L : Matrix I J (MvPowerSeries (I × J) R)) (u : I × J) (x : I → MvPowerSeries (I × J) R) :
    unitRootProj (gaussManinStep L u (hodgeIncl x)) = fun i ↦ serreTateDeriv u (x i) := rfl
private theorem ptm_unitRootProj_step [Fintype I] (L : Matrix I J (MvPowerSeries (I × J) R))
    (u : I × J) (v : I ⊕ J → MvPowerSeries (I × J) R) :
    unitRootProj (gaussManinStep L u v) = fun i ↦ serreTateDeriv u (unitRootProj v i) := rfl
/-- Horizontality under `k`-fold iteration (`\label{thm:ptm-projected-gauss-manin}`). -/
theorem unitRootProj_iterate_gaussManinStep_hodgeIncl [Fintype I]
    (L : Matrix I J (MvPowerSeries (I × J) R)) (u : I × J) (k : ℕ)
    (x : I → MvPowerSeries (I × J) R) :
    unitRootProj (((gaussManinStep L u)^[k]) (hodgeIncl x)) =
      fun i ↦ ((serreTateDeriv u)^[k]) (x i) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [ Function.iterate_succ_apply', ptm_unitRootProj_step, ih ]
    exact funext fun _i ↦ (Function.iterate_succ_apply' _ _ _).symm
/-- Multi-directional unit-root projection identity (`\label{thm:ptm-projected-gauss-manin}`). -/
theorem unitRootProj_katzGaussManinChain_hodgeIncl [Fintype I]
    (L : Matrix I J (MvPowerSeries (I × J) R)) (us : List (I × J))
    (x : I → MvPowerSeries (I × J) R) :
    unitRootProj (katzGaussManinChain L us (hodgeIncl x)) =
      fun i ↦ us.foldr (fun u acc ↦ serreTateDeriv u acc) (x i) := by
  induction us with
  | nil => rfl
  | cons u tail ih =>
    change unitRootProj (gaussManinStep L u (katzGaussManinChain L tail (hodgeIncl x))) = _
    rw [ ptm_unitRootProj_step, ih ]
    rfl
/-- Matrix-valued projected Gauss-Manin action (`\label{thm:ptm-projected-gauss-manin}`). -/
theorem katzMatrixProjectedGaussManin [Fintype I] (L : Matrix I J (MvPowerSeries (I × J) R))
    (u : I × J) (F : Matrix I V (MvPowerSeries (I × J) R)) :
    (Matrix.of fun i v ↦ unitRootProj (gaussManinStep L u (hodgeIncl fun i' ↦ F i' v)) i) =
      F.map (serreTateDeriv u) := Matrix.ext fun _i _v ↦ rfl

/-- Scalar-to-matrix Katz operator `Θ(f) = (D_{i, j} f)` (`\label{def:ptm-theta-operators}`). -/
noncomputable def pelThetaScalar (f : MvPowerSeries (I × J) R) :
    Matrix I J (MvPowerSeries (I × J) R) := Matrix.of fun i j ↦ serreTateDeriv (i, j) f
/-- Block / Kronecker matrix Katz operator `Θ(F)` (`\label{def:ptm-theta-operators}`). -/
noncomputable def pelThetaMatrix (F : Matrix U V (MvPowerSeries (I × J) R)) :
    Matrix (U × I) (V × J) (MvPowerSeries (I × J) R) :=
  Matrix.of fun ui vj ↦ serreTateDeriv (ui.2, vj.2) (F ui.1 vj.1)
/-- Kronecker identity lift `M ⊗ 1_K` (`\label{def:ptm-theta-operators}`). -/
def pelKroneckerId (K : Type*) [DecidableEq K] {A : Type*} [Zero A]
    (M : Matrix U V A) : Matrix (U × K) (V × K) A :=
  Matrix.of fun uk vk ↦ if uk.2 = vk.2 then M uk.1 vk.1 else 0

/-- Additivity of `pelThetaScalar` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelThetaScalar_add (f g : MvPowerSeries (I × J) R) :
    pelThetaScalar (f + g) = pelThetaScalar f + pelThetaScalar g :=
  Matrix.ext fun i j ↦ map_add (serreTateDeriv (i, j)) f g
/-- `R`-scalar linearity of `pelThetaScalar` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelThetaScalar_smul (r : R) (f : MvPowerSeries (I × J) R) :
    pelThetaScalar (r • f) = r • pelThetaScalar f :=
  Matrix.ext fun i j ↦ (serreTateDeriv (i, j)).map_smul r f
/-- Scalar Leibniz rule `Θ(f · g) = f • Θ(g) + g • Θ(f)` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelThetaScalar_mul (f g : MvPowerSeries (I × J) R) :
    pelThetaScalar (f * g) = f • pelThetaScalar g + g • pelThetaScalar f :=
  Matrix.ext fun i j ↦ (serreTateDeriv (i, j)).leibniz f g
/-- Power rule `Θ(f^m) = (m * f^(m - 1)) • Θ(f)` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelThetaScalar_pow (f : MvPowerSeries (I × J) R) (m : ℕ) :
    pelThetaScalar (f ^ m) = ((m : MvPowerSeries (I × J) R) * f ^ (m - 1)) • pelThetaScalar f :=
  Matrix.ext fun _i _j ↦ by
    simp [pelThetaScalar, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mul_assoc]
/-- Matrix eigenvalue `Θ(q^ν)_{i, j} = ν_{i, j} · q^ν` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelThetaScalar_serreTateMonomial [Fintype I] [Fintype J] (ν : Matrix I J ℕ) :
    pelThetaScalar (serreTateMonomial R ν) =
      Matrix.of fun i j ↦ (ν i j : MvPowerSeries (I × J) R) * serreTateMonomial R ν :=
  Matrix.ext fun i j ↦ katzTheta_deriv_serreTateMonomial (i, j) ν
/-- Identity preservation `1_U ⊗ 1_K = 1_{U × K}` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelKroneckerId_one {K A : Type*} [DecidableEq U] [DecidableEq K] [Zero A] [One A] :
    pelKroneckerId K (1 : Matrix U U A) = 1 := Matrix.ext fun ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ ↦ by
  by_cases hk : k₁ = k₂
  · subst hk
    simp [pelKroneckerId, Matrix.one_apply]
  · simp [pelKroneckerId, hk]
/-- Multiplicativity `(F * G) ⊗ 1_K = (F ⊗ 1_K) * (G ⊗ 1_K)` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelKroneckerId_mul {K A : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    [NonUnitalNonAssocSemiring A] (F : Matrix U V A) (G : Matrix V W A) :
    pelKroneckerId K (F * G) = pelKroneckerId K F * pelKroneckerId K G := by
  refine Matrix.ext fun ⟨u, k₁⟩ ⟨w, k₂⟩ ↦ ?_
  simp only [pelKroneckerId, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  split_ifs with hk
  · subst hk
    refine Finset.sum_congr rfl fun v _hv ↦ ?_
    rw [ Finset.sum_eq_single k₁ ]
    · simp
    · exact fun k _hk hk1 ↦ by simp [Ne.symm hk1]
    · exact fun hk1 ↦ absurd (Finset.mem_univ k₁) hk1
  · refine (Finset.sum_eq_zero fun v _hv ↦ Finset.sum_eq_zero fun k _hk' ↦ ?_).symm
    by_cases hk1 : k₁ = k
    · subst hk1
      simp [hk]
    · simp [hk1]
/-- **Kronecker-Block Matrix Leibniz Rule** (EHLS 2020, Sec. 2.6):
`Θ(F * G) = Θ(F) * (G ⊗ 1_J) + (F ⊗ 1_I) * Θ(G)` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelThetaMatrix_mul [Fintype V] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Matrix U V (MvPowerSeries (I × J) R)) (G : Matrix V W (MvPowerSeries (I × J) R)) :
    pelThetaMatrix (F * G) =
      pelThetaMatrix F * pelKroneckerId J G + pelKroneckerId I F * pelThetaMatrix G := by
  refine Matrix.ext fun ⟨u, i⟩ ⟨w, j⟩ ↦ ?_
  simp only [pelThetaMatrix, pelKroneckerId, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [ add_comm ]
  congr 1
  · refine Finset.sum_congr rfl fun v _hv ↦ ?_
    rw [ Finset.sum_eq_single j ]
    · simp [mul_comm]
    · exact fun j' _hj' hne ↦ by simp [hne]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · refine Finset.sum_congr rfl fun v _hv ↦ ?_
    rw [ Finset.sum_eq_single i ]
    · simp
    · exact fun i' _hi' hne ↦ by simp [Ne.symm hne]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
/-- Trace linearity `D_u(trace A) = trace(A.map (D_u))` (`\label{prop:ptm-theta-leibniz}`). -/
theorem serreTateDeriv_trace [Fintype U] (u : I × J) (A : Matrix U U (MvPowerSeries (I × J) R)) :
    serreTateDeriv u A.trace = (A.map (serreTateDeriv u)).trace := by simp [Matrix.trace, map_sum]
/-- Diagonal block-trace identity for `pelThetaMatrix` (`\label{prop:ptm-theta-leibniz}`). -/
theorem pelThetaMatrix_trace [Fintype U] (A : Matrix U U (MvPowerSeries (I × J) R)) (i : I)
    (j : J) : (∑ u : U, pelThetaMatrix A (u, i) (u, j)) = pelThetaScalar A.trace i j := by
  simp [pelThetaMatrix, pelThetaScalar, Matrix.trace, map_sum]

/-- **General Jacobi Determinant Derivative**: `D(det A) = trace(adjugate A * A.map D)`
(`\label{thm:ptm-jacobi-det}`). -/
theorem katzDerivation_det {n : Type*} [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (D : Derivation R S S) (A : Matrix n n S) :
    D A.det = Matrix.trace (A.adjugate * A.map D) := by
  have hcol : ∀ k : n,
      (A.updateCol k (fun i ↦ D (A i k))).det = ∑ i : n, A.adjugate k i * D (A i k) := by
    intro k
    have hb : (fun i : n ↦ D (A i k)) = ∑ i : n, D (A i k) • Pi.single i (1 : S) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    rw [ ← Matrix.cramer_apply, hb, map_sum, Finset.sum_apply ]
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    have hadj : Matrix.cramer A (Pi.single i 1) k = A.adjugate k i := by
      have h1 : A.adjugate.transpose i k = A.adjugate k i := rfl
      rw [ ← h1, Matrix.adjugate_transpose, Matrix.adjugate_def, Matrix.of_apply,
        Matrix.transpose_transpose ]
    rw [ (Matrix.cramer A).map_smul, Pi.smul_apply, smul_eq_mul, hadj, mul_comm ]
  have htrace : Matrix.trace (A.adjugate * A.map D) =
      ∑ k : n, (A.updateCol k (fun i ↦ D (A i k))).det :=
    (Finset.sum_congr rfl fun k _hk ↦ by
      simpa [Matrix.mul_apply, Matrix.map_apply] using hcol k).symm
  have hterm : ∀ σ : Equiv.Perm n, D (((Equiv.Perm.sign σ : ℤ) : S) * ∏ m : n, A (σ m) m) =
      ∑ k : n, ((Equiv.Perm.sign σ : ℤ) : S) *
        ((∏ m ∈ Finset.univ.erase k, A (σ m) m) * D (A (σ k) k)) := by
    intro σ
    let g : n → S := fun m ↦ A (σ m) m
    change D (((Equiv.Perm.sign σ : ℤ) : S) * ∏ m : n, g m) =
      ∑ k : n, ((Equiv.Perm.sign σ : ℤ) : S) * ((∏ m ∈ Finset.univ.erase k, g m) * D (g k))
    rw [ ← zsmul_eq_mul, map_zsmul D, ptm_deriv_finset_prod, zsmul_eq_mul, Finset.mul_sum ]
  rw [ htrace, Matrix.det_apply', map_sum, Finset.sum_congr rfl (fun σ _hσ ↦ hterm σ),
    Finset.sum_comm ]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  rw [ Matrix.det_apply' ]
  refine Finset.sum_congr rfl fun σ _hσ ↦ ?_
  congr 1
  let B : Matrix n n S := A.updateCol k (fun i ↦ D (A i k))
  let hB : n → S := fun m ↦ B (σ m) m
  change ((∏ m ∈ Finset.univ.erase k, A (σ m) m) * D (A (σ k) k)) = ∏ m : n, hB m
  rw [ ← Finset.mul_prod_erase Finset.univ hB (Finset.mem_univ k) ]
  have hhead : hB k = D (A (σ k) k) := Matrix.updateCol_self
  rw [ hhead, mul_comm ]
  exact congrArg (D (A (σ k) k) * ·)
    (Finset.prod_congr rfl fun m hm ↦ (Matrix.updateCol_ne (Finset.ne_of_mem_erase hm)).symm)
/-- **Jacobi-Katz Determinant Derivative**: `D_u(det A) = trace(adjugate A * A.map (D_u))`
(`\label{thm:ptm-jacobi-det}`). -/
theorem serreTateDeriv_det {n : Type*} [Fintype n] [DecidableEq n]
    (u : I × J) (A : Matrix n n (MvPowerSeries (I × J) R)) :
    serreTateDeriv u A.det = Matrix.trace (A.adjugate * A.map (serreTateDeriv u)) :=
  katzDerivation_det (serreTateDeriv u) A

/-- **Cayley-Capelli / Katz Determinant Differential Operator** `det(Θ)` on square `n × n` PEL loci
(Katz 1978, Sec. 2.4, and EHLS 2020, Sec. 2.6, `\label{def:ptm-det-theta}`). -/
noncomputable def pelDetTheta {n : Type*} [Fintype n] [DecidableEq n]
    (f : MvPowerSeries (n × n) R) : MvPowerSeries (n × n) R :=
  ∑ σ : Equiv.Perm n,
    Equiv.Perm.sign σ • (Finset.univ.toList.foldr (fun i acc ↦ serreTateDeriv (i, σ i) acc) f)

/-- Permutation invariance of the `foldr` chain (`\label{thm:ptm-cayley-capelli}`). -/
theorem pelDetTheta_foldr_perm {n : Type*} (g : n → n × n) {l₁ l₂ : List n} (hp : l₁.Perm l₂)
    (f : MvPowerSeries (n × n) R) :
    l₁.foldr (fun i acc ↦ serreTateDeriv (g i) acc) f =
      l₂.foldr (fun i acc ↦ serreTateDeriv (g i) acc) f := by
  have hlcomm :
      LeftCommutative (fun i (acc : MvPowerSeries (n × n) R) ↦ serreTateDeriv (g i) acc) :=
    ⟨fun i j h ↦ katzTheta_comm (g i) (g j) h⟩
  exact @List.Perm.foldr_eq _ _ _ l₁ l₂ hlcomm hp f
private theorem ptm_foldr_deriv_linear {α : Type*} (g : α → I × J) (l : List α) :
    (∀ f₁ f₂ : MvPowerSeries (I × J) R,
        l.foldr (fun a acc ↦ serreTateDeriv (g a) acc) (f₁ + f₂) =
          l.foldr (fun a acc ↦ serreTateDeriv (g a) acc) f₁ +
            l.foldr (fun a acc ↦ serreTateDeriv (g a) acc) f₂) ∧
      (∀ (r : R) (f : MvPowerSeries (I × J) R),
        l.foldr (fun a acc ↦ serreTateDeriv (g a) acc) (r • f) =
          r • l.foldr (fun a acc ↦ serreTateDeriv (g a) acc) f) ∧
      (∀ (u : I × J) (f : MvPowerSeries (I × J) R),
        serreTateDeriv u (l.foldr (fun a acc ↦ serreTateDeriv (g a) acc) f) =
          l.foldr (fun a acc ↦ serreTateDeriv (g a) acc) (serreTateDeriv u f)) := by
  induction l with
  | nil => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | cons a tail ih =>
    refine ⟨fun f₁ f₂ ↦ by simp [ih.1], fun r f ↦ ?_, fun u f ↦ ?_⟩
    · rw [ List.foldr_cons, List.foldr_cons, ih.2.1, (serreTateDeriv (g a)).map_smul ]
    · simp only [List.foldr_cons, katzTheta_comm u (g a), ih.2.2]
private theorem ptm_pelDetTheta_zero {n : Type*} [Fintype n] [DecidableEq n] :
    pelDetTheta (0 : MvPowerSeries (n × n) R) = 0 := by
  have hz : ∀ (g : n → n × n) (l : List n),
      l.foldr (fun i acc ↦ serreTateDeriv (g i) acc) (0 : MvPowerSeries (n × n) R) = 0 := by
    intro g l
    induction l with
    | nil => rfl
    | cons _ tail ih => simp [ih]
  simp [pelDetTheta, hz]
/-- Additivity of `pelDetTheta` (`\label{thm:ptm-cayley-capelli}`). -/
theorem pelDetTheta_add {n : Type*} [Fintype n] [DecidableEq n]
    (f g : MvPowerSeries (n × n) R) : pelDetTheta (f + g) = pelDetTheta f + pelDetTheta g := by
  simp only [pelDetTheta, (ptm_foldr_deriv_linear _ _).1, smul_add, Finset.sum_add_distrib]
/-- `R`-scalar linearity of `pelDetTheta` (`\label{thm:ptm-cayley-capelli}`). -/
theorem pelDetTheta_smul {n : Type*} [Fintype n] [DecidableEq n]
    (r : R) (f : MvPowerSeries (n × n) R) : pelDetTheta (r • f) = r • pelDetTheta f := by
  simp only [pelDetTheta, (ptm_foldr_deriv_linear _ _).2.1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _hσ ↦ ?_
  rw [ Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, smul_eq_C_mul, smul_eq_C_mul ]
  ring
/-- Commutativity `D_u(det(Θ) f) = det(Θ)(D_u f)` (`\label{thm:ptm-cayley-capelli}`). -/
theorem pelDetTheta_comm_serreTateDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (u : n × n) (f : MvPowerSeries (n × n) R) :
    serreTateDeriv u (pelDetTheta f) = pelDetTheta (serreTateDeriv u f) := by
  unfold pelDetTheta
  rw [ map_sum ]
  refine Finset.sum_congr rfl fun σ _hσ ↦ ?_
  rw [ Units.smul_def, Units.smul_def, map_zsmul, (ptm_foldr_deriv_linear _ _).2.2 ]
private theorem ptm_foldr_deriv_monomial {n : Type*} [Fintype n]
    (σ : Equiv.Perm n) (l : List n) (ν : Matrix n n ℕ) :
    l.foldr (fun i acc ↦ serreTateDeriv (i, σ i) acc) (serreTateMonomial R ν) =
      ((l.map fun i ↦ (ν i (σ i) : R)).prod) • serreTateMonomial R ν := by
  induction l with
  | nil => simp
  | cons i tail ih =>
    rw [ List.foldr_cons, ih, (serreTateDeriv (i, σ i)).map_smul,
      katzTheta_deriv_serreTateMonomial, List.map_cons, List.prod_cons,
      smul_eq_C_mul, smul_eq_C_mul, map_mul, map_natCast ]
    ring
/-- **Arbitrary-Rank `n × n` Cayley-Capelli Eigenvalue Theorem**: `det(Θ)(q^ν) = det(ν) · q^ν`
(`\label{thm:ptm-cayley-capelli}`). -/
theorem pelDetTheta_serreTateMonomial {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Matrix n n ℕ) : pelDetTheta (serreTateMonomial R ν) =
      (((ν.map (Nat.cast : ℕ → ℤ)).det : ℤ) : MvPowerSeries (n × n) R) *
        serreTateMonomial R ν := by
  unfold pelDetTheta
  have hprod : ∀ σ : Equiv.Perm n,
      (Finset.univ.toList.map fun i ↦ (ν i (σ i) : R)).prod = ∏ i : n, (ν i (σ i) : R) :=
    fun σ ↦ Finset.prod_map_toList Finset.univ (fun i ↦ (ν i (σ i) : R))
  simp_rw [ ptm_foldr_deriv_monomial, hprod, smul_eq_C_mul ]
  rw [ ← Matrix.det_transpose (ν.map (Nat.cast : ℕ → ℤ)), Matrix.det_apply', Int.cast_sum,
    Finset.sum_mul ]
  refine Finset.sum_congr rfl fun σ _hσ ↦ ?_
  rw [ Units.smul_def, zsmul_eq_mul ]
  push_cast
  have hcast : C (∏ i : n, (ν i (σ i) : R)) = ∏ i : n, (ν i (σ i) : MvPowerSeries (n × n) R) := by
    rw [ map_prod ]
    simp
  rw [ hcast ]
  simp only [Matrix.transpose_apply, Matrix.map_apply, Int.cast_natCast, mul_assoc]
/-- Genus-2 (`Fin 2`) formula `det(Θ)(f) = D_{(0, 0)} D_{(1, 1)} f - D_{(0, 1)} D_{(1, 0)} f`
(`\label{thm:ptm-cayley-capelli}`). -/
theorem pelDetTheta_fin_two_eq (f : MvPowerSeries (Fin 2 × Fin 2) R) :
    pelDetTheta f = serreTateDeriv (0, 0) (serreTateDeriv (1, 1) f) -
      serreTateDeriv (0, 1) (serreTateDeriv (1, 0) f) := by
  have hperm : (Finset.univ : Finset (Fin 2)).toList.Perm [0, 1] := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun i ↦ ?_
    fin_cases i
    · simp
    · simp
  unfold pelDetTheta
  have hrew : ∀ σ : Equiv.Perm (Fin 2),
      (Finset.univ : Finset (Fin 2)).toList.foldr (fun i acc ↦ serreTateDeriv (i, σ i) acc) f =
        ([0, 1] : List (Fin 2)).foldr (fun i acc ↦ serreTateDeriv (i, σ i) acc) f :=
    fun σ ↦ pelDetTheta_foldr_perm (fun i ↦ (i, σ i)) hperm f
  simp_rw [ hrew ]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [ huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    Equiv.Perm.sign_one, one_smul, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Units.neg_smul, one_smul ]
  simp [sub_eq_add_neg]
private theorem ptm_algHom_intertwine_deriv {σ τ : Type*} [Finite σ]
    (Φ : MvPowerSeries σ R →ₐ[R] MvPowerSeries τ R)
    (D₁ : Derivation R (MvPowerSeries τ R) (MvPowerSeries τ R))
    (D₂ : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R))
    (hΦ : ∀ (k : ℕ) (g : MvPowerSeries σ R),
      (∀ m : σ →₀ ℕ, m.degree < k → coeff m g = 0) → ∀ d : τ →₀ ℕ, d.degree < k → coeff d (Φ g) = 0)
    (hD₁ : ∀ (k : ℕ) (g : MvPowerSeries τ R), (∀ m : τ →₀ ℕ, m.degree < k + 1 → coeff m g = 0) →
      ∀ d : τ →₀ ℕ, d.degree < k → coeff d (D₁ g) = 0)
    (hD₂ : ∀ (k : ℕ) (g : MvPowerSeries σ R), (∀ m : σ →₀ ℕ, m.degree < k + 1 → coeff m g = 0) →
      ∀ d : σ →₀ ℕ, d.degree < k → coeff d (D₂ g) = 0)
    (hX : ∀ v : σ, D₁ (Φ (X v)) = Φ (D₂ (X v))) (f : MvPowerSeries σ R) :
    D₁ (Φ f) = Φ (D₂ f) := by
  classical
  have hpoly : ∀ P : MvPolynomial σ R,
      D₁ (Φ (P : MvPowerSeries σ R)) = Φ (D₂ (P : MvPowerSeries σ R)) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have hc : ((MvPolynomial.C a : MvPolynomial σ R) : MvPowerSeries σ R) =
          algebraMap R (MvPowerSeries σ R) a := MvPolynomial.coe_C a
      rw [ hc, Φ.commutes, D₁.map_algebraMap, D₂.map_algebraMap, map_zero ]
    | add P Q hP hQ =>
      push_cast
      rw [ map_add, map_add, hP, hQ, map_add, map_add ]
    | mul_X P v hP =>
      have hcoe : ((P * MvPolynomial.X v : MvPolynomial σ R) : MvPowerSeries σ R) =
          (P : MvPowerSeries σ R) * X v := by
        push_cast
        rfl
      rw [ hcoe, map_mul, D₁.leibniz, D₂.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, hP, hX v ]
  ext d
  let k : ℕ := d.degree + 2
  let P : MvPolynomial σ R := truncTotal k f
  let g : MvPowerSeries σ R := f - P
  have hf : f = (P : MvPowerSeries σ R) + g := by simp [g]
  have hg : ∀ m : σ →₀ ℕ, m.degree < k → coeff m g = 0 := fun m hm ↦ by
    simp [g, P, coeff_truncTotal f hm]
  have hLHS : coeff d (D₁ (Φ g)) = 0 :=
    hD₁ (d.degree + 1) (Φ g) (hΦ k g hg) d (Nat.lt_succ_self _)
  have hRHS : coeff d (Φ (D₂ g)) = 0 :=
    hΦ (d.degree + 1) (D₂ g) (hD₂ (d.degree + 1) g hg) d (Nat.lt_succ_self _)
  rw [ hf, map_add, map_add, map_add, map_add, map_add, map_add, hLHS, hRHS, add_zero, add_zero,
    hpoly P ]
private theorem ptm_serreTateDeriv_deg_bound (u : I × J) (k : ℕ) (g : MvPowerSeries (I × J) R)
    (hg : ∀ m : (I × J) →₀ ℕ, m.degree < k + 1 → coeff m g = 0)
    (d : (I × J) →₀ ℕ) (hd : d.degree < k) : coeff d (serreTateDeriv u g) = 0 := by
  have hd1 : (d + Finsupp.single u 1).degree < k + 1 := by
    have hdeg : (d + Finsupp.single u 1).degree = d.degree + 1 := by
      rw [ map_add, Finsupp.degree_single ]
    omega
  rw [ katzTheta_coeff_serreTateDeriv, hg _ hd1, hg _ (by omega), zero_mul, zero_mul, add_zero ]

end KatzOperators

/-! ### Section 2: Polarization & Transpose Symmetry on Siegel vs. Unitary PEL Loci -/

section PolarizationSymmetry

variable {I J n R K : Type*} [CommRing R]

/-- Rectangular coordinate-swap homomorphism (`\label{def:ptm-siegel-transpose}`). -/
noncomputable def pelSwapMap : MvPowerSeries (I × J) R →ₐ[R] MvPowerSeries (J × I) R :=
  (renameEquiv R (Equiv.prodComm I J)).toAlgHom
/-- Square coordinate-transpose homomorphism `τ` (`\label{def:ptm-siegel-transpose}`). -/
noncomputable def pelTransposeMap : MvPowerSeries (n × n) R →ₐ[R] MvPowerSeries (n × n) R :=
  pelSwapMap
/-- Siegel polarization symmetry predicate `τ(f) = f` (`\label{def:ptm-siegel-transpose}`). -/
def IsSiegelSymmetric (f : MvPowerSeries (n × n) R) : Prop := pelTransposeMap f = f
private theorem ptm_pelSwapMap_swap (f : MvPowerSeries (I × J) R) :
    pelSwapMap (pelSwapMap f) = f := by simp [pelSwapMap]

/-- Involutivity `τ(τ(f)) = f` (`\label{thm:ptm-siegel-intertwining}`). -/
theorem pelTransposeMap_involutive :
    Function.Involutive (pelTransposeMap : MvPowerSeries (n × n) R → MvPowerSeries (n × n) R) :=
  ptm_pelSwapMap_swap
private theorem ptm_pelSwapMap_monomial [Fintype I] [Fintype J] (ν : Matrix I J ℕ) :
    pelSwapMap (serreTateMonomial R ν) = serreTateMonomial R ν.transpose := by
  rw [ pelQExp_serreTateMonomial_eq, pelQExp_serreTateMonomial_eq, map_prod ]
  exact Fintype.prod_equiv (Equiv.prodComm I J) _ _ fun _u ↦ by simp [pelSwapMap]
/-- Action `τ(q^ν) = q^(νᵀ)` (`\label{thm:ptm-siegel-intertwining}`). -/
theorem pelTransposeMap_serreTateMonomial [Fintype n] (ν : Matrix n n ℕ) :
    pelTransposeMap (serreTateMonomial R ν) = serreTateMonomial R ν.transpose :=
  ptm_pelSwapMap_monomial ν
/-- Symmetric exponents yield Siegel-symmetric `q^ν` (`\label{thm:ptm-siegel-intertwining}`). -/
theorem isSiegelSymmetric_serreTateMonomial_of_isSymm [Fintype n] {ν : Matrix n n ℕ}
    (hν : ν.IsSymm) : IsSiegelSymmetric (serreTateMonomial R ν) := by
  unfold IsSiegelSymmetric
  rw [ pelTransposeMap_serreTateMonomial, hν.eq ]
/-- Symmetrized `q^(ν + νᵀ)` is Siegel-symmetric (`\label{thm:ptm-siegel-intertwining}`). -/
theorem isSiegelSymmetric_serreTateMonomial_add_transpose [Fintype n] (ν : Matrix n n ℕ) :
    IsSiegelSymmetric (serreTateMonomial R (ν + ν.transpose)) := by
  apply isSiegelSymmetric_serreTateMonomial_of_isSymm
  rw [ Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm ]
/-- Coordinate-swap intertwining of `D_{i, j}` (`\label{thm:ptm-siegel-intertwining}`). -/
theorem serreTateDeriv_pelSwapMap (i : I) (j : J) (f : MvPowerSeries (I × J) R) :
    serreTateDeriv (j, i) (pelSwapMap f) = pelSwapMap (serreTateDeriv (i, j) f) := by
  classical
  ext d
  let e : (J × I) ≃ (I × J) := Equiv.prodComm J I
  have hcoeff : ∀ (g : MvPowerSeries (I × J) R) (m : (J × I) →₀ ℕ),
      coeff m (pelSwapMap g) = coeff (Finsupp.embDomain e.toEmbedding m) g := by
    intro g m
    have hcomp : ⇑(Equiv.prodComm I J).toEmbedding ∘ ⇑e.toEmbedding = id := rfl
    have hm : Finsupp.embDomain (Equiv.prodComm I J).toEmbedding
        (Finsupp.embDomain e.toEmbedding m) = m := by
      rw [ Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
        ← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id ]
    simpa [pelSwapMap, hm] using
      coeff_embDomain_rename (Equiv.prodComm I J).toEmbedding g (Finsupp.embDomain e.toEmbedding m)
  rw [ katzTheta_coeff_serreTateDeriv, hcoeff, hcoeff, hcoeff, katzTheta_coeff_serreTateDeriv ]
  have hemb_add : Finsupp.embDomain e.toEmbedding (d + Finsupp.single (j, i) 1) =
      Finsupp.embDomain e.toEmbedding d + Finsupp.single (i, j) 1 := by
    rw [ Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single ]
    rfl
  have hemb_apply : (Finsupp.embDomain e.toEmbedding d) (i, j) = d (j, i) := by
    simpa [e] using Finsupp.embDomain_apply_self e.toEmbedding d (j, i)
  rw [ hemb_add, hemb_apply ]
/-- Transpose intertwining of `D_{i, j}` (`\label{thm:ptm-siegel-intertwining}`). -/
theorem serreTateDeriv_pelTransposeMap (i j : n) (f : MvPowerSeries (n × n) R) :
    serreTateDeriv (i, j) (pelTransposeMap f) = pelTransposeMap (serreTateDeriv (j, i) f) :=
  serreTateDeriv_pelSwapMap j i f
/-- Matrix transpose intertwining of `Θ` (`\label{thm:ptm-siegel-intertwining}`). -/
theorem pelThetaScalar_pelTransposeMap (f : MvPowerSeries (n × n) R) :
    pelThetaScalar (pelTransposeMap f) = (pelThetaScalar f).transpose.map pelTransposeMap :=
  Matrix.ext fun i j ↦ serreTateDeriv_pelTransposeMap i j f
private theorem ptm_pelTransposeMap_foldr_deriv (σ : Equiv.Perm n) (l : List n)
    (f : MvPowerSeries (n × n) R) :
    pelTransposeMap (l.foldr (fun i acc ↦ serreTateDeriv (i, σ i) acc) f) =
      (l.map σ).foldr (fun j acc ↦ serreTateDeriv (j, σ⁻¹ j) acc) (pelTransposeMap f) := by
  induction l with
  | nil => rfl
  | cons i tail ih =>
    have hinv : (σ⁻¹ : Equiv.Perm n) (σ i) = i := by rw [ Equiv.Perm.inv_def, σ.symm_apply_apply ]
    rw [ List.foldr_cons, List.map_cons, List.foldr_cons, ← serreTateDeriv_pelTransposeMap, ih,
      hinv ]
/-- **Siegel Symmetry Preservation**: `pelDetTheta` preserves `IsSiegelSymmetric`
(`\label{thm:ptm-siegel-intertwining}`). -/
theorem isSiegelSymmetric_pelDetTheta [Fintype n] [DecidableEq n]
    {f : MvPowerSeries (n × n) R} (hf : IsSiegelSymmetric f) :
    IsSiegelSymmetric (pelDetTheta f) := by
  unfold IsSiegelSymmetric at hf ⊢
  unfold pelDetTheta
  rw [ map_sum ]
  have hstep : ∀ σ : Equiv.Perm n, pelTransposeMap (Equiv.Perm.sign σ •
        Finset.univ.toList.foldr (fun i acc ↦ serreTateDeriv (i, σ i) acc) f) =
      Equiv.Perm.sign σ⁻¹ •
        Finset.univ.toList.foldr (fun j acc ↦ serreTateDeriv (j, σ⁻¹ j) acc) f := by
    intro σ
    have hperm : (Finset.univ.toList.map σ).Perm Finset.univ.toList := by
      refine (List.perm_ext_iff_of_nodup
        ((Finset.nodup_toList _).map σ.injective) (Finset.nodup_toList _)).mpr fun j ↦ ?_
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ⁻¹ j, σ.apply_symm_apply j⟩
    rw [ Units.smul_def, Units.smul_def, map_zsmul, ptm_pelTransposeMap_foldr_deriv, hf,
      pelDetTheta_foldr_perm (fun j ↦ (j, σ⁻¹ j)) hperm f, Equiv.Perm.sign_inv ]
  simp_rw [ hstep ]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm n)) fun τ ↦
    Equiv.Perm.sign τ • Finset.univ.toList.foldr (fun j acc ↦ serreTateDeriv (j, τ j) acc) f

/-- Integral Siegel derivation `D^S_{i, j}` (`\label{def:ptm-siegel-deriv}`). -/
noncomputable def siegelDoubleDeriv (i j : n) :
    Derivation R (MvPowerSeries (n × n) R) (MvPowerSeries (n × n) R) :=
  serreTateDeriv (i, j) + serreTateDeriv (j, i)
/-- Half-normalized Siegel derivation over `[Algebra ℚ K]` (`\label{def:ptm-siegel-deriv}`). -/
noncomputable def siegelSymDeriv [CommRing K] [Algebra ℚ K] (i j : n) :
    Derivation K (MvPowerSeries (n × n) K) (MvPowerSeries (n × n) K) :=
  algebraMap ℚ K (2⁻¹ : ℚ) • siegelDoubleDeriv i j
/-- Upper-triangular coordinate folding (`\label{def:ptm-siegel-deriv}`). -/
def siegelUpperProj [LinearOrder n] (u : n × n) : n × n := if u.1 ≤ u.2 then u else u.swap
/-- Restriction homomorphism onto the symmetric Siegel locus (`\label{def:ptm-siegel-deriv}`). -/
noncomputable def siegelUpperRestrict [Fintype n] [LinearOrder n] :
    MvPowerSeries (n × n) R →ₐ[R] MvPowerSeries (n × n) R := rename siegelUpperProj

/-- Symmetry of `siegelDoubleDeriv` (`\label{thm:ptm-siegel-sym-deriv}`). -/
theorem siegelDoubleDeriv_symm (i j : n) :
    siegelDoubleDeriv (R := R) i j = siegelDoubleDeriv j i := add_comm _ _
/-- Pairwise commutativity of `siegelDoubleDeriv` (`\label{thm:ptm-siegel-sym-deriv}`). -/
theorem siegelDoubleDeriv_comm (i j k l : n) (f : MvPowerSeries (n × n) R) :
    siegelDoubleDeriv i j (siegelDoubleDeriv k l f) =
      siegelDoubleDeriv k l (siegelDoubleDeriv i j f) := by
  simp only [siegelDoubleDeriv, add_apply, map_add]
  rw [ katzTheta_comm (i, j) (k, l), katzTheta_comm (i, j) (l, k),
    katzTheta_comm (j, i) (k, l), katzTheta_comm (j, i) (l, k) ]
  abel
/-- `siegelDoubleDeriv` preserves `IsSiegelSymmetric` (`\label{thm:ptm-siegel-sym-deriv}`). -/
theorem isSiegelSymmetric_siegelDoubleDeriv (i j : n) {f : MvPowerSeries (n × n) R}
    (hf : IsSiegelSymmetric f) : IsSiegelSymmetric (siegelDoubleDeriv i j f) := by
  unfold IsSiegelSymmetric at hf ⊢
  rw [ siegelDoubleDeriv, add_apply, map_add, ← serreTateDeriv_pelTransposeMap,
    ← serreTateDeriv_pelTransposeMap, hf, add_comm ]
/-- Action of `siegelDoubleDeriv` on `q^(ν + νᵀ)` (`\label{thm:ptm-siegel-sym-deriv}`). -/
theorem siegelDoubleDeriv_serreTateMonomial_add_transpose [Fintype n]
    (i j : n) (ν : Matrix n n ℕ) :
    siegelDoubleDeriv i j (serreTateMonomial R (ν + ν.transpose)) =
      (2 * ((ν i j + ν j i : ℕ) : MvPowerSeries (n × n) R)) *
        serreTateMonomial R (ν + ν.transpose) := by
  rw [ siegelDoubleDeriv, add_apply, katzTheta_deriv_serreTateMonomial,
    katzTheta_deriv_serreTateMonomial ]
  simp only [Matrix.add_apply, Matrix.transpose_apply]
  push_cast
  ring
/-- Diagonal identity `siegelSymDeriv i i = D_{i, i}` (`\label{thm:ptm-siegel-sym-deriv}`). -/
@[scoped simp] theorem siegelSymDeriv_self [CommRing K] [Algebra ℚ K] (i : n) :
    siegelSymDeriv (K := K) i i = serreTateDeriv (i, i) := by
  ext f
  have hdouble : siegelDoubleDeriv (R := K) i i = 2 • serreTateDeriv (i, i) := (two_smul _ _).symm
  change coeff _ (algebraMap ℚ K (2⁻¹ : ℚ) • (siegelDoubleDeriv i i) f) = _
  rw [ hdouble, smul_apply, ← Nat.cast_smul_eq_nsmul K 2, smul_smul,
    ← map_natCast (algebraMap ℚ K) 2, ← map_mul ]
  have hq : (2⁻¹ : ℚ) * ((2 : ℕ) : ℚ) = 1 := by norm_num
  rw [ hq, map_one, one_smul ]
/-- Action of `siegelSymDeriv` on `q^(ν + νᵀ)` (`\label{thm:ptm-siegel-sym-deriv}`). -/
theorem siegelSymDeriv_serreTateMonomial_add_transpose [Fintype n] [CommRing K] [Algebra ℚ K]
    (i j : n) (ν : Matrix n n ℕ) :
    siegelSymDeriv i j (serreTateMonomial K (ν + ν.transpose)) =
      (((ν i j + ν j i : ℕ) : MvPowerSeries (n × n) K)) *
        serreTateMonomial K (ν + ν.transpose) := by
  change algebraMap ℚ K (2⁻¹ : ℚ) •
      siegelDoubleDeriv i j (serreTateMonomial K (ν + ν.transpose)) = _
  rw [ siegelDoubleDeriv_serreTateMonomial_add_transpose ]
  have htwo : (2 : MvPowerSeries (n × n) K) = C (algebraMap ℚ K 2) := by rw [ map_ofNat, map_ofNat ]
  rw [ smul_eq_C_mul, htwo, ← mul_assoc, ← mul_assoc, ← map_mul C, ← map_mul (algebraMap ℚ K) ]
  have hq : (2⁻¹ : ℚ) * 2 = 1 := by norm_num
  rw [ hq, map_one, map_one, one_mul ]
/-- Transpose invariance of `siegelUpperRestrict` (`\label{thm:ptm-siegel-sym-deriv}`). -/
theorem siegelUpperRestrict_pelTransposeMap [Fintype n] [LinearOrder n]
    (f : MvPowerSeries (n × n) R) :
    siegelUpperRestrict (pelTransposeMap f) = siegelUpperRestrict f := by
  have hcomp : ∀ u : n × n, siegelUpperProj (Equiv.prodComm n n u) = siegelUpperProj u := by
    rintro ⟨i, j⟩
    change (if j ≤ i then (j, i) else (i, j)) = if i ≤ j then (i, j) else (j, i)
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ ite_eq_right (not_le.mpr hij), ite_eq_left hij.le ]
    · simp
    · rw [ ite_eq_left hji.le, ite_eq_right (not_le.mpr hji) ]
  have hfn : siegelUpperProj ∘ ⇑(Equiv.prodComm n n) = siegelUpperProj := funext hcomp
  ext d
  change coeff d (rename siegelUpperProj (rename (Equiv.prodComm n n) f)) =
    coeff d (rename siegelUpperProj f)
  rw [ rename_rename ]
  simp_rw [ hfn ]
private theorem ptm_coeff_rename_zero_of_lt [Finite n] (φ : n × n → n × n) (k : ℕ)
    (g : MvPowerSeries (n × n) R) (hg : ∀ m : (n × n) →₀ ℕ, m.degree < k → coeff m g = 0)
    (d : (n × n) →₀ ℕ) (hd : d.degree < k) : coeff d (rename φ g) = 0 := by
  rw [ coeff_rename ]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hymap : Finsupp.mapDomain φ y = d := by simpa using hy
  have hydeg : y.degree = d.degree := by
    have hsum := Finsupp.sum_mapDomain_index (f := φ) (s := y) (h := fun (_ : n × n) (m : ℕ) ↦ m)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [ hymap ] at hsum
    exact hsum.symm
  exact hg y (hydeg ▸ hd)
private theorem ptm_upperRestrict_X [Fintype n] [LinearOrder n] {i j : n} (hij : i ≤ j)
    (v : n × n) : serreTateDeriv (i, j) (siegelUpperRestrict (X v : MvPowerSeries (n × n) R)) =
      siegelUpperRestrict ((if i = j then serreTateDeriv (i, i) else siegelDoubleDeriv i j)
        (X v : MvPowerSeries (n × n) R)) := by
  have hrX : ∀ w : n × n,
      siegelUpperRestrict (X w : MvPowerSeries (n × n) R) = X (siegelUpperProj w) :=
    rename_X siegelUpperProj
  have hDX : ∀ u w : n × n,
      serreTateDeriv u (X w : MvPowerSeries (n × n) R) = if w = u then 1 + X u else 0 := by
    intro u w
    change ((1 : MvPowerSeries (n × n) R) + X u) * pderiv u _ = _
    split_ifs with hwu
    · subst hwu
      simp
    · rw [ pderiv_X_of_ne hwu, mul_zero ]
  have hij_proj : siegelUpperProj (i, j) = (i, j) := ite_eq_left hij
  have hvp_ne : ∀ {x y : n}, v ≠ (x, y) → v ≠ (y, x) → siegelUpperProj v ≠ (x, y) := by
    intro x y h1 h2
    rcases v with ⟨a, b⟩
    simp only [siegelUpperProj]
    split_ifs
    · exact h1
    · exact fun hs ↦ h2 (Prod.ext (Prod.mk.inj hs).2 (Prod.mk.inj hs).1)
  split_ifs with heq
  · subst heq
    rw [ hrX v, hDX (i, i) v, hDX (i, i) (siegelUpperProj v) ]
    by_cases hvi : v = (i, i)
    · subst hvi
      rw [ hij_proj, ite_eq_left rfl, map_add, map_one, hrX (i, i), hij_proj ]
    · rw [ ite_eq_right hvi, ite_eq_right (hvp_ne hvi hvi), map_zero ]
  · have hji_proj : siegelUpperProj (j, i) = (i, j) :=
      ite_eq_right (not_le.mpr (lt_of_le_of_ne hij heq))
    have hne_ij : (i, j) ≠ (j, i) := fun h ↦ heq (Prod.mk.inj h).1
    rw [ siegelDoubleDeriv, add_apply, hrX v, hDX (i, j) v, hDX (j, i) v,
      hDX (i, j) (siegelUpperProj v) ]
    by_cases hv1 : v = (i, j)
    · subst hv1
      rw [ ite_eq_left rfl, ite_eq_right hne_ij, add_zero, hij_proj, ite_eq_left rfl,
        map_add, map_one, hrX (i, j), hij_proj ]
    · by_cases hv2 : v = (j, i)
      · subst hv2
        rw [ ite_eq_right hne_ij.symm, ite_eq_left rfl, zero_add, hji_proj, ite_eq_left rfl,
          map_add, map_one, hrX (j, i), hji_proj ]
      · rw [ ite_eq_right hv1, ite_eq_right hv2, ite_eq_right (hvp_ne hv1 hv2), add_zero, map_zero ]
private theorem ptm_upperRestrict_deriv [Fintype n] [LinearOrder n] {i j : n} (hij : i ≤ j)
    (f : MvPowerSeries (n × n) R) : serreTateDeriv (i, j) (siegelUpperRestrict f) =
      siegelUpperRestrict ((if i = j then serreTateDeriv (i, i) else siegelDoubleDeriv i j) f) := by
  refine ptm_algHom_intertwine_deriv siegelUpperRestrict (serreTateDeriv (i, j))
    (if i = j then serreTateDeriv (i, i) else siegelDoubleDeriv i j)
    (ptm_coeff_rename_zero_of_lt siegelUpperProj) (ptm_serreTateDeriv_deg_bound (i, j)) ?_
    (ptm_upperRestrict_X hij) f
  intro k g hg d hd
  split_ifs
  · exact ptm_serreTateDeriv_deg_bound (i, i) k g hg d hd
  · rw [ siegelDoubleDeriv, add_apply, map_add, ptm_serreTateDeriv_deg_bound (i, j) k g hg d hd,
      ptm_serreTateDeriv_deg_bound (j, i) k g hg d hd, add_zero ]
/-- **Maass-Shimura Off-Diagonal Upper-Triangular Restriction Identity** (`i < j`)
(`\label{thm:ptm-siegel-sym-deriv}`). -/
theorem serreTateDeriv_siegelUpperRestrict_of_lt [Fintype n] [LinearOrder n] {i j : n} (hij : i < j)
    (f : MvPowerSeries (n × n) R) : serreTateDeriv (i, j) (siegelUpperRestrict f) =
      siegelUpperRestrict (siegelDoubleDeriv i j f) := by
  rw [ ptm_upperRestrict_deriv hij.le f, ite_eq_right hij.ne ]
/-- **Diagonal Upper-Triangular Restriction Identity** (`\label{thm:ptm-siegel-sym-deriv}`). -/
theorem serreTateDeriv_siegelUpperRestrict_diag [Fintype n] [LinearOrder n] (i : n)
    (f : MvPowerSeries (n × n) R) : serreTateDeriv (i, i) (siegelUpperRestrict f) =
      siegelUpperRestrict (serreTateDeriv (i, i) f) := by
  rw [ ptm_upperRestrict_deriv (le_refl i) f, ite_eq_left rfl ]

/-- **Rosati Conjugate-Transpose Homomorphism** `f^⋆ : R⟦I × J⟧ →+* R⟦J × I⟧`
(EHLS 2020, Sec. 2.6, `\label{def:ptm-unitary-rosati}`). -/
noncomputable def unitaryRosatiSeries [StarRing R] :
    MvPowerSeries (I × J) R →+* MvPowerSeries (J × I) R :=
  (map (starRingEnd R)).comp pelSwapMap.toRingHom

/-- Mutual involutivity `(f^⋆)^⋆ = f` (`\label{thm:ptm-unitary-rosati}`). -/
theorem unitaryRosatiSeries_involutive [StarRing R] (f : MvPowerSeries (I × J) R) :
    unitaryRosatiSeries (unitaryRosatiSeries f) = f := by
  have hcomm : map (starRingEnd R) (pelSwapMap f) = pelSwapMap (map (starRingEnd R) f) :=
    (rename_map (Equiv.prodComm I J) (starRingEnd R) f).symm
  change map (starRingEnd R) (pelSwapMap (map (starRingEnd R) (pelSwapMap f))) = f
  rw [ hcomm, ptm_pelSwapMap_swap ]
  ext d
  simp
/-- Action `(q^ν)^⋆ = q^(νᵀ)` (`\label{thm:ptm-unitary-rosati}`). -/
theorem unitaryRosatiSeries_serreTateMonomial [Fintype I] [Fintype J] [StarRing R]
    (ν : Matrix I J ℕ) :
    unitaryRosatiSeries (serreTateMonomial R ν) = serreTateMonomial R ν.transpose := by
  change map (starRingEnd R) (pelSwapMap (serreTateMonomial R ν)) = _
  rw [ ptm_pelSwapMap_monomial, pelQExp_serreTateMonomial_eq ]
  simp [map_prod]
/-- Rosati intertwining `D_{j, i}(f^⋆) = (D_{i, j} f)^⋆` (`\label{thm:ptm-unitary-rosati}`). -/
theorem serreTateDeriv_unitaryRosatiSeries [StarRing R] (i : I) (j : J)
    (f : MvPowerSeries (I × J) R) :
    serreTateDeriv (j, i) (unitaryRosatiSeries f) = unitaryRosatiSeries (serreTateDeriv (i, j) f) :=
  (katzTheta_serreTateDeriv_map (starRingEnd R) (j, i) (pelSwapMap f)).trans
    (congrArg (map (starRingEnd R)) (serreTateDeriv_pelSwapMap i j f))
/-- **Rosati Conjugate-Transpose Intertwining Theorem** (EHLS 2020, Sec. 2.6)
(`\label{thm:ptm-unitary-rosati}`). -/
theorem pelThetaScalar_unitaryRosatiSeries [StarRing R] (f : MvPowerSeries (I × J) R) :
    pelThetaScalar (unitaryRosatiSeries f) = (pelThetaScalar f).transpose.map unitaryRosatiSeries :=
  Matrix.ext fun j i ↦ serreTateDeriv_unitaryRosatiSeries i j f

end PolarizationSymmetry

/-! ### Section 3: Atkin-Swinnerton-Dyer and Katz `p`-Adic Frobenius Congruences -/

section FrobeniusCongruences

variable {I J n R : Type*} [CommRing R]

/-- Formal finite `q`-expansion `∑_{ν ∈ c} C(a ν) * q^ν` (`\label{def:ptm-qexpansion-frob}`). -/
noncomputable def pelQExpansion [Fintype I] [Fintype J] (c : Finset (Matrix I J ℕ))
    (a : Matrix I J ℕ → R) : MvPowerSeries (I × J) R := ∑ ν ∈ c, C (a ν) * serreTateMonomial R ν
/-- Frobenius substitution series `(1 + t_u)^p - 1` (`\label{def:ptm-qexpansion-frob}`). -/
noncomputable def pelVSubst (p : ℕ) (u : I × J) : MvPowerSeries (I × J) R :=
  ((1 : MvPowerSeries (I × J) R) + X u) ^ p - 1
/-- Substitutability of `pelVSubst` (`\label{def:ptm-qexpansion-frob}`). -/
theorem pelVSubst_hasSubst [Finite I] [Finite J] (p : ℕ) :
    HasSubst (pelVSubst p : I × J → MvPowerSeries (I × J) R) :=
  hasSubst_of_constantCoeff_zero fun _u ↦ by simp [pelVSubst]
/-- **Katz Frobenius `V_p`-Operator** (`\label{def:ptm-qexpansion-frob}`). -/
noncomputable def pelVOperator [Finite I] [Finite J] (p : ℕ) :
    MvPowerSeries (I × J) R →ₐ[R] MvPowerSeries (I × J) R := substAlgHom (pelVSubst_hasSubst p)
/-- `p`-depletion of `f_{c, a}` along `u` (`\label{def:ptm-qexpansion-frob}`). -/
noncomputable def pelDepleteQExpansion [Fintype I] [Fintype J] (p : ℕ) (u : I × J)
    (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) : MvPowerSeries (I × J) R :=
  pelQExpansion (c.filter fun ν ↦ ¬ p ∣ ν u.1 u.2) a
/-- Complementary `p`-divisible part of `f_{c, a}` along `u` (`\label{def:ptm-qexpansion-frob}`). -/
noncomputable def pelDivisibleQExpansion [Fintype I] [Fintype J] (p : ℕ) (u : I × J)
    (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) : MvPowerSeries (I × J) R :=
  pelQExpansion (c.filter fun ν ↦ p ∣ ν u.1 u.2) a

/-- Iterated `D_u` eigenvalue `(D_u)^[k](q^ν) = ν_u^k · q^ν` (`\label{prop:ptm-iterated-qexp}`). -/
theorem iterate_serreTateDeriv_serreTateMonomial [Fintype I] [Fintype J]
    (u : I × J) (k : ℕ) (ν : Matrix I J ℕ) :
    ((serreTateDeriv u)^[k]) (serreTateMonomial R ν) =
      ((ν u.1 u.2 ^ k : ℕ) : MvPowerSeries (I × J) R) * serreTateMonomial R ν := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hc : ((ν u.1 u.2 ^ m : ℕ) : MvPowerSeries (I × J) R) = C (ν u.1 u.2 ^ m : R) := by simp
    rw [ Function.iterate_succ_apply', ih, hc, ← smul_eq_C_mul, (serreTateDeriv u).map_smul,
      katzTheta_deriv_serreTateMonomial, smul_eq_C_mul, ← hc, pow_succ ]
    push_cast
    ring
/-- Eigenvalue `(det Θ)^[k](q^ν) = (det ν)^k · q^ν` (`\label{prop:ptm-iterated-qexp}`). -/
theorem iterate_pelDetTheta_serreTateMonomial [Fintype n] [DecidableEq n]
    (k : ℕ) (ν : Matrix n n ℕ) : (pelDetTheta^[k]) (serreTateMonomial R ν) =
      (((ν.map (Nat.cast : ℕ → ℤ)).det ^ k : ℤ) : MvPowerSeries (n × n) R) *
        serreTateMonomial R ν := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hc : (((ν.map (Nat.cast : ℕ → ℤ)).det ^ m : ℤ) : MvPowerSeries (n × n) R) =
        C (((ν.map (Nat.cast : ℕ → ℤ)).det ^ m : ℤ) : R) := by simp
    rw [ Function.iterate_succ_apply', ih, hc, ← smul_eq_C_mul, pelDetTheta_smul, smul_eq_C_mul,
      pelDetTheta_serreTateMonomial, ← hc, pow_succ ]
    push_cast
    ring
/-- Action of `(serreTateDeriv u)^[k]` on `pelQExpansion` (`\label{prop:ptm-iterated-qexp}`). -/
theorem iterate_serreTateDeriv_pelQExpansion [Fintype I] [Fintype J]
    (u : I × J) (k : ℕ) (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) :
    ((serreTateDeriv u)^[k]) (pelQExpansion c a) =
      pelQExpansion c (fun ν ↦ (ν u.1 u.2 ^ k : R) * a ν) := by
  induction k with
  | zero => simp [pelQExpansion]
  | succ m ih =>
    rw [ Function.iterate_succ_apply', ih ]
    unfold pelQExpansion
    rw [ map_sum ]
    refine Finset.sum_congr rfl fun ν _hν ↦ ?_
    dsimp only
    have hc : (ν u.1 u.2 : MvPowerSeries (I × J) R) = C (ν u.1 u.2 : R) := by simp
    rw [ ← smul_eq_C_mul, (serreTateDeriv u).map_smul, katzTheta_deriv_serreTateMonomial,
      smul_eq_C_mul, hc, pow_succ', map_mul, map_mul, map_mul ]
    ring
private theorem ptm_pelDetTheta_sum [Fintype n] [DecidableEq n]
    (c : Finset (Matrix n n ℕ)) (g : Matrix n n ℕ → MvPowerSeries (n × n) R) :
    pelDetTheta (∑ ν ∈ c, g ν) = ∑ ν ∈ c, pelDetTheta (g ν) := by
  classical
  induction c using Finset.cons_induction with
  | empty => exact ptm_pelDetTheta_zero
  | cons _ _ _ ihs => rw [ Finset.sum_cons, Finset.sum_cons, pelDetTheta_add, ihs ]
/-- Action of `pelDetTheta^[k]` on `pelQExpansion` (`\label{prop:ptm-iterated-qexp}`). -/
theorem iterate_pelDetTheta_pelQExpansion [Fintype n] [DecidableEq n]
    (k : ℕ) (c : Finset (Matrix n n ℕ)) (a : Matrix n n ℕ → R) :
    (pelDetTheta^[k]) (pelQExpansion c a) =
      pelQExpansion c (fun ν ↦ (((ν.map (Nat.cast : ℕ → ℤ)).det ^ k : ℤ) : R) * a ν) := by
  induction k with
  | zero => simp [pelQExpansion]
  | succ m ih =>
    rw [ Function.iterate_succ_apply', ih ]
    unfold pelQExpansion
    rw [ ptm_pelDetTheta_sum ]
    refine Finset.sum_congr rfl fun ν _hν ↦ ?_
    dsimp only
    rw [ ← smul_eq_C_mul, pelDetTheta_smul, pelDetTheta_serreTateMonomial, smul_eq_C_mul,
      pow_succ', Int.cast_mul, map_mul, map_mul, map_mul, map_intCast, map_intCast ]
    ring
/-- Action `V_p(q_u) = q_u^p` (`\label{prop:ptm-iterated-qexp}`). -/
@[scoped simp] theorem pelVOperator_serreTateQ [Finite I] [Finite J] (p : ℕ) (u : I × J) :
    pelVOperator p (serreTateQ R u) = (serreTateQ R u) ^ p := by
  rw [ pelQExp_serreTateQ_eq, map_add, map_one, pelVOperator, substAlgHom_X, pelVSubst,
    add_sub_cancel ]
/-- Action `V_p(q^ν) = q^(p • ν)` (`\label{prop:ptm-iterated-qexp}`). -/
theorem pelVOperator_serreTateMonomial [Fintype I] [Fintype J] (p : ℕ) (ν : Matrix I J ℕ) :
    pelVOperator p (serreTateMonomial R ν) = serreTateMonomial R (p • ν) := by
  rw [ pelQExp_serreTateMonomial_eq, pelQExp_serreTateMonomial_eq, map_prod ]
  refine Finset.prod_congr rfl fun u _hu ↦ ?_
  rw [ ← pelQExp_serreTateQ_eq, map_pow, pelVOperator_serreTateQ, ← pow_mul, Matrix.smul_apply,
    smul_eq_mul ]
/-- Action of `pelVOperator p` on `pelQExpansion` (`\label{prop:ptm-iterated-qexp}`). -/
theorem pelVOperator_pelQExpansion [Fintype I] [Fintype J]
    (p : ℕ) (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) :
    pelVOperator p (pelQExpansion c a) = ∑ ν ∈ c, C (a ν) * serreTateMonomial R (p • ν) := by
  unfold pelQExpansion
  rw [ map_sum ]
  refine Finset.sum_congr rfl fun ν _hν ↦ ?_
  have hVC : pelVOperator p (C (a ν) : MvPowerSeries (I × J) R) = C (a ν) := by
    rw [ pelVOperator, substAlgHom_apply, subst_C ]
  rw [ map_mul, hVC, pelVOperator_serreTateMonomial ]
private theorem ptm_pelVOperator_coeff_zero_of_lt [Finite I] [Finite J]
    (p k : ℕ) (h : MvPowerSeries (I × J) R)
    (hh : ∀ m : (I × J) →₀ ℕ, m.degree < k → coeff m h = 0)
    (m : (I × J) →₀ ℕ) (hm : m.degree < k) : coeff m (pelVOperator p h) = 0 := by
  have hht : truncTotal k h = 0 := by
    ext x
    by_cases hx : x.degree < k
    · rw [ coeff_truncTotal h hx, hh x hx ]
      simp
    · rw [ coeff_truncTotal_eq_zero h (not_lt.mp hx) ]
      simp
  have hc0 : ∀ u : I × J, constantCoeff (pelVSubst (R := R) p u) = 0 := fun _u ↦ by simp [pelVSubst]
  have hvt : truncTotal k (pelVOperator p h) = 0 := by
    rw [ pelVOperator, substAlgHom_apply, truncTotal_subst_eq_truncTotal_truncTotal_subst hc0, hht,
      MvPolynomial.coe_zero, ← substAlgHom_apply (pelVSubst_hasSubst p), map_zero, map_zero ]
  rw [ ← coeff_truncTotal (pelVOperator p h) hm, hvt ]
  simp

/-- **Katz's Frobenius Intertwining Identity** (Katz 1978, Sec. 3.2, and EHLS 2020, Sec. 3.4):
`D_u(V_p(f)) = p • V_p(D_u(f))` (`\label{thm:ptm-frob-intertwining}`). -/
theorem serreTateDeriv_pelVOperator [Finite I] [Finite J]
    (p : ℕ) (u : I × J) (f : MvPowerSeries (I × J) R) :
    serreTateDeriv u (pelVOperator p f) = p • pelVOperator p (serreTateDeriv u f) := by
  have hmain := ptm_algHom_intertwine_deriv (pelVOperator p) (serreTateDeriv u)
    ((p : R) • serreTateDeriv u) (ptm_pelVOperator_coeff_zero_of_lt p)
    (ptm_serreTateDeriv_deg_bound u) (fun k g hg d hd ↦ by
      rw [ smul_apply, smul_eq_C_mul, coeff_C_mul, ptm_serreTateDeriv_deg_bound u k g hg d hd,
        mul_zero ]) ?_ f
  · rw [ hmain, smul_apply, Nat.cast_smul_eq_nsmul R p, map_nsmul ]
  · intro v
    rw [ smul_apply, Nat.cast_smul_eq_nsmul R p, map_nsmul, pelVOperator, substAlgHom_X ]
    by_cases hvu : v = u
    · subst hvu
      have h1 : serreTateDeriv v (X v : MvPowerSeries (I × J) R) = 1 + X v := by
        change ((1 : MvPowerSeries (I × J) R) + X v) * pderiv v _ = _
        simp
      have h2 : substAlgHom (pelVSubst_hasSubst (R := R) p)
          ((1 : MvPowerSeries (I × J) R) + X v) = ((1 : MvPowerSeries (I × J) R) + X v) ^ p := by
        rw [ map_add, map_one, substAlgHom_X, pelVSubst, add_sub_cancel ]
      rw [ h1, h2 ]
      cases p with
      | zero => simp [pelVSubst]
      | succ m =>
        change ((1 : MvPowerSeries (I × J) R) + X v) * pderiv v ((1 + X v) ^ (m + 1) - 1) = _
        rw [ map_sub, pderiv_one, sub_zero, pderiv_pow, map_add, pderiv_one, pderiv_X_self,
          zero_add, mul_one, Nat.add_sub_cancel, nsmul_eq_mul ]
        push_cast
        ring
    · have h1 : serreTateDeriv u (X v : MvPowerSeries (I × J) R) = 0 := by
        change ((1 : MvPowerSeries (I × J) R) + X u) * pderiv u _ = _
        rw [ pderiv_X_of_ne hvu, mul_zero ]
      have h2 : serreTateDeriv u (pelVSubst (R := R) p v) = 0 := by
        change ((1 : MvPowerSeries (I × J) R) + X u) * pderiv u ((1 + X v) ^ p - 1) = _
        rw [ map_sub, pderiv_one, sub_zero, pderiv_pow, map_add, pderiv_one,
          pderiv_X_of_ne hvu, add_zero, mul_zero, mul_zero ]
      rw [ h1, h2, map_zero, smul_zero ]
/-- Matrix Katz Frobenius intertwining (`\label{thm:ptm-frob-intertwining}`). -/
theorem pelThetaScalar_pelVOperator [Finite I] [Finite J] (p : ℕ) (f : MvPowerSeries (I × J) R) :
    pelThetaScalar (pelVOperator p f) = p • (pelThetaScalar f).map (pelVOperator p) :=
  Matrix.ext fun i j ↦ serreTateDeriv_pelVOperator p (i, j) f
/-- Iterated `r`-fold Frobenius intertwining (`\label{thm:ptm-frob-intertwining}`). -/
theorem serreTateDeriv_iterate_pelVOperator [Finite I] [Finite J]
    (p r : ℕ) (u : I × J) (f : MvPowerSeries (I × J) R) :
    serreTateDeriv u (((pelVOperator p : MvPowerSeries (I × J) R → _)^[r]) f) =
      (p ^ r) • ((pelVOperator p : MvPowerSeries (I × J) R → _)^[r]) (serreTateDeriv u f) := by
  induction r generalizing f with
  | zero => simp
  | succ m ih =>
    rw [ Function.iterate_succ_apply', serreTateDeriv_pelVOperator, ih, map_nsmul, smul_smul,
      pow_succ', Function.iterate_succ_apply' ]
/-- Multi-directional `k`-fold Katz chain on `V_p^[r] f` (`\label{thm:ptm-frob-intertwining}`). -/
theorem katzThetaChain_iterate_pelVOperator [Finite I] [Finite J]
    (p r : ℕ) (us : List (I × J)) (f : MvPowerSeries (I × J) R) :
    us.foldr (fun u acc ↦ serreTateDeriv u acc)
        (((pelVOperator p : MvPowerSeries (I × J) R → _)^[r]) f) =
      (p ^ (us.length * r)) • ((pelVOperator p : MvPowerSeries (I × J) R → _)^[r])
        (us.foldr (fun u acc ↦ serreTateDeriv u acc) f) := by
  induction us with
  | nil => simp
  | cons u tail ih =>
    rw [ List.foldr_cons, ih, map_nsmul, serreTateDeriv_iterate_pelVOperator, smul_smul,
      List.length_cons, Nat.succ_mul, pow_add, mul_comm (p ^ (tail.length * r)) (p ^ r),
      List.foldr_cons ]
/-- Vanishing of `(D_u)^[k](V_p^[r] f)` modulo `p^{k r}` (`\label{thm:ptm-frob-intertwining}`). -/
theorem iterate_serreTateDeriv_iterate_pelVOperator_mem_span_pow [Finite I] [Finite J]
    (p k r : ℕ) (u : I × J) (f : MvPowerSeries (I × J) R) :
    ((serreTateDeriv u)^[k]) (((pelVOperator p : MvPowerSeries (I × J) R → _)^[r]) f) ∈
      Ideal.span {((p : MvPowerSeries (I × J) R) ^ (k * r))} := by
  have hfold : ∀ (m : ℕ) (g : MvPowerSeries (I × J) R),
      (List.replicate m u).foldr (fun w acc ↦ serreTateDeriv w acc) g =
        ((serreTateDeriv u)^[m]) g := by
    intro m g
    induction m with
    | zero => rfl
    | succ _ iht => rw [ List.replicate_succ, List.foldr_cons, iht, Function.iterate_succ_apply' ]
  have hchain := katzThetaChain_iterate_pelVOperator p r (List.replicate k u) f
  rw [ hfold k, hfold k, List.length_replicate ] at hchain
  rw [ hchain, Ideal.mem_span_singleton, nsmul_eq_mul, Nat.cast_pow ]
  exact dvd_mul_right _ _
/-- Divisibility by `p^r` of `(D_u)^[k](V_p^[r] f)` (`\label{thm:ptm-frob-intertwining}`). -/
theorem katzTheta_iterate_pelVOperator_mem_span [Finite I] [Finite J] (p : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (r : ℕ) (u : I × J) (f : MvPowerSeries (I × J) R) :
    ((serreTateDeriv u)^[k]) (((pelVOperator p : MvPowerSeries (I × J) R → _)^[r]) f) ∈
      Ideal.span {((p : R) ^ r • (1 : MvPowerSeries (I × J) R))} := by
  have hmem := iterate_serreTateDeriv_iterate_pelVOperator_mem_span_pow p k r u f
  rw [ Ideal.mem_span_singleton ] at hmem ⊢
  have hgen : ((p : R) ^ r • (1 : MvPowerSeries (I × J) R)) =
      (p : MvPowerSeries (I × J) R) ^ r := by rw [ smul_eq_C_mul, mul_one, map_pow, map_natCast ]
  rw [ hgen ]
  exact dvd_trans (pow_dvd_pow (p : MvPowerSeries (I × J) R) (Nat.le_mul_of_pos_left r hk)) hmem
private theorem ptm_fermat_int_dvd {p : ℕ} (hp : p.Prime) (z : ℤ) : (p : ℤ) ∣ z ^ p - z := by
  have hFact : Fact p.Prime := ⟨hp⟩
  have hmod : (((z ^ p - z : ℤ) : ZMod p)) = 0 := by
    push_cast
    rw [ @ZMod.pow_card p hFact (z : ZMod p), sub_self ]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
private theorem ptm_coprime_euler_int_dvd {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hndiv : ¬ (p : ℤ) ∣ z) (r : ℕ) : ((p ^ r : ℕ) : ℤ) ∣ z ^ Nat.totient (p ^ r) - 1 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · let N : ℕ := p ^ r
    have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast pow_pos hp.pos r
    let m : ℕ := (z % (N : ℤ)).toNat
    have hm_cast : (m : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hN_pos.ne')
    have hm_ndiv : ¬ p ∣ m := fun hpm ↦ hndiv <| by
      have h1 : (p : ℤ) ∣ z % (N : ℤ) := hm_cast ▸ Int.natCast_dvd_natCast.mpr hpm
      have h2 : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast dvd_pow_self p hr0
      have hdecomp : z = z % (N : ℤ) + (N : ℤ) * (z / (N : ℤ)) := by
        rw [ Int.emod_def ]
        ring
      exact hdecomp ▸ dvd_add h1 (dvd_mul_of_dvd_left h2 _)
    have hcop : m.Coprime N := (hp.coprime_iff_not_dvd.mpr hm_ndiv).symm.pow_right r
    let u : (ZMod N)ˣ := ZMod.unitOfCoprime m hcop
    have hm_pow : (m : ZMod N) ^ Nat.totient N = 1 := by
      have hv : ((u ^ Nat.totient N : (ZMod N)ˣ) : ZMod N) = 1 := by
        rw [ ZMod.pow_totient u, Units.val_one ]
      rwa [ Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime ] at hv
    have hmz : (m : ZMod N) = (z : ZMod N) := by
      simpa [ZMod.intCast_mod] using (congrArg Int.cast hm_cast : ((m : ℤ) : ZMod N) = _)
    have hmod : (((z ^ Nat.totient N - 1 : ℤ) : ZMod N)) = 0 := by
      push_cast
      rw [ ← hmz, hm_pow, sub_self ]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hmod
private theorem ptm_euler_int_dvd {p : ℕ} (hp : p.Prime) (z : ℤ) (r s : ℕ) (hrs : r ≤ s) :
    ((p ^ r : ℕ) : ℤ) ∣ z ^ (Nat.totient (p ^ r) + s) - z ^ s := by
  by_cases hdiv : (p : ℤ) ∣ z
  · have hzr : ((p ^ r : ℕ) : ℤ) ∣ z ^ r := by simpa [Int.cast_pow] using pow_dvd_pow_of_dvd hdiv r
    have hzs : ((p ^ r : ℕ) : ℤ) ∣ z ^ s := dvd_trans hzr (pow_dvd_pow z hrs)
    exact dvd_sub (dvd_trans hzs (pow_dvd_pow z (Nat.le_add_left s _))) hzs
  · have hfac : z ^ (Nat.totient (p ^ r) + s) - z ^ s = (z ^ Nat.totient (p ^ r) - 1) * z ^ s := by
      rw [ pow_add ]
      ring
    exact hfac ▸ dvd_mul_of_dvd_left (ptm_coprime_euler_int_dvd hp hdiv r) (z ^ s)
private theorem ptm_qexp_sub_mem_span [Fintype I] [Fintype J] (N : ℕ) (c : Finset (Matrix I J ℕ))
    (a : Matrix I J ℕ → R) (e₁ e₂ : Matrix I J ℕ → ℤ) (hdvd : ∀ ν ∈ c, (N : ℤ) ∣ e₁ ν - e₂ ν) :
    pelQExpansion c (fun ν ↦ (e₁ ν : R) * a ν) - pelQExpansion c (fun ν ↦ (e₂ ν : R) * a ν) ∈
      Ideal.span {(N : MvPowerSeries (I × J) R)} := by
  unfold pelQExpansion
  rw [ ← Finset.sum_sub_distrib ]
  refine Ideal.sum_mem _ fun ν hν ↦ ?_
  rw [ Ideal.mem_span_singleton ]
  rcases hdvd ν hν with ⟨q, hq⟩
  refine ⟨C ((q : R) * a ν) * serreTateMonomial R ν, ?_⟩
  have hcast : ((e₁ ν - e₂ ν : ℤ) : R) = (((N : ℤ) * q : ℤ) : R) := congrArg Int.cast hq
  push_cast at hcast
  have hr : (e₁ ν : R) * a ν - (e₂ ν : R) * a ν = (N : R) * ((q : R) * a ν) := by
    calc (e₁ ν : R) * a ν - (e₂ ν : R) * a ν = ((e₁ ν : R) - (e₂ ν : R)) * a ν := by ring
      _ = ((N : R) * (q : R)) * a ν := by rw [ hcast ]
      _ = (N : R) * ((q : R) * a ν) := by ring
  rw [ ← sub_mul, ← map_sub, hr, map_mul, map_natCast, mul_assoc ]

/-- **Atkin-Swinnerton-Dyer / Fermat Congruence** (Katz 1978, Thm. 3.2.4)
(`\label{thm:ptm-asd-euler-congruences}`). -/
theorem asd_fermat_congruence_pelQExpansion [Fintype I] [Fintype J] {p : ℕ} (hp : p.Prime)
    (u : I × J) (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) :
    ((serreTateDeriv u)^[p]) (pelQExpansion c a) - serreTateDeriv u (pelQExpansion c a) ∈
      Ideal.span {(p : MvPowerSeries (I × J) R)} := by
  change ((serreTateDeriv u)^[p]) _ - ((serreTateDeriv u)^[1]) _ ∈ _
  rw [ iterate_serreTateDeriv_pelQExpansion, iterate_serreTateDeriv_pelQExpansion ]
  simpa using ptm_qexp_sub_mem_span p c a (fun ν ↦ (ν u.1 u.2 : ℤ) ^ p) (fun ν ↦ (ν u.1 u.2 : ℤ))
    (fun ν _hν ↦ ptm_fermat_int_dvd hp (ν u.1 u.2 : ℤ))
/-- **Cayley-Capelli Determinant Fermat Congruence** (`\label{thm:ptm-asd-euler-congruences}`). -/
theorem asd_fermat_detTheta_pelQExpansion [Fintype n] [DecidableEq n] {p : ℕ} (hp : p.Prime)
    (c : Finset (Matrix n n ℕ)) (a : Matrix n n ℕ → R) :
    (pelDetTheta^[p]) (pelQExpansion c a) - pelDetTheta (pelQExpansion c a) ∈
      Ideal.span {(p : MvPowerSeries (n × n) R)} := by
  change (pelDetTheta^[p]) _ - (pelDetTheta^[1]) _ ∈ _
  rw [ iterate_pelDetTheta_pelQExpansion, iterate_pelDetTheta_pelQExpansion ]
  simpa using ptm_qexp_sub_mem_span p c a (fun ν ↦ (ν.map (Nat.cast : ℕ → ℤ)).det ^ p)
    (fun ν ↦ (ν.map (Nat.cast : ℕ → ℤ)).det) (fun _ν _hν ↦ ptm_fermat_int_dvd hp _)
/-- **Katz-Euler Prime-Power Congruence** (`r ≤ s`) (`\label{thm:ptm-asd-euler-congruences}`). -/
theorem katzEuler_congruence_pelQExpansion [Fintype I] [Fintype J] {p : ℕ} (hp : p.Prime)
    (u : I × J) {r s : ℕ} (hrs : r ≤ s) (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) :
    ((serreTateDeriv u)^[Nat.totient (p ^ r) + s]) (pelQExpansion c a) -
      ((serreTateDeriv u)^[s]) (pelQExpansion c a) ∈
        Ideal.span {((p ^ r : ℕ) : MvPowerSeries (I × J) R)} := by
  rw [ iterate_serreTateDeriv_pelQExpansion, iterate_serreTateDeriv_pelQExpansion ]
  simpa using ptm_qexp_sub_mem_span (p ^ r) c a
    (fun ν ↦ (ν u.1 u.2 : ℤ) ^ (Nat.totient (p ^ r) + s)) (fun ν ↦ (ν u.1 u.2 : ℤ) ^ s)
    (fun ν _hν ↦ ptm_euler_int_dvd hp (ν u.1 u.2 : ℤ) r s hrs)
/-- Prime-power congruence on `p`-depleted series (`\label{thm:ptm-asd-euler-congruences}`). -/
theorem katzEuler_deplete_congruence_pelQExpansion [Fintype I] [Fintype J] {p : ℕ} (hp : p.Prime)
    (r : ℕ) (u : I × J) (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) :
    ((serreTateDeriv u)^[Nat.totient (p ^ r)]) (pelDepleteQExpansion p u c a) -
      pelDepleteQExpansion p u c a ∈ Ideal.span {((p ^ r : ℕ) : MvPowerSeries (I × J) R)} := by
  change ((serreTateDeriv u)^[Nat.totient (p ^ r)]) (pelQExpansion _ a) -
    ((serreTateDeriv u)^[0]) (pelQExpansion _ a) ∈ _
  rw [ iterate_serreTateDeriv_pelQExpansion, iterate_serreTateDeriv_pelQExpansion ]
  simpa using ptm_qexp_sub_mem_span (p ^ r) (c.filter fun ν ↦ ¬ p ∣ ν u.1 u.2) a
    (fun ν ↦ (ν u.1 u.2 : ℤ) ^ Nat.totient (p ^ r)) (fun _ν ↦ 1) fun ν hν ↦
      ptm_coprime_euler_int_dvd hp
        (fun hdiv ↦ (Finset.mem_filter.mp hν).2 (Int.natCast_dvd_natCast.mp hdiv)) r
/-- **Atkin-Swinnerton-Dyer Weight-Shifting Congruence on `p`-Depleted `q`-Expansions**
(`\label{thm:ptm-asd-euler-congruences}`). -/
theorem asd_deplete_congruence_pelQExpansion [Fintype I] [Fintype J] {p : ℕ} (hp : p.Prime)
    (u : I × J) (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) :
    ((serreTateDeriv u)^[p - 1]) (pelDepleteQExpansion p u c a) - pelDepleteQExpansion p u c a ∈
      Ideal.span {(p : MvPowerSeries (I × J) R)} := by
  simpa [Nat.totient_prime hp] using katzEuler_deplete_congruence_pelQExpansion hp 1 u c a
/-- Decomposition `f = f_dep + f_div` (`\label{thm:ptm-asd-euler-congruences}`). -/
theorem pelQExpansion_eq_deplete_add_divisible [Fintype I] [Fintype J]
    (p : ℕ) (u : I × J) (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) :
    pelQExpansion c a = pelDepleteQExpansion p u c a + pelDivisibleQExpansion p u c a := by
  unfold pelQExpansion pelDepleteQExpansion pelDivisibleQExpansion
  rw [ add_comm ]
  exact (Finset.sum_filter_add_sum_filter_not c (fun ν ↦ p ∣ ν u.1 u.2) _).symm
/-- Vanishing mod `p` on `pelDivisibleQExpansion` (`\label{thm:ptm-asd-euler-congruences}`). -/
theorem serreTateDeriv_pelDivisibleQExpansion_mem_span [Fintype I] [Fintype J]
    (p : ℕ) (u : I × J) (c : Finset (Matrix I J ℕ)) (a : Matrix I J ℕ → R) :
    serreTateDeriv u (pelDivisibleQExpansion p u c a) ∈
      Ideal.span {(p : MvPowerSeries (I × J) R)} := by
  unfold pelDivisibleQExpansion pelQExpansion
  rw [ map_sum ]
  refine Ideal.sum_mem _ fun ν hν ↦ ?_
  rcases (Finset.mem_filter.mp hν).2 with ⟨q, hq⟩
  rw [ Ideal.mem_span_singleton ]
  refine ⟨C (a ν) * ((q : MvPowerSeries (I × J) R) * serreTateMonomial R ν), ?_⟩
  rw [ ← smul_eq_C_mul, (serreTateDeriv u).map_smul, katzTheta_deriv_serreTateMonomial,
    smul_eq_C_mul, hq ]
  push_cast
  ring

end FrobeniusCongruences

/-! ### Section 4: Polarized PEL Theta Loci, Genus-2 Producers, and Sharpness Counterexamples -/

section ProducersAndSharpness

/-- Classical formal Serre-Tate `q`-expansion locus on an ordinary PEL deformation space of
signature `(I, J)` over `R` (`\label{def:ptm-polarized-locus}`). -/
structure PolarizedPelThetaLocus (I J R : Type*) [CommRing R] where
  /-- Adapted Messing formal period matrix `L ∈ M_{I × J}(R⟦t⟧)`. -/
  periodMatrix : Matrix I J (MvPowerSeries (I × J) R)
  /-- Finite support of multi-index matrices `ν ∈ M_{I × J}(ℕ)`. -/
  cuspSupport : Finset (Matrix I J ℕ)
  /-- Formal `q`-expansion Fourier coefficient map `ν ↦ a(ν) ∈ R`. -/
  fourierCoeff : Matrix I J ℕ → R
  /-- Distinguished polarization multi-index matrix `ν₀ ∈ M_{I × J}(ℕ)`. -/
  principalIndex : Matrix I J ℕ
/-- Associated formal `q`-expansion of `P` (`\label{def:ptm-polarized-locus}`). -/
noncomputable def pelLocusQSeries {I J R : Type*} [CommRing R] [Fintype I] [Fintype J]
    (P : PolarizedPelThetaLocus I J R) : MvPowerSeries (I × J) R :=
  pelQExpansion P.cuspSupport P.fourierCoeff
/-- Coordinate `p`-depletion of `P` along `u` (`\label{def:ptm-polarized-locus}`). -/
def pelLocusDeplete {I J R : Type*} [CommRing R] (p : ℕ) (u : I × J)
    (P : PolarizedPelThetaLocus I J R) : PolarizedPelThetaLocus I J R where
  periodMatrix := P.periodMatrix
  cuspSupport := P.cuspSupport.filter fun ν ↦ ¬ p ∣ ν u.1 u.2
  fourierCoeff := P.fourierCoeff
  principalIndex := P.principalIndex
/-- Rosati conjugate-transpose dual locus (`\label{def:ptm-polarized-locus}`). -/
noncomputable def pelLocusRosatiDual {I J R : Type*} [CommRing R] [StarRing R]
    (P : PolarizedPelThetaLocus I J R) : PolarizedPelThetaLocus J I R where
  periodMatrix := P.periodMatrix.transpose.map unitaryRosatiSeries
  cuspSupport := P.cuspSupport.map ⟨Matrix.transpose, fun A B h ↦ by
    rw [ ← Matrix.transpose_transpose A, h, Matrix.transpose_transpose ]⟩
  fourierCoeff := fun ν ↦ star (P.fourierCoeff ν.transpose)
  principalIndex := P.principalIndex.transpose
/-- Compatibility of `pelLocusDeplete` (`\label{def:ptm-polarized-locus}`). -/
theorem pelLocus_deplete_qSeries {I J R : Type*} [CommRing R] [Fintype I] [Fintype J]
    (p : ℕ) (u : I × J) (P : PolarizedPelThetaLocus I J R) :
    pelLocusQSeries (pelLocusDeplete p u P) =
      pelDepleteQExpansion p u P.cuspSupport P.fourierCoeff := rfl
/-- Rosati duality `q_{P^⋆} = (q_P)^⋆` (`\label{def:ptm-polarized-locus}`). -/
theorem pelLocus_rosatiDual_qSeries {I J R : Type*} [CommRing R] [Fintype I] [Fintype J]
    [StarRing R] (P : PolarizedPelThetaLocus I J R) :
    pelLocusQSeries (pelLocusRosatiDual P) = unitaryRosatiSeries (pelLocusQSeries P) := by
  unfold pelLocusQSeries pelLocusRosatiDual pelQExpansion
  rw [ map_sum, Finset.sum_map ]
  refine Finset.sum_congr rfl fun ν _hν ↦ ?_
  have htr : (Matrix.transpose ν).transpose = ν := Matrix.transpose_transpose ν
  have hC : ∀ r : R, unitaryRosatiSeries (C r : MvPowerSeries (I × J) R) = C (star r) :=
    fun r ↦ by simp [unitaryRosatiSeries, pelSwapMap, starRingEnd_apply]
  change C (star (P.fourierCoeff (Matrix.transpose ν).transpose)) *
      serreTateMonomial R ν.transpose =
    unitaryRosatiSeries (C (P.fourierCoeff ν) * serreTateMonomial R ν)
  rw [ htr, map_mul, hC, unitaryRosatiSeries_serreTateMonomial ]
/-- Mutual involutivity `(P^⋆)^⋆ = P` of `pelLocusRosatiDual` across all four PEL locus fields
(`\label{def:ptm-polarized-locus}`). -/
theorem pelLocusRosatiDual_involutive {I J R : Type*} [CommRing R] [StarRing R]
    (P : PolarizedPelThetaLocus I J R) : pelLocusRosatiDual (pelLocusRosatiDual P) = P := by
  cases P
  simp only [pelLocusRosatiDual, PolarizedPelThetaLocus.mk.injEq]
  refine ⟨Matrix.ext fun i j ↦ unitaryRosatiSeries_involutive _, ?_, ?_,
    Matrix.transpose_transpose _⟩
  · refine Finset.ext fun ν ↦ ?_
    simp only [Finset.mem_map]
    refine ⟨fun ⟨_, ⟨μ, hμ, rfl⟩, h2⟩ ↦ ?_,
      fun hν ↦ ⟨ν.transpose, ⟨ν, hν, rfl⟩, Matrix.transpose_transpose ν⟩⟩
    change μ.transpose.transpose = ν at h2
    rwa [← h2, Matrix.transpose_transpose]
  · exact funext fun ν ↦ by rw [star_star, Matrix.transpose_transpose]

/-- Genus-2 Siegel index `[[2, 1], [1, 3]]` (`\label{ex:ptm-siegel-genus-two}`). -/
def siegelGenusTwoIndex : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![2, 1], ![1, 3]]
/-- Concrete `0`-axiom genus-2 Siegel ground producer (`\label{ex:ptm-siegel-genus-two}`). -/
noncomputable def siegelGenusTwoThetaLocus : PolarizedPelThetaLocus (Fin 2) (Fin 2) ℤ where
  periodMatrix := Matrix.of fun i j ↦ X (i, j) + X (j, i)
  cuspSupport := {siegelGenusTwoIndex}
  fourierCoeff := fun _ν ↦ 1
  principalIndex := siegelGenusTwoIndex
/-- Symmetry `siegelGenusTwoIndex.IsSymm` (`\label{ex:ptm-siegel-genus-two}`). -/
theorem siegelGenusTwoIndex_isSymm : siegelGenusTwoIndex.IsSymm := by
  rw [ Matrix.IsSymm ]
  decide
/-- Positive Sylvester minors (`det = 5 ≠ 6`) (`\label{ex:ptm-siegel-genus-two}`). -/
theorem siegelGenusTwoIndex_posDef_minors : 0 < siegelGenusTwoIndex 0 0 ∧
    (siegelGenusTwoIndex.map (Nat.cast : ℕ → ℤ)).det = 5 ∧
    (siegelGenusTwoIndex.map (Nat.cast : ℕ → ℤ)).det ≠
      (siegelGenusTwoIndex 0 0 * siegelGenusTwoIndex 1 1 : ℤ) := by
  rw [ Matrix.det_fin_two ]
  decide
/-- Siegel symmetry of `siegelGenusTwoThetaLocus` (`\label{ex:ptm-siegel-genus-two}`). -/
theorem isSiegelSymmetric_siegelGenusTwoThetaLocus :
    IsSiegelSymmetric (pelLocusQSeries siegelGenusTwoThetaLocus) := by
  have hq : pelLocusQSeries siegelGenusTwoThetaLocus = serreTateMonomial ℤ siegelGenusTwoIndex := by
    simp [pelLocusQSeries, siegelGenusTwoThetaLocus, pelQExpansion]
  exact hq ▸ isSiegelSymmetric_serreTateMonomial_of_isSymm siegelGenusTwoIndex_isSymm
/-- Exact Cayley-Capelli eigenvalue `det(Θ)(q^ν) = 5 · q^ν` (`\label{ex:ptm-siegel-genus-two}`). -/
theorem pelDetTheta_siegelGenusTwoThetaLocus :
    pelDetTheta (pelLocusQSeries siegelGenusTwoThetaLocus) =
      (5 : MvPowerSeries (Fin 2 × Fin 2) ℤ) * pelLocusQSeries siegelGenusTwoThetaLocus := by
  have hq : pelLocusQSeries siegelGenusTwoThetaLocus = serreTateMonomial ℤ siegelGenusTwoIndex := by
    simp [pelLocusQSeries, siegelGenusTwoThetaLocus, pelQExpansion]
  rw [ hq, pelDetTheta_serreTateMonomial, siegelGenusTwoIndex_posDef_minors.2.1 ]
  norm_num
/-- Off-diagonal shift `det(Θ)(q^ν) ≠ 6 · q^ν` (`\label{ex:ptm-siegel-genus-two}`). -/
theorem pelDetTheta_siegelGenusTwoThetaLocus_ne_diag_prod :
    pelDetTheta (pelLocusQSeries siegelGenusTwoThetaLocus) ≠
      (6 : MvPowerSeries (Fin 2 × Fin 2) ℤ) * pelLocusQSeries siegelGenusTwoThetaLocus := by
  intro heq
  rw [ pelDetTheta_siegelGenusTwoThetaLocus ] at heq
  have hc := congrArg constantCoeff heq
  have hq1 : constantCoeff (pelLocusQSeries siegelGenusTwoThetaLocus) = 1 := by
    simp [pelLocusQSeries, siegelGenusTwoThetaLocus, pelQExpansion]
  rw [ map_mul, map_mul, hq1, mul_one, mul_one, map_ofNat, map_ofNat ] at hc
  omega

/-- Unitary `(2, 2)` index `[[1, 2], [0, 1]]` (`\label{ex:ptm-unitary-two-two}`). -/
def unitaryTwoTwoIndex : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![1, 2], ![0, 1]]
/-- Signature `(2, 2)` unitary PEL producer (`\label{ex:ptm-unitary-two-two}`). -/
noncomputable def unitaryTwoTwoThetaLocus : PolarizedPelThetaLocus (Fin 2) (Fin 2) ℤ where
  periodMatrix := Matrix.of fun i j ↦ X (i, j)
  cuspSupport := {unitaryTwoTwoIndex}
  fourierCoeff := fun _ν ↦ 1
  principalIndex := unitaryTwoTwoIndex
/-- Rectangular `(1, 2)` unitary PEL producer (`\label{ex:ptm-unitary-two-two}`). -/
noncomputable def unitaryOneTwoThetaLocus : PolarizedPelThetaLocus (Fin 1) (Fin 2) ℤ where
  periodMatrix := Matrix.of fun i j ↦ X (i, j)
  cuspSupport := {Matrix.of ![![1, 3]]}
  fourierCoeff := fun _ν ↦ 1
  principalIndex := Matrix.of ![![1, 3]]
/-- Second rank-2 `IsSiegelSymmetric` witness (`\label{ex:ptm-unitary-two-two}`). -/
theorem isSiegelSymmetric_unitaryTwoTwoSymmetrized :
    IsSiegelSymmetric (serreTateMonomial ℤ (unitaryTwoTwoIndex + unitaryTwoTwoIndex.transpose)) :=
  isSiegelSymmetric_serreTateMonomial_add_transpose unitaryTwoTwoIndex
/-- Off-diagonal asymmetry `Θ(q^ν)_{0, 1} ≠ Θ(q^ν)_{1, 0}` (`\label{ex:ptm-unitary-two-two}`). -/
theorem unitaryTwoTwoThetaLocus_theta_asymmetric :
    pelThetaScalar (serreTateMonomial ℤ unitaryTwoTwoIndex) 0 1 ≠
      pelThetaScalar (serreTateMonomial ℤ unitaryTwoTwoIndex) 1 0 := by
  intro heq
  have hc := congrArg constantCoeff heq
  change constantCoeff (serreTateDeriv (0, 1) (serreTateMonomial ℤ unitaryTwoTwoIndex)) =
    constantCoeff (serreTateDeriv (1, 0) (serreTateMonomial ℤ unitaryTwoTwoIndex)) at hc
  rw [ katzTheta_deriv_serreTateMonomial, katzTheta_deriv_serreTateMonomial, map_mul, map_mul,
    pelQExp_constantCoeff_serreTateMonomial, mul_one, mul_one, map_natCast, map_natCast ] at hc
  simp [unitaryTwoTwoIndex] at hc
/-- Non-symmetry of `unitaryTwoTwoThetaLocus` (`\label{ex:ptm-unitary-two-two}`). -/
theorem not_isSiegelSymmetric_unitaryTwoTwoThetaLocus :
    ¬ IsSiegelSymmetric (pelLocusQSeries unitaryTwoTwoThetaLocus) := by
  intro hsym
  have hq : pelLocusQSeries unitaryTwoTwoThetaLocus = serreTateMonomial ℤ unitaryTwoTwoIndex := by
    simp [pelLocusQSeries, unitaryTwoTwoThetaLocus, pelQExpansion]
  rw [ IsSiegelSymmetric, hq ] at hsym
  have hd := congrArg (fun g ↦ constantCoeff (serreTateDeriv (1, 0) g)) hsym
  rw [ serreTateDeriv_pelTransposeMap, katzTheta_deriv_serreTateMonomial,
    katzTheta_deriv_serreTateMonomial ] at hd
  have hmap : pelTransposeMap ((unitaryTwoTwoIndex 0 1 : MvPowerSeries (Fin 2 × Fin 2) ℤ) *
        serreTateMonomial ℤ unitaryTwoTwoIndex) =
      (unitaryTwoTwoIndex 0 1 : MvPowerSeries (Fin 2 × Fin 2) ℤ) *
        serreTateMonomial ℤ unitaryTwoTwoIndex.transpose := by
    rw [ map_mul, map_natCast, pelTransposeMap_serreTateMonomial ]
  rw [ hmap, map_mul, map_mul, pelQExp_constantCoeff_serreTateMonomial,
    pelQExp_constantCoeff_serreTateMonomial, mul_one, mul_one, map_natCast, map_natCast ] at hd
  simp [unitaryTwoTwoIndex] at hd

/-- **Sharpness Counterexample 1 (Indispensability of `p`-Depletion)**: when `p ∣ ν_{u.1, u.2}`,
`(D_u)^[p - 1](q^ν) - q^ν ∉ Ideal.span {(p : ℤ⟦I × J⟧)}`
(`\label{thm:ptm-sharpness-counterexamples}`). -/
theorem asd_undepleted_not_mem_span {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} (hp : p.Prime)
    (u : I × J) {ν : Matrix I J ℕ} (hdiv : p ∣ ν u.1 u.2) :
    ((serreTateDeriv u)^[p - 1]) (serreTateMonomial ℤ ν) - serreTateMonomial ℤ ν ∉
      Ideal.span {(p : MvPowerSeries (I × J) ℤ)} := by
  intro hmem
  rw [ Ideal.mem_span_singleton ] at hmem
  rcases hmem with ⟨g, hg⟩
  have hc := congrArg constantCoeff hg
  rw [ map_sub, iterate_serreTateDeriv_serreTateMonomial, map_mul,
    pelQExp_constantCoeff_serreTateMonomial, mul_one, map_mul ] at hc
  have hp_dvd_const : (p : ℤ) ∣ ((ν u.1 u.2 ^ (p - 1) : ℕ) : ℤ) - 1 :=
    ⟨constantCoeff g, by simpa using hc⟩
  have hp_dvd_pow : (p : ℤ) ∣ ((ν u.1 u.2 ^ (p - 1) : ℕ) : ℤ) := by
    have h2 : 2 ≤ p := hp.two_le
    rcases h : p - 1 with _ | m
    · omega
    · rw [ Nat.cast_pow, pow_succ' ]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdiv) _
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hp_dvd_pow hp_dvd_const))
/-- Scalar matrix `ν = p • 1` witness (`\label{thm:ptm-sharpness-counterexamples}`). -/
theorem asd_undepleted_scalar_id_not_mem_span {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (hp : p.Prime) (u : n × n) :
    ((serreTateDeriv u)^[p - 1]) (serreTateMonomial ℤ (p • (1 : Matrix n n ℕ))) -
      serreTateMonomial ℤ (p • (1 : Matrix n n ℕ)) ∉ Ideal.span {(p : MvPowerSeries (n × n) ℤ)} :=
  asd_undepleted_not_mem_span hp u (by simp [Matrix.smul_apply])
/-- **Sharpness Counterexample 2 (Failure of Frobenius Intertwining for Naive `pderiv`)**: omitting
`1 + t_u` breaks intertwining on `V_p(X u)` for `p ≥ 2`
(`\label{thm:ptm-sharpness-counterexamples}`). -/
theorem naivePderiv_not_frob_intertwining {I J : Type*} [Finite I] [Finite J] {p : ℕ} (hp : 2 ≤ p)
    (u : I × J) : pderiv u (((1 : MvPowerSeries (I × J) ℤ) + X u) ^ p - 1) =
        (p : MvPowerSeries (I × J) ℤ) * (1 + X u) ^ (p - 1) ∧
      (p : MvPowerSeries (I × J) ℤ) * (1 + X u) ^ (p - 1) ≠ (p : MvPowerSeries (I × J) ℤ) * 1 ∧
      pderiv u (pelVOperator p (X u : MvPowerSeries (I × J) ℤ)) ≠
        p • pelVOperator p (pderiv u (X u : MvPowerSeries (I × J) ℤ)) := by
  have hderiv : pderiv u (((1 : MvPowerSeries (I × J) ℤ) + X u) ^ p - 1) =
      (p : MvPowerSeries (I × J) ℤ) * (1 + X u) ^ (p - 1) := by
    rw [ map_sub, pderiv_one, sub_zero, pderiv_pow, map_add, pderiv_one, pderiv_X_self,
      zero_add, mul_one ]
  have hne : (p : MvPowerSeries (I × J) ℤ) * (1 + X u) ^ (p - 1) ≠
      (p : MvPowerSeries (I × J) ℤ) * 1 := by
    intro heq
    have hc := congrArg (fun g ↦ constantCoeff (pderiv u g)) heq
    have hpcast : (p : MvPowerSeries (I × J) ℤ) = C (p : ℤ) := by simp
    rw [ mul_one, hpcast, pderiv_C, map_zero, ← smul_eq_C_mul, (pderiv u).map_smul, pderiv_pow,
      map_add, pderiv_one, pderiv_X_self, zero_add, mul_one, constantCoeff_smul, map_mul, map_pow,
      map_add, map_one, constantCoeff_X, add_zero, one_pow, mul_one ] at hc
    have hc_int : (p : ℤ) * ((p - 1 : ℕ) : ℤ) = 0 := by simpa using hc
    have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
    have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
    linarith [mul_pos hp_pos hp1_pos]
  refine ⟨hderiv, hne, ?_⟩
  rw [ pelVOperator, substAlgHom_X, pelVSubst, hderiv, pderiv_X_self, map_one, nsmul_eq_mul ]
  exact hne

end ProducersAndSharpness

end AlgebraicGeometry.AbelianVarieties
end
