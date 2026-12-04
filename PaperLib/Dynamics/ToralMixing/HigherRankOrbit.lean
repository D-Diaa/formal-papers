module

public import PaperLib.Dynamics.ToralMixing.ErgodicEndomorphism

import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Dual-Orbit Lower Bounds for Higher-Rank Commuting Toral Actions

This module proves unconditional exponential-polynomial lower bounds along dual Fourier orbits for
pairwise commuting higher-rank toral automorphism actions (`GL (Fin d) ℤ`) and pairwise commuting
nonsingular higher-rank toral endomorphism actions (`Matrix (Fin d) (Fin d) ℤ`).

## Main declarations

- `UnitAddTorus.ratDualGL`, `UnitAddTorus.multiRatDualGL`.
- `UnitAddTorus.exists_multiAutomorphismGL_orbit_lower_bound`.
- `UnitAddTorus.exists_multiEndomorphismMatrix_orbit_lower_bound`.
- `UnitAddTorus.exists_multiAutomorphismGL_orbit_lower_bound_catMapGL`,
  `UnitAddTorus.not_forall_det_one_sub_multiAutomorphismGL_one`.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Polynomial Set
open scoped ComplexConjugate ENNReal InnerProductSpace NumberField Real Topology

namespace UnitAddTorus

/-! ### 1. Rational Dual Action `ratDualGL` and `multiRatDualGL` -/

section RatDual

private lemma commute_list_prod_aux {M : Type*} [Monoid M] {a : M} {l : List M}
    (h : ∀ x ∈ l, Commute a x) : Commute a l.prod := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right (ih fun x hx ↦ h x (List.mem_cons_of_mem b hx))

private lemma list_prod_mul_of_comm_aux {M : Type*} [Monoid M] {k : ℕ} (f g : Fin k → M)
    (hcomm : ∀ i j : Fin k, i ≠ j → Commute (f i) (g j)) :
    (List.ofFn fun i ↦ f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) fun i j hij ↦
        hcomm i.succ j.succ ((Fin.succ_injective _).ne hij)]
    have hc : Commute (g 0) (List.ofFn fun i : Fin k ↦ f i.succ).prod :=
      commute_list_prod_aux fun x hx ↦ by
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact (hcomm i.succ 0 (Fin.succ_ne_zero i)).symm
    simp only [mul_assoc]; rw [← mul_assoc (g 0), hc.eq, mul_assoc]

/-- The rational transpose of a nonsingular integer matrix has unit determinant. -/
lemma isUnit_det_transpose_map_rat {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} (hM : M.det ≠ 0) :
    IsUnit (Mᵀ.map (Int.castRingHom ℚ)).det := by
  rw [isUnit_iff_ne_zero]
  have hmap : (Mᵀ.map (Int.castRingHom ℚ)).det = (Mᵀ.det : ℚ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ) Mᵀ).symm
  rw [hmap, Matrix.det_transpose]
  exact Int.cast_ne_zero.mpr hM

/-- Rational dual-matrix unit $B = M^{\mathsf{t}} \in \mathrm{GL}_d(\mathbb{Q})$ associated to a
nonsingular integer matrix $M \in \mathrm{M}_d(\mathbb{Z})$. -/
@[expose]
def ratDualGL {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} (hM : M.det ≠ 0) : GL (Fin d) ℚ :=
  Matrix.nonsingInvUnit (Mᵀ.map (Int.castRingHom ℚ)) (isUnit_det_transpose_map_rat hM)

/-- Definitional formula for `UnitAddTorus.ratDualGL`. -/
lemma ratDualGL_def {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} (hM : M.det ≠ 0) :
    ratDualGL hM =
      Matrix.nonsingInvUnit (Mᵀ.map (Int.castRingHom ℚ)) (isUnit_det_transpose_map_rat hM) := rfl

/-- Underlying rational matrix of `UnitAddTorus.ratDualGL`. -/
@[simp, grind =]
lemma ratDualGL_val {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} (hM : M.det ≠ 0) :
    (ratDualGL hM).val = Mᵀ.map (Int.castRingHom ℚ) := rfl

/-- Rational dual multi-matrix $B^{\mathbf{n}} = B_1^{n_1} \cdots B_k^{n_k} \in
\mathrm{GL}_d(\mathbb{Q})$ for $\mathbf{n} \in \mathbb{Z}^k$. -/
@[expose]
def multiRatDualGL {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) (n : Fin k → ℤ) : GL (Fin d) ℚ :=
  (List.ofFn fun i : Fin k ↦ ratDualGL (hT i) ^ n i).prod

/-- Definitional formula for `UnitAddTorus.multiRatDualGL`. -/
lemma multiRatDualGL_def {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) (n : Fin k → ℤ) :
    multiRatDualGL hT n = (List.ofFn fun i : Fin k ↦ ratDualGL (hT i) ^ n i).prod := rfl

/-- At time `0`, `multiRatDualGL hT 0 = 1`. -/
@[simp, grind =]
lemma multiRatDualGL_zero {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) : multiRatDualGL hT 0 = 1 := by
  rw [multiRatDualGL_def]
  have h1 : (List.ofFn fun i : Fin k ↦ ratDualGL (hT i) ^ (0 : Fin k → ℤ) i) =
      List.replicate k 1 := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [h1, List.prod_replicate, one_pow]

/-- Pairwise commuting nonsingular integer matrices induce an additive homomorphism
`multiRatDualGL hT (m + n) = multiRatDualGL hT m * multiRatDualGL hT n`. -/
theorem multiRatDualGL_add {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) (hcomm : Pairwise fun i j ↦ Commute (T i) (T j))
    (m n : Fin k → ℤ) :
    multiRatDualGL hT (m + n) = multiRatDualGL hT m * multiRatDualGL hT n := by
  simp only [multiRatDualGL_def, Pi.add_apply, _root_.zpow_add]
  refine list_prod_mul_of_comm_aux (fun i ↦ ratDualGL (hT i) ^ m i)
    (fun i ↦ ratDualGL (hT i) ^ n i) fun i j hij ↦
      Commute.zpow_right (Commute.zpow_left ?_ _) _
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ratDualGL_val, ratDualGL_val, ← Matrix.map_mul,
    ← Matrix.map_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul, (hcomm hij).eq]

/-- Inversion formula `multiRatDualGL hT (-n) = (multiRatDualGL hT n)⁻¹` for pairwise commuting
nonsingular integer matrices. -/
theorem multiRatDualGL_neg {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) (hcomm : Pairwise fun i j ↦ Commute (T i) (T j))
    (n : Fin k → ℤ) : multiRatDualGL hT (-n) = (multiRatDualGL hT n)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← multiRatDualGL_add hT hcomm, neg_add_cancel, multiRatDualGL_zero]

/-- Power formula `multiRatDualGL hT (m • n) = multiRatDualGL hT n ^ m` for `m : ℕ` and pairwise
commuting nonsingular integer matrices. -/
theorem multiRatDualGL_nsmul {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) (hcomm : Pairwise fun i j ↦ Commute (T i) (T j))
    (m : ℕ) (n : Fin k → ℤ) : multiRatDualGL hT (m • n) = multiRatDualGL hT n ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, multiRatDualGL_add hT hcomm, ih, pow_succ]

/-- Compatibility of `multiRatDualGL` on nonnegative exponents with `multiEndomorphismMatrix` for
pairwise commuting nonsingular integer matrices. -/
theorem multiRatDualGL_natCast_val {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) (hcomm : Pairwise fun i j ↦ Commute (T i) (T j))
    (m : Fin k → ℕ) :
    (multiRatDualGL hT fun i ↦ (m i : ℤ)).val =
      (multiEndomorphismMatrix T m)ᵀ.map (Int.castRingHom ℚ) := by
  have hrev : ∀ l : List (Matrix (Fin d) (Fin d) ℤ),
      (∀ x ∈ l, ∀ y ∈ l, Commute x y) → l.prodᵀ = (l.map Matrix.transpose).prod := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      have hca := commute_list_prod_aux fun x hx ↦
        hl a List.mem_cons_self x (List.mem_cons_of_mem a hx)
      rw [List.prod_cons, hca.eq, Matrix.transpose_mul, ih fun x hx y hy ↦
        hl x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy), List.map_cons,
        List.prod_cons]
  have htrans : (multiEndomorphismMatrix T m)ᵀ =
      (List.ofFn fun i : Fin k ↦ (T i)ᵀ ^ m i).prod := by
    rw [multiEndomorphismMatrix_def, hrev]
    · congr 1; apply List.ext_getElem (by simp); intro _ _ _; simp [Matrix.transpose_pow]
    · intro x hx y hy
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
      by_cases hij : i = j
      · subst hij; exact Commute.pow_pow_self _ _ _
      · exact ((hcomm hij).pow_left _).pow_right _
  have hval : ∀ l : List (GL (Fin d) ℚ), l.prod.val = (l.map Units.val).prod := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a t ih => rw [List.prod_cons, List.map_cons, List.prod_cons, Units.val_mul, ih]
  have hmap_prod : ∀ l : List (Matrix (Fin d) (Fin d) ℤ),
      l.prod.map (Int.castRingHom ℚ) = (l.map (Matrix.map · (Int.castRingHom ℚ))).prod := fun l ↦ by
    induction l with
    | nil => ext i j; simp [Matrix.one_apply]
    | cons a t ih => rw [List.prod_cons, Matrix.map_mul, ih, List.map_cons, List.prod_cons]
  rw [htrans, multiRatDualGL_def, hval, hmap_prod]
  congr 1; apply List.ext_getElem (by simp); intro i hi _
  simp only [List.getElem_map, List.getElem_ofFn, zpow_natCast, Units.val_pow_eq_pow_val,
    ratDualGL_val]
  induction m ⟨i, by simpa using hi⟩ with
  | zero => ext a b; simp [Matrix.one_apply]
  | succ r ihr => rw [pow_succ, pow_succ, Matrix.map_mul, ihr]

end RatDual

/-! ### 2. Commutative Rational Matrix Subalgebra and Number Field Quotients -/

section SubalgebraAndNumberField

private abbrev dualAlg {d k : ℕ} (B : Fin k → Matrix (Fin d) (Fin d) ℚ) :
    Subalgebra ℚ (Matrix (Fin d) (Fin d) ℚ) := Algebra.adjoin ℚ (Set.range B)

private lemma mul_comm_mem_dualAlg {d k : ℕ} {B : Fin k → Matrix (Fin d) (Fin d) ℚ}
    (hcomm : Pairwise fun i j ↦ Commute (B i) (B j))
    {x y : Matrix (Fin d) (Fin d) ℚ} (hx : x ∈ dualAlg B) (hy : y ∈ dualAlg B) :
    x * y = y * x := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩
    induction hy using Algebra.adjoin_induction with
    | mem b hb =>
      rcases hb with ⟨j, rfl⟩
      by_cases hij : i = j
      · subst hij; rfl
      · exact (hcomm hij).eq
    | algebraMap q => exact (Algebra.commutes q (B i)).symm
    | add u v _ _ ihu ihv => rw [mul_add, add_mul, ihu, ihv]
    | mul u v _ _ ihu ihv => rw [← mul_assoc, ihu, mul_assoc, ihv, ← mul_assoc]
  | algebraMap q => exact Algebra.commutes q y
  | add u v _ _ ihu ihv => rw [add_mul, mul_add, ihu, ihv]
  | mul u v _ _ ihu ihv => rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]

@[instance_reducible]
private def dualAlgCommRing {d k : ℕ} {B : Fin k → Matrix (Fin d) (Fin d) ℚ}
    (hcomm : Pairwise fun i j ↦ Commute (B i) (B j)) : CommRing (dualAlg B) :=
  { (inferInstance : Ring (dualAlg B)) with
    mul_comm := fun a b ↦ Subtype.ext (mul_comm_mem_dualAlg hcomm a.2 b.2) }

private lemma nonsing_inv_mem_adjoin {d : ℕ} {M : Matrix (Fin d) (Fin d) ℚ}
    (hdet : M.det ≠ 0) {S : Subalgebra ℚ (Matrix (Fin d) (Fin d) ℚ)} (hM : M ∈ S) : M⁻¹ ∈ S := by
  have hp0 : M.charpoly.coeff 0 ≠ 0 := fun h0 ↦
    hdet ((Matrix.det_eq_sign_charpoly_coeff M).trans (by rw [h0, mul_zero]))
  have haeval : M * aeval M M.charpoly.divX + algebraMap ℚ _ (M.charpoly.coeff 0) = 0 := by
    have h1 := Matrix.aeval_self_charpoly M
    rw [← Polynomial.X_mul_divX_add M.charpoly, map_add, map_mul, aeval_X, aeval_C] at h1; exact h1
  have hmul : M * (-(M.charpoly.coeff 0)⁻¹ • aeval M M.charpoly.divX) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one] at haeval
    rw [neg_smul, mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left haeval, smul_neg, neg_neg,
      smul_smul, inv_mul_cancel₀ hp0, one_smul]
  have haeval_mem : aeval M M.charpoly.divX ∈ S := by
    rw [← Polynomial.aeval_subalgebra_coe M.charpoly.divX S ⟨M, hM⟩]; exact Subtype.prop _
  rw [Matrix.inv_eq_right_inv hmul]; exact S.smul_mem haeval_mem _

private lemma isIntegral_int_subalgebra_matrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    {S : Subalgebra ℚ (Matrix (Fin d) (Fin d) ℚ)} (hM : M.map (Int.castRingHom ℚ) ∈ S) :
    IsIntegral ℤ (⟨M.map (Int.castRingHom ℚ), hM⟩ : S) := by
  refine ⟨M.charpoly, Matrix.charpoly_monic M, Subtype.ext ?_⟩
  let φ : Matrix (Fin d) (Fin d) ℤ →+* Matrix (Fin d) (Fin d) ℚ := (Int.castRingHom ℚ).mapMatrix
  have h1 : φ (aeval M M.charpoly) = 0 := by rw [Matrix.aeval_self_charpoly, map_zero]
  have h2 := Polynomial.hom_eval₂ M.charpoly (algebraMap ℤ S) S.val.toRingHom
    ⟨M.map (Int.castRingHom ℚ), hM⟩
  have hcomp : S.val.toRingHom.comp (algebraMap ℤ S) =
      φ.comp (algebraMap ℤ (Matrix (Fin d) (Fin d) ℤ)) := by ext r i j; simp [φ]
  change S.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ S)
    ⟨M.map (Int.castRingHom ℚ), hM⟩ M.charpoly) = 0
  rw [h2, hcomp]
  exact (Polynomial.hom_eval₂ M.charpoly (algebraMap ℤ _) φ M).symm.trans h1

end SubalgebraAndNumberField

/-! ### 3. Strict Positivity of Maximum Lyapunov Exponents on Number Fields -/

section NumberFieldLyapunov

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem

private lemma sum_log_norm_embeddings_eq_log_abs_norm {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    ∑ φ : K →+* ℂ, Real.log ‖φ x‖ = Real.log |(Algebra.norm ℚ x : ℝ)| := by
  classical
  have hprod : ∏ φ : K →+* ℂ, ‖φ x‖ = |(Algebra.norm ℚ x : ℝ)| := by
    have h1 : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ = |(Algebra.norm ℚ x : ℝ)| :=
      (norm_prod _ _).symm.trans <|
        (congrArg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ x).symm).trans
          (by rw [eq_ratCast, Complex.norm_ratCast])
    rw [← h1]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ ↦ ‖φ x‖) (fun f ↦ ‖f x‖)
      fun φ ↦ by simp [RingHom.equivRatAlgHom_apply]
  rw [← hprod, Real.log_prod fun φ _ ↦
    norm_ne_zero_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hx)]

private def mkRingOfIntegers {K : Type*} [Field K] {x : K} (hx : IsIntegral ℤ x) : 𝓞 K :=
  (IsIntegralClosure.isIntegral_iff.mp hx).choose

private lemma mkRingOfIntegers_coe {K : Type*} [Field K] {x : K} (hx : IsIntegral ℤ x) :
    (mkRingOfIntegers hx : K) = x := (IsIntegralClosure.isIntegral_iff.mp hx).choose_spec

private lemma abs_norm_int_eq {K : Type*} [Field K] [NumberField K]
    {x : K} (hx_int : IsIntegral ℤ x) (hx_ne : x ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ ((|N| : ℤ) : ℚ) = |Algebra.norm ℚ x| := by
  let x₀ : 𝓞 K := mkRingOfIntegers hx_int
  have hx₀ : x₀ ≠ 0 := fun h ↦ hx_ne <| by
    rw [← mkRingOfIntegers_coe hx_int]; exact congrArg RingOfIntegers.val h
  refine ⟨Algebra.norm ℤ x₀, Algebra.norm_ne_zero_iff.mpr hx₀, ?_⟩
  rw [Int.cast_abs, Algebra.coe_norm_int, mkRingOfIntegers_coe]

private lemma real_linearIndependent_logEmbedding_of_no_relation {K : Type*} [Field K]
    [NumberField K] {ι : Type*} [Fintype ι] (u : ι → (𝓞 K)ˣ)
    (hno_rel : ∀ (c : ι → ℤ), c ≠ 0 → ∀ m : ℕ, 1 ≤ m →
      ∏ i : ι, (u i : K) ^ (m • c i) ≠ 1) :
    ∀ t : ι → ℝ, (∑ i : ι, t i • logEmbedding K (Additive.ofMul (u i))) = 0 → t = 0 := by
  classical
  have hZ_ind : ∀ c : ι → ℤ,
      (∑ i : ι, c i • logEmbedding K (Additive.ofMul (u i))) = 0 → c = 0 := by
    intro c hc; by_contra hc_ne
    let u_prod : (𝓞 K)ˣ := ∏ i : ι, u i ^ c i
    have hlog_prod : logEmbedding K (Additive.ofMul u_prod) = 0 := by
      rw [← hc]; change logEmbedding K (Additive.ofMul (∏ i : ι, u i ^ c i)) = _
      rw [ofMul_prod, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [ofMul_zpow, map_zsmul]
    have hpow1 := pow_torsionOrder_eq_one K (logEmbedding_eq_zero_iff.mp hlog_prod)
    apply hno_rel c hc_ne (torsionOrder K) (torsionOrder_pos K)
    have hcoe1 : ((u_prod ^ torsionOrder K : (𝓞 K)ˣ) : K) = 1 := by rw [hpow1, Units.coe_one]
    rw [← hcoe1, Units.coe_pow]
    have hcoe_prod : ((u_prod : (𝓞 K)ˣ) : K) = ∏ i : ι, (u i : K) ^ c i := by
      change (algebraMap (𝓞 K) K) ((Units.coeHom (𝓞 K)) (∏ i : ι, u i ^ c i)) = _
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      let f : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
      have hf : (f (u i ^ c i) : K) = ((f (u i) ^ c i : Kˣ) : K) :=
        congrArg Units.val (f.map_zpow (u i) (c i))
      exact hf.trans (Units.val_zpow_eq_zpow_val (f (u i)) (c i))
    rw [hcoe_prod, ← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (u i : K) ^ ((torsionOrder K : ℤ) * c i) = ((u i : K) ^ c i) ^ torsionOrder K
    rw [mul_comm, _root_.zpow_mul, zpow_natCast]
  let bZ := basisUnitLattice K
  let bR := bZ.ofZLatticeBasis ℝ (unitLattice K)
  let uLat : ι → unitLattice K := fun i ↦
    ⟨logEmbedding K (Additive.ofMul (u i)), Submodule.mem_map_of_mem trivial⟩
  let M : ι → Fin (Units.rank K) → ℤ := fun i j ↦ bZ.repr (uLat i) j
  let L_Q : (ι → ℚ) →ₗ[ℚ] (Fin (Units.rank K) → ℚ) :=
    { toFun := fun q j ↦ ∑ i : ι, q i * (M i j : ℚ)
      map_add' := fun q₁ q₂ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r q ↦ by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hker_Q : LinearMap.ker L_Q = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro q hq; rw [LinearMap.mem_ker] at hq
    let D : ℕ := ∏ i : ι, (q i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
    let k_nat : ι → ℕ := fun i ↦ D / (q i).den
    let c : ι → ℤ := fun i ↦ (q i).num * (k_nat i : ℤ)
    have hcq : ∀ i : ι, (c i : ℚ) = (D : ℚ) * q i := fun i ↦ by
      have hmul_den : ((q i).den : ℚ) * (k_nat i : ℚ) = (D : ℚ) := by
        dsimp [k_nat]; norm_cast
        exact Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
      have hc_cast : (c i : ℚ) = ((q i).num : ℚ) * (k_nat i : ℚ) := by
        dsimp [c]; rw [Int.cast_mul, Int.cast_natCast]
      calc (c i : ℚ) = ((q i).num : ℚ) * (k_nat i : ℚ) := hc_cast
        _ = (k_nat i : ℚ) * ((q i).den : ℚ) * (((q i).num : ℚ) / ((q i).den : ℚ)) := by
              field_simp [hne]
        _ = (D : ℚ) * q i := by rw [mul_comm (k_nat i : ℚ), hmul_den, Rat.num_div_den]
    have hc_sum_Z : ∀ j : Fin (Units.rank K), ∑ i : ι, c i * M i j = 0 := fun j ↦ by
      have hqj : ∑ i : ι, q i * (M i j : ℚ) = 0 := congrFun hq j
      have hmulD : (D : ℚ) * (∑ i : ι, q i * (M i j : ℚ)) = ((0 : ℤ) : ℚ) := by
        rw [hqj, mul_zero, Int.cast_zero]
      have hcast : ((∑ i : ι, c i * M i j : ℤ) : ℚ) = (D : ℚ) * ∑ i : ι, q i * (M i j : ℚ) := by
        push_cast; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hcq i, mul_assoc]
      exact Int.cast_injective (hcast.trans hmulD)
    have hc_lat : ∑ i : ι, c i • uLat i = 0 := by
      apply bZ.repr.injective; ext j
      have happ : ∀ (s : Finset ι) (g : ι → Fin (Units.rank K) →₀ ℤ),
          (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := fun s g ↦ by
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
      rw [map_sum, map_zero, happ, Finsupp.coe_zero, Pi.zero_apply]
      simp_rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul]; exact hc_sum_Z j
    have hc0 := hZ_ind c (by simpa [uLat] using congrArg Subtype.val hc_lat)
    ext i
    have hci : (c i : ℚ) = 0 := by rw [hc0, Pi.zero_apply, Int.cast_zero]
    rw [hcq i, mul_eq_zero] at hci; exact hci.resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  obtain ⟨P_Q, hP_Q⟩ := L_Q.exists_leftInverse_of_injective hker_Q
  intro t ht
  have ht_coord : ∀ j : Fin (Units.rank K), ∑ i : ι, t i * (M i j : ℝ) = 0 := fun j ↦ by
    have hrepr : bR.repr (∑ i : ι, t i • (uLat i : logSpace K)) j = 0 := by
      change bR.repr (∑ i : ι, t i • logEmbedding K (Additive.ofMul (u i))) j = 0
      rw [ht, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have happR : ∀ (s : Finset ι) (g : ι → Fin (Units.rank K) →₀ ℝ),
        (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := fun s g ↦ by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
    rw [map_sum, happR] at hrepr; rw [← hrepr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      bZ.ofZLatticeBasis_repr_apply ℝ (unitLattice K) (uLat i) j]
  ext i₀
  have hmat_id : ∀ i₁ i₂ : ι,
      ∑ j : Fin (Units.rank K), (P_Q (Pi.single j 1) i₁ : ℝ) * (M i₂ j : ℝ) =
        if i₂ = i₁ then 1 else 0 := fun i₁ i₂ ↦ by
    have hid_Q := congrFun (LinearMap.congr_fun hP_Q (Pi.single i₂ (1 : ℚ))) i₁
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hid_Q
    have hexpand : L_Q (Pi.single i₂ (1 : ℚ)) = ∑ j : Fin (Units.rank K),
        (M i₂ j : ℚ) • Pi.single j (1 : ℚ) := by ext j; simp [L_Q, Pi.single_apply]
    rw [hexpand, map_sum] at hid_Q; simp_rw [map_smul] at hid_Q
    have hsum_Q : ∑ j : Fin (Units.rank K), (M i₂ j : ℚ) * P_Q (Pi.single j 1) i₁ =
        (Pi.single i₂ (1 : ℚ) : ι → ℚ) i₁ := by simpa [Finset.sum_apply] using hid_Q
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hsum_Q; push_cast at hcast
    calc ∑ j : Fin (Units.rank K), (P_Q (Pi.single j 1) i₁ : ℝ) * (M i₂ j : ℝ)
        = ∑ j : Fin (Units.rank K), (M i₂ j : ℝ) * (P_Q (Pi.single j 1) i₁ : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = (((Pi.single i₂ (1 : ℚ) : ι → ℚ) i₁ : ℚ) : ℝ) := hcast
      _ = if i₂ = i₁ then 1 else 0 := by
          by_cases h : i₂ = i₁
          · subst h; simp
          · rw [Pi.single_eq_of_ne' h, Rat.cast_zero, ite_eq_right (fun hc ↦ absurd hc h)]
  calc t i₀ = ∑ i₂ : ι, t i₂ * (if i₂ = i₀ then (1 : ℝ) else 0) := by simp
    _ = ∑ i₂ : ι, t i₂ *
          ∑ j : Fin (Units.rank K), (P_Q (Pi.single j 1) i₀ : ℝ) * (M i₂ j : ℝ) :=
        Finset.sum_congr rfl fun i₂ _ ↦ by rw [hmat_id i₀ i₂]
    _ = ∑ j : Fin (Units.rank K), (P_Q (Pi.single j 1) i₀ : ℝ) *
          ∑ i₂ : ι, t i₂ * (M i₂ j : ℝ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by simp [ht_coord]

private lemma exists_embedding_pos_of_units {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (u : ι → (𝓞 K)ˣ)
    (hno_rel : ∀ c : ι → ℤ, c ≠ 0 → ∀ m : ℕ, 1 ≤ m → ∏ i : ι, (u i : K) ^ (m • c i) ≠ 1)
    {t : ι → ℝ} (ht_ne : t ≠ 0) :
    ∃ φ : K →+* ℂ, 0 < ∑ i : ι, t i * Real.log ‖φ (u i : K)‖ := by
  classical
  have hsum_zero : ∑ φ : K →+* ℂ, (∑ i : ι, t i * Real.log ‖φ (u i : K)‖) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, sum_log_norm_embeddings_eq_log_abs_norm (Units.coe_ne_zero (u i))]
    have hn1 : |(Algebra.norm ℚ (u i : K) : ℝ)| = 1 := by exact_mod_cast Units.norm K (u i)
    rw [hn1, Real.log_one, mul_zero]
  by_contra hle; push Not at hle
  have hall_zero : ∀ φ : K →+* ℂ, ∑ i : ι, t i * Real.log ‖φ (u i : K)‖ = 0 := fun φ ↦ by
    have hneg_sum : ∑ ψ : K →+* ℂ, -(∑ i : ι, t i * Real.log ‖ψ (u i : K)‖) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    have hneg_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun ψ _ ↦ neg_nonneg.mpr (hle ψ))).mp hneg_sum φ (Finset.mem_univ φ)
    linarith
  have hlog_zero : ∑ i : ι, t i • logEmbedding K (Additive.ofMul (u i)) = 0 := by
    ext w; rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, logEmbedding_component, smul_eq_mul]
    have h1 : ∑ i : ι, t i * ((mult w.1 : ℝ) * Real.log (w.1 (u i : K))) =
        (mult w.1 : ℝ) * ∑ i : ι, t i * Real.log ‖w.1.embedding (u i : K)‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_embedding_eq]; ring
    rw [h1, hall_zero w.1.embedding, mul_zero]
  exact ht_ne (real_linearIndependent_logEmbedding_of_no_relation u hno_rel t hlog_zero)

private lemma exists_pos_min_maxLyap_on_compact {K : Type*} [Field K] [NumberField K] {k : ℕ}
    (α : Fin k → K) {Ω : Set (Fin k → ℝ)} (hcomp : IsCompact Ω) (hne : Ω.Nonempty)
    (hpos : ∀ t ∈ Ω, ∃ φ : K →+* ℂ, 0 < ∑ i : Fin k, t i * Real.log ‖φ (α i)‖) :
    ∃ τ > 0, ∀ t ∈ Ω, ∃ φ : K →+* ℂ, τ ≤ ∑ i : Fin k, t i * Real.log ‖φ (α i)‖ := by
  classical
  let L : (Fin k → ℝ) → ℝ := fun t ↦
    Finset.univ.sup' Finset.univ_nonempty fun φ : K →+* ℂ ↦ ∑ i : Fin k, t i * Real.log ‖φ (α i)‖
  have hcont : Continuous L :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦ by fun_prop
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  obtain ⟨φ₀, hφ₀⟩ := hpos t₀ ht₀_mem
  have hτ : 0 < L t₀ := lt_of_lt_of_le hφ₀ (Finset.le_sup'
    (f := fun ψ : K →+* ℂ ↦ ∑ i : Fin k, t₀ i * Real.log ‖ψ (α i)‖) (Finset.mem_univ φ₀))
  refine ⟨L t₀, hτ, fun t ht ↦ ?_⟩
  have hle : L t₀ ≤ L t := ht₀_min ht
  by_contra hnot; push Not at hnot
  exact not_lt_of_ge hle ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun φ _ ↦ hnot φ)

private lemma exists_pos_lyapunov_zpow {K : Type*} [Field K] [NumberField K] {k : ℕ}
    (hk : 1 ≤ k) (u : Fin k → (𝓞 K)ˣ)
    (hno_rel : ∀ n : Fin k → ℤ, n ≠ 0 → ∀ m : ℕ, 1 ≤ m →
      ∏ i : Fin k, (u i : K) ^ (m • n i) ≠ 1) :
    ∃ τ > 0, ∀ n : Fin k → ℤ, ∃ φ : K →+* ℂ,
      Real.exp (τ * (intL1Norm n : ℝ)) ≤ ∏ i : Fin k, ‖φ (u i : K)‖ ^ (n i) := by
  let S_l1 : Set (Fin k → ℝ) := {t | ∑ i : Fin k, |t i| = 1}
  have habs_cont : Continuous (fun t : Fin k → ℝ ↦ ∑ i : Fin k, |t i|) := by fun_prop
  have hcomp : IsCompact S_l1 :=
    (isCompact_closedBall (0 : Fin k → ℝ) 1).of_isClosed_subset
      (isClosed_eq habs_cont continuous_const) fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; rw [Real.norm_eq_abs]
        have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ i)
        linarith [ht.out]
  let i₀ : Fin k := ⟨0, hk⟩
  have hne : S_l1.Nonempty := ⟨Pi.single i₀ 1, by
    change ∑ i : Fin k, |(Pi.single i₀ (1 : ℝ) : Fin k → ℝ) i| = 1
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, abs_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h⟩
  obtain ⟨τ, hτ_pos, hmin⟩ := exists_pos_min_maxLyap_on_compact (fun i ↦ (u i : K)) hcomp hne
    fun t ht ↦ exists_embedding_pos_of_units u hno_rel fun h0 ↦ by
      have h1 : ∑ i : Fin k, |t i| = 1 := ht; rw [h0] at h1; simp at h1
  refine ⟨τ, hτ_pos, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ)); exact ⟨φ, by simp⟩
  · have hn_pos : 0 < (intL1Norm n : ℝ) := by exact_mod_cast intL1Norm_pos_iff.mpr hn
    have ht_mem : (fun i ↦ (n i : ℝ) / (intL1Norm n : ℝ)) ∈ S_l1 := by
      change ∑ i : Fin k, |(n i : ℝ) / (intL1Norm n : ℝ)| = 1
      simp_rw [abs_div, abs_of_pos hn_pos, ← Finset.sum_div]
      have hsum_eq : ∑ i : Fin k, |(n i : ℝ)| = (intL1Norm n : ℝ) := by
        rw [intL1Norm_def, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hsum_eq, div_self hn_pos.ne']
    obtain ⟨φ, hφ_ge⟩ := hmin _ ht_mem
    refine ⟨φ, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hφ_ge hn_pos.le
    have hsum_mul : (∑ i : Fin k, ((n i : ℝ) / (intL1Norm n : ℝ)) * Real.log ‖φ (u i : K)‖) *
        (intL1Norm n : ℝ) = ∑ i : Fin k, (n i : ℝ) * Real.log ‖φ (u i : K)‖ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn_pos.ne']
    rw [hsum_mul] at hmul
    have hexp := Real.exp_le_exp.mpr hmul; rw [Real.exp_sum] at hexp
    refine hexp.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
    have hpos_i : 0 < ‖φ (u i : K)‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr (Units.coe_ne_zero (u i)))
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hpos_i, mul_comm]

private lemma exists_pos_lyapunov_pow {K : Type*} [Field K] [NumberField K] {k : ℕ}
    (hk : 1 ≤ k) {α : Fin k → K} (hα_ne : ∀ i, α i ≠ 0) (hα_int : ∀ i, IsIntegral ℤ (α i))
    (hno_rel : ∀ n : Fin k → ℤ, n ≠ 0 → ∀ m : ℕ, 1 ≤ m →
      ∏ i : Fin k, α i ^ (m • n i) ≠ 1) :
    ∃ τ > 0, ∀ n : Fin k → ℕ, ∃ φ : K →+* ℂ,
      Real.exp (τ * (natL1Norm n : ℝ)) ≤ ∏ i : Fin k, ‖φ (α i)‖ ^ (n i) := by
  classical
  let Δ : Set (Fin k → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i : Fin k, t i = 1}
  have hsum_cont : Continuous (fun t : Fin k → ℝ ↦ ∑ i : Fin k, t i) := by fun_prop
  have hclosed : IsClosed Δ := by
    have heq : Δ = (⋂ i : Fin k, {t | 0 ≤ t i}) ∩ {t | ∑ i : Fin k, t i = 1} := by
      ext t; simp [Δ]
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq hsum_cont continuous_const)
  have hcomp : IsCompact Δ :=
    (isCompact_closedBall (0 : Fin k → ℝ) 1).of_isClosed_subset hclosed fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; rw [Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
      have hle := Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ i)
      linarith [ht.2]
  let i₀ : Fin k := ⟨0, hk⟩
  have hne : Δ.Nonempty := ⟨Pi.single i₀ 1,
    ⟨fun j ↦ by by_cases hj : j = i₀ <;> simp [hj], by simp⟩⟩
  have hpos_Δ : ∀ t ∈ Δ, ∃ φ : K →+* ℂ, 0 < ∑ i : Fin k, t i * Real.log ‖φ (α i)‖ := by
    intro t ht
    have ht_ne : t ≠ 0 := fun h0 ↦ by have h1 := ht.2; rw [h0] at h1; simp at h1
    by_cases hex_gt1 : ∃ i : Fin k, 0 < t i ∧ |Algebra.norm ℚ (α i)| ≠ 1
    · obtain ⟨j₀, htj₀, hnorm_ne1⟩ := hex_gt1
      have hsum_pos : 0 < ∑ φ : K →+* ℂ, (∑ i : Fin k, t i * Real.log ‖φ (α i)‖) := by
        rw [Finset.sum_comm]
        have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)),
            0 ≤ ∑ φ : K →+* ℂ, t i * Real.log ‖φ (α i)‖ := fun i _ ↦ by
          rw [← Finset.mul_sum, sum_log_norm_embeddings_eq_log_abs_norm (hα_ne i)]
          obtain ⟨N, hN0, hN_eq⟩ := abs_norm_int_eq (hα_int i) (hα_ne i)
          have hge1 : (1 : ℝ) ≤ |(Algebra.norm ℚ (α i) : ℝ)| := by
            rw [← Rat.cast_abs, ← hN_eq]; exact_mod_cast Int.one_le_abs hN0
          exact mul_nonneg (ht.1 i) (Real.log_nonneg hge1)
        have hterm_pos : 0 < ∑ φ : K →+* ℂ, t j₀ * Real.log ‖φ (α j₀)‖ := by
          rw [← Finset.mul_sum, sum_log_norm_embeddings_eq_log_abs_norm (hα_ne j₀)]
          obtain ⟨N, hN0, hN_eq⟩ := abs_norm_int_eq (hα_int j₀) (hα_ne j₀)
          have hN_ge1 := Int.one_le_abs hN0
          have hN_ne1 : |N| ≠ 1 := fun h1 ↦ hnorm_ne1 (by rw [← hN_eq, h1, Int.cast_one])
          have hge2 : (2 : ℝ) ≤ |(Algebra.norm ℚ (α j₀) : ℝ)| := by
            rw [← Rat.cast_abs, ← hN_eq]; exact_mod_cast (by omega : (2 : ℤ) ≤ |N|)
          exact mul_pos htj₀ (Real.log_pos (by linarith))
        exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn (Finset.mem_univ j₀))
      by_contra hle; push Not at hle
      have hle0 := Finset.sum_nonpos (s := (Finset.univ : Finset (K →+* ℂ))) fun φ _ ↦ hle φ
      linarith
    · push Not at hex_gt1
      let S : Set (Fin k) := {i | |Algebra.norm ℚ (α i)| = 1}
      have ht_zero_out : ∀ i : Fin k, i ∉ S → t i = 0 := fun i hi ↦ by
        by_contra hti_ne; exact hi (hex_gt1 i (lt_of_le_of_ne (ht.1 i) (Ne.symm hti_ne)))
      have hu_ex : ∀ i : S, IsUnit (mkRingOfIntegers (hα_int i.1)) := fun i ↦ by
        rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, mkRingOfIntegers_coe]
        exact i.2
      let u : S → (𝓞 K)ˣ := fun i ↦ (hu_ex i).unit
      have hu_coe : ∀ i : S, (u i : K) = α i.1 := fun i ↦ mkRingOfIntegers_coe (hα_int i.1)
      have hno_rel_S : ∀ c : S → ℤ, c ≠ 0 → ∀ m : ℕ, 1 ≤ m →
          ∏ i : S, (u i : K) ^ (m • c i) ≠ 1 := fun c hc m hm ↦ by
        let c_ext : Fin k → ℤ := fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0
        have hc_ext_ne : c_ext ≠ 0 := fun h0 ↦ hc <| funext fun i ↦ by
          simpa [c_ext, i.2] using congrFun h0 i.1
        have hprod_eq : ∏ i : S, (u i : K) ^ (m • c i) = ∏ j : Fin k, α j ^ (m • c_ext j) := by
          symm
          calc ∏ j : Fin k, α j ^ (m • c_ext j)
              = ∏ j ∈ Finset.univ.filter (· ∈ S), α j ^ (m • c_ext j) :=
                  (Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
                    have hjS : j ∉ S := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
                    simp [c_ext, hjS]).symm
            _ = ∏ i : S, (u i : K) ^ (m • c i) :=
                  Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
                    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                    (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
                    fun j hj ↦ by simp [c_ext, (Finset.mem_filter.mp hj).2, hu_coe]
        rw [hprod_eq]; exact hno_rel c_ext hc_ext_ne m hm
      let t_S : S → ℝ := fun i ↦ t i.1
      have ht_S_ne : t_S ≠ 0 := fun h0 ↦ ht_ne <| funext fun j ↦ by
        by_cases hj : j ∈ S
        · exact congrFun h0 ⟨j, hj⟩
        · exact ht_zero_out j hj
      obtain ⟨φ, hφ⟩ := exists_embedding_pos_of_units u hno_rel_S ht_S_ne
      refine ⟨φ, lt_of_lt_of_eq hφ ?_⟩
      symm
      calc ∑ j : Fin k, t j * Real.log ‖φ (α j)‖
          = ∑ j ∈ Finset.univ.filter (· ∈ S), t j * Real.log ‖φ (α j)‖ :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
                rw [ht_zero_out j (fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)),
                  zero_mul]).symm
        _ = ∑ i : S, t_S i * Real.log ‖φ (u i : K)‖ :=
              Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
                fun _ _ ↦ by simp [t_S, hu_coe]
  obtain ⟨τ, hτ_pos, hmin⟩ := exists_pos_min_maxLyap_on_compact α hcomp hne hpos_Δ
  refine ⟨τ, hτ_pos, fun n ↦ ?_⟩
  by_cases hn : natL1Norm n = 0
  · obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
    have hn0 : ∀ i : Fin k, n i = 0 := fun i ↦ by
      have hsum := hn; rw [natL1Norm_def, Finset.sum_eq_zero_iff] at hsum
      exact hsum i (Finset.mem_univ i)
    exact ⟨φ, by simp [hn, hn0]⟩
  · have hn_pos : 0 < (natL1Norm n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have ht_mem : (fun i ↦ (n i : ℝ) / (natL1Norm n : ℝ)) ∈ Δ :=
      ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hn_pos.le, by
        rw [← Finset.sum_div, ← Nat.cast_sum, ← natL1Norm_def, div_self hn_pos.ne']⟩
    obtain ⟨φ, hφ_ge⟩ := hmin _ ht_mem
    refine ⟨φ, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hφ_ge hn_pos.le
    have hsum_mul : (∑ i : Fin k, ((n i : ℝ) / (natL1Norm n : ℝ)) * Real.log ‖φ (α i)‖) *
        (natL1Norm n : ℝ) = ∑ i : Fin k, (n i : ℝ) * Real.log ‖φ (α i)‖ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn_pos.ne']
    rw [hsum_mul] at hmul
    have hexp := Real.exp_le_exp.mpr hmul; rw [Real.exp_sum] at hexp
    refine hexp.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
    have hpos_i : 0 < ‖φ (α i)‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr (hα_ne i))
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos_i, mul_comm]

end NumberFieldLyapunov

/-! ### 4. House Lower Bound and Invariant-Subspace Induction -/

section InvariantSubspaceInduction

open NumberField

private lemma exists_house_projection_bound {d : ℕ} {K : Type*} [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K ≤ d) (proj : (Fin d → ℚ) →ₗ[ℚ] K) :
    ∃ D : ℕ, 0 < D ∧ ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      (∀ m : Fin d → ℤ, IsIntegral ℤ ((D : K) * proj (fun r ↦ (m r : ℚ)))) ∧
      (∀ m : Fin d → ℤ, ∀ φ : K →+* ℂ,
        ‖φ ((D : K) * proj (fun r ↦ (m r : ℚ)))‖ ≤ C₁ * (intL1Norm m : ℝ)) ∧
      (∀ m : Fin d → ℤ, proj (fun r ↦ (m r : ℚ)) ≠ 0 → ∀ φ : K →+* ℂ,
        C₁ ^ (-(d : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) ≤
          ‖φ ((D : K) * proj (fun r ↦ (m r : ℚ)))‖) := by
  have hint_Q : ∀ r : Fin d, ∃ n : ℕ, 0 < n ∧
      IsIntegral ℤ ((n : K) * proj (Pi.single r 1)) := fun r ↦ by
    obtain ⟨m₀, hm₀⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors ℤ) (proj (Pi.single r 1))
      (Algebra.IsIntegral.isIntegral (R := ℚ) (proj (Pi.single r 1)))
    have hm₀_ne : (m₀ : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m₀.2
    refine ⟨(m₀ : ℤ).natAbs, Int.natAbs_pos.mpr hm₀_ne, ?_⟩
    rw [Submonoid.smul_def, zsmul_eq_mul] at hm₀
    rcases Int.natAbs_eq (m₀ : ℤ) with hpos | hneg
    · have hcast : ((m₀ : ℤ) : K) = (((m₀ : ℤ).natAbs : ℕ) : K) := by
        conv_lhs => rw [hpos]; rw [Int.cast_natCast]
      rwa [← hcast]
    · have hcast : ((m₀ : ℤ) : K) = -(((m₀ : ℤ).natAbs : ℕ) : K) := by
        conv_lhs => rw [hneg]; rw [Int.cast_neg, Int.cast_natCast]
      have hneg_int := hm₀.neg; rwa [hcast, neg_mul, neg_neg] at hneg_int
  let n_r : Fin d → ℕ := fun r ↦ (hint_Q r).choose
  let D : ℕ := ∏ r : Fin d, n_r r
  have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ (hint_Q r).choose_spec.1
  have hγ_int : ∀ r : Fin d, IsIntegral ℤ ((D : K) * proj (Pi.single r 1)) := fun r ↦ by
    have hdvd : n_r r ∣ D := Finset.dvd_prod_of_mem n_r (Finset.mem_univ r)
    rcases hdvd with ⟨q_r, hq_r⟩
    have heq : (D : K) * proj (Pi.single r 1) =
        ((q_r : ℤ) : K) * ((n_r r : K) * proj (Pi.single r 1)) := by
      rw [hq_r, Nat.cast_mul, Int.cast_natCast]; ring
    rw [heq]; exact IsIntegral.mul (isIntegral_intCast (R := ℤ) (q_r : ℤ)) (hint_Q r).choose_spec.2
  let C₁ : ℝ := 1 + ∑ r : Fin d, house ((D : K) * proj (Pi.single r 1))
  have hC₁_ge1 : 1 ≤ C₁ := by
    have hnn : 0 ≤ ∑ r : Fin d, house ((D : K) * proj (Pi.single r 1)) :=
      Finset.sum_nonneg fun r _ ↦ house_nonneg _
    dsimp [C₁]; linarith
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  have hlin : ∀ m : Fin d → ℤ, (D : K) * proj (fun r ↦ (m r : ℚ)) =
      ∑ r : Fin d, (m r : K) * ((D : K) * proj (Pi.single r 1)) := fun m ↦ by
    have hvec : (fun r : Fin d ↦ (m r : ℚ)) = ∑ r : Fin d, (m r : ℚ) • Pi.single r (1 : ℚ) := by
      ext r; simp [Pi.single_apply]
    rw [hvec, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, Algebra.smul_def, eq_ratCast, Rat.cast_intCast]; ring
  have hβ_int : ∀ m : Fin d → ℤ, IsIntegral ℤ ((D : K) * proj (fun r ↦ (m r : ℚ))) := fun m ↦ by
    rw [hlin m]
    exact IsIntegral.sum _ fun r _ ↦ IsIntegral.mul (isIntegral_intCast (R := ℤ) (m r)) (hγ_int r)
  have hhouse_le : ∀ m : Fin d → ℤ,
      house ((D : K) * proj (fun r ↦ (m r : ℚ))) ≤ C₁ * (intL1Norm m : ℝ) := fun m ↦ by
    rw [hlin m]
    calc house (∑ r : Fin d, (m r : K) * ((D : K) * proj (Pi.single r 1)))
        ≤ ∑ r : Fin d, house ((m r : K) * ((D : K) * proj (Pi.single r 1))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ r : Fin d, house (m r : K) * house ((D : K) * proj (Pi.single r 1)) :=
          Finset.sum_le_sum fun r _ ↦ house_mul_le _ _
      _ = ∑ r : Fin d, |(m r : ℝ)| * house ((D : K) * proj (Pi.single r 1)) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [house_intCast, Int.cast_abs]
      _ ≤ ∑ r : Fin d, (intL1Norm m : ℝ) * house ((D : K) * proj (Pi.single r 1)) := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact_mod_cast natAbs_le_intL1Norm m r
      _ = (∑ r : Fin d, house ((D : K) * proj (Pi.single r 1))) * (intL1Norm m : ℝ) := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ C₁ * (intL1Norm m : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (Nat.cast_nonneg _)
  refine ⟨D, hD_pos, C₁, hC₁_ge1, hβ_int,
    fun m φ ↦ (norm_embedding_le_house _ φ).trans (hhouse_le m),
    fun m hπ_ne φ ↦ ?_⟩
  set β : K := (D : K) * proj (fun r ↦ (m r : ℚ))
  have hβ_ne : β ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') hπ_ne
  have hm_ne : m ≠ 0 := fun h0 ↦ hπ_ne <| by
    have hvec0 : (fun r : Fin d ↦ (m r : ℚ)) = 0 := by ext r; simp [h0]
    rw [hvec0, map_zero]
  have hm_pos : (0 : ℝ) < (intL1Norm m : ℝ) :=
    lt_of_lt_of_le zero_lt_one (by exact_mod_cast intL1Norm_pos_iff.mpr hm_ne)
  obtain ⟨N_β, hN_β0, hN_β_eq⟩ := abs_norm_int_eq (hβ_int m) hβ_ne
  have hnorm_ge1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ β‖ := by
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs, ← hN_β_eq]
    exact_mod_cast Int.one_le_abs hN_β0
  have hpow_le : house β ^ (Module.finrank ℚ K - 1) ≤ (C₁ * (intL1Norm m : ℝ)) ^ d :=
    (pow_le_pow_right₀ (one_le_house_of_isIntegral (hβ_int m) hβ_ne) (by omega)).trans
      (pow_le_pow_left₀ (house_nonneg β) (hhouse_le m) d)
  have h1_le : 1 ≤ ‖φ β‖ * (C₁ * (intL1Norm m : ℝ)) ^ d :=
    hnorm_ge1.trans ((norm_norm_le_norm_mul_house_pow β φ).trans
      (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)))
  have hbase_pos : 0 < C₁ * (intL1Norm m : ℝ) := mul_pos hC₁_pos hm_pos
  rw [← Real.mul_rpow hC₁_pos.le hm_pos.le, Real.rpow_neg hbase_pos.le, Real.rpow_natCast]
  exact (inv_le_iff_one_le_mul₀' (pow_pos hbase_pos d)).mpr (by rwa [mul_comm])

private lemma exists_maximal_proper_invariant {d : ℕ}
    {S : Subalgebra ℚ (Matrix (Fin d) (Fin d) ℚ)} {V : Submodule ℚ (Fin d → ℚ)}
    (hV_pos : 0 < Module.finrank ℚ V) :
    ∃ U : Submodule ℚ (Fin d → ℚ), U < V ∧ (∀ a : S, ∀ u ∈ U, a.1 *ᵥ u ∈ U) ∧
      ∀ U' : Submodule ℚ (Fin d → ℚ), U < U' → U' ≤ V →
        (∀ a : S, ∀ u ∈ U', a.1 *ᵥ u ∈ U') → U' = V := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ U : Submodule ℚ (Fin d → ℚ),
    U < V ∧ (∀ a : S, ∀ u ∈ U, a.1 *ᵥ u ∈ U) ∧ Module.finrank ℚ U = m
  let validDims : Finset ℕ := (Finset.range (Module.finrank ℚ V)).filter P
  have h0_mem : 0 ∈ validDims := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hV_pos, ⊥, bot_lt_iff_ne_bot.mpr fun hbot ↦ by
      rw [hbot, finrank_bot] at hV_pos; exact lt_irrefl 0 hV_pos,
      fun a u hu ↦ by rw [(Submodule.mem_bot ℚ).mp hu, Matrix.mulVec_zero]; exact zero_mem _,
      finrank_bot ℚ _⟩
  have hm_mem : validDims.max' ⟨0, h0_mem⟩ ∈ validDims := validDims.max'_mem ⟨0, h0_mem⟩
  rcases (Finset.mem_filter.mp hm_mem).2 with ⟨U, hUV, hU_inv, hU_dim⟩
  refine ⟨U, hUV, hU_inv, fun U' hUU' hU'V hU'_inv ↦ ?_⟩
  by_contra hne
  have hU'_lt : U' < V := lt_of_le_of_ne hU'V hne
  have hdim_lt1 := Submodule.finrank_lt_finrank_of_lt hUU'
  have hle_max := validDims.le_max' (Module.finrank ℚ U') <| Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Submodule.finrank_lt_finrank_of_lt hU'_lt), U', hU'_lt, hU'_inv, rfl⟩
  omega

private structure FieldCarrier (Q : Type*) where
  val : Q

private def fieldCarrier_equiv (Q : Type*) : FieldCarrier Q ≃ Q where
  toFun x := x.val
  invFun y := ⟨y⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private lemma exists_simple_subquotient_numberField_aux {d k : ℕ}
    {B : Fin k → Matrix (Fin d) (Fin d) ℚ}
    {U V : Submodule ℚ (Fin d → ℚ)} (hUV : U < V)
    (hU_inv : ∀ a : dualAlg B, ∀ u ∈ U, a.1 *ᵥ u ∈ U)
    (hV_inv : ∀ a : dualAlg B, ∀ v ∈ V, a.1 *ᵥ v ∈ V)
    (hmax : ∀ U' : Submodule ℚ (Fin d → ℚ), U < U' → U' ≤ V →
      (∀ a : dualAlg B, ∀ u ∈ U', a.1 *ᵥ u ∈ U') → U' = V)
    {K : Type} [Field K] (ψ : dualAlg B →+* K) (hψ_surj : Function.Surjective ψ)
    {v₀ : Fin d → ℚ} (hv₀V : v₀ ∈ V) (hv₀U : v₀ ∉ U)
    (hker : ∀ a : dualAlg B, ψ a = 0 ↔ a.1 *ᵥ v₀ ∈ U) :
    ∃ (_ : NumberField K) (proj : (Fin d → ℚ) →ₗ[ℚ] K),
      Module.finrank ℚ K ≤ d ∧
      (∀ v ∈ V, v ∉ U → proj v ≠ 0) ∧
      (∀ a : dualAlg B, ∀ v ∈ V, proj (a.1 *ᵥ v) = ψ a * proj v) ∧
      (∀ a : dualAlg B, ψ a = 0 → ∀ v ∈ V, a.1 *ᵥ v ∈ U) := by
  classical
  let orbitSub : (Fin d → ℚ) → Submodule ℚ (Fin d → ℚ) := fun w ↦
    { carrier := {u | ∃ a : dualAlg B, u = a.1 *ᵥ w}
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (Matrix.add_mulVec a.1 b.1 w).symm⟩
      zero_mem' := ⟨0, (Matrix.zero_mulVec w).symm⟩
      smul_mem' := by
        rintro q _ ⟨a, rfl⟩
        exact ⟨q • a, by change q • (a.1 *ᵥ w) = (q • a.1) *ᵥ w; rw [Matrix.smul_mulVec]⟩ }
  have hsup_eq_V : U ⊔ orbitSub v₀ = V := by
    refine hmax (U ⊔ orbitSub v₀)
      (lt_of_le_of_ne le_sup_left fun heq ↦
        hv₀U (heq ▸ Submodule.mem_sup_right ⟨1, (Matrix.one_mulVec v₀).symm⟩))
      (sup_le hUV.le (by rintro _ ⟨a, rfl⟩; exact hV_inv a v₀ hv₀V)) ?_
    intro a u hu; rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, _, ⟨b, rfl⟩, rfl⟩
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hU_inv a u₁ hu₁))
      (Submodule.mem_sup_right ⟨a * b, by change a.1 *ᵥ (b.1 *ᵥ v₀) = (a.1 * b.1) *ᵥ v₀; simp⟩)
  have instCharZero : CharZero K := charZero_of_inj_zero fun n hn ↦ by
    by_contra hn0
    have h1 : ψ (algebraMap ℚ (dualAlg B) (n : ℚ)⁻¹ * (n : dualAlg B)) = 0 := by
      rw [map_mul, map_natCast, hn, mul_zero]
    have h2 : algebraMap ℚ (dualAlg B) (n : ℚ)⁻¹ * (n : dualAlg B) = 1 := Subtype.ext <| by
      change (algebraMap ℚ (Matrix (Fin d) (Fin d) ℚ) (n : ℚ)⁻¹) *
        (n : Matrix (Fin d) (Fin d) ℚ) = 1
      rw [← map_natCast (algebraMap ℚ (Matrix (Fin d) (Fin d) ℚ)) n, ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), map_one]
    rw [h2, map_one] at h1; exact one_ne_zero h1
  let ψ_lin : dualAlg B →ₗ[ℚ] K :=
    { toFun := ψ, map_add' := ψ.map_add,
      map_smul' := fun q a ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap ψ q,
          Algebra.smul_def] }
  let ev_Q : dualAlg B →ₗ[ℚ] (Fin d → ℚ) ⧸ U :=
    { toFun := fun a ↦ Submodule.Quotient.mk (a.1 *ᵥ v₀)
      map_add' := fun a b ↦ by
        change Submodule.Quotient.mk ((a.1 + b.1) *ᵥ v₀) = _
        rw [Matrix.add_mulVec, Submodule.Quotient.mk_add]
      map_smul' := fun q a ↦ by
        change Submodule.Quotient.mk ((q • a.1) *ᵥ v₀) = _
        rw [Matrix.smul_mulVec, Submodule.Quotient.mk_smul, RingHom.id_apply] }
  have hker_eq : LinearMap.ker ψ_lin = LinearMap.ker ev_Q := by
    ext a; simp only [LinearMap.mem_ker, ψ_lin, ev_Q, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero]; exact hker a
  let e_K_range : K ≃ₗ[ℚ] LinearMap.range ev_Q :=
    (ψ_lin.quotKerEquivOfSurjective hψ_surj).symm.trans <|
      (Submodule.quotEquivOfEq _ _ hker_eq).trans ev_Q.quotKerEquivRange
  have instFD : FiniteDimensional ℚ K := FiniteDimensional.of_injective
    ((LinearMap.range ev_Q).subtype.comp e_K_range.toLinearMap)
    ((Submodule.subtype_injective _).comp e_K_range.injective)
  have instNF : NumberField K := { to_charZero := instCharZero, to_finiteDimensional := instFD }
  have hdim_K : Module.finrank ℚ K ≤ d :=
    e_K_range.finrank_eq.trans_le <|
      (Submodule.finrank_le _).trans <|
        (Submodule.finrank_quotient_le U).trans_eq (Module.finrank_fin_fun ℚ)
  have hV_le_range : ∀ v ∈ V, U.mkQ v ∈ LinearMap.range ev_Q := fun v hv ↦ by
    rw [← hsup_eq_V] at hv; rcases Submodule.mem_sup.mp hv with ⟨u, hu, _, ⟨a, rfl⟩, rfl⟩
    rw [map_add, U.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu, zero_add]; exact ⟨a, rfl⟩
  obtain ⟨g_proj, hg_proj⟩ := (LinearMap.range ev_Q).subtype.exists_leftInverse_of_injective
    (LinearMap.range ev_Q).ker_subtype
  let proj : (Fin d → ℚ) →ₗ[ℚ] K := e_K_range.symm.toLinearMap.comp (g_proj.comp U.mkQ)
  have hπ_ev : ∀ a : dualAlg B, proj (a.1 *ᵥ v₀) = ψ a := fun a ↦ by
    have hg_apply := LinearMap.congr_fun hg_proj ⟨ev_Q a, ⟨a, rfl⟩⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hg_apply
    have hproj_eq : proj (a.1 *ᵥ v₀) = e_K_range.symm ⟨ev_Q a, ⟨a, rfl⟩⟩ := by
      change e_K_range.symm (g_proj ((LinearMap.range ev_Q).subtype ⟨ev_Q a, ⟨a, rfl⟩⟩)) = _
      rw [hg_apply]
    rw [hproj_eq]; apply e_K_range.injective; rw [e_K_range.apply_symm_apply]; symm
    have hsymm : (ψ_lin.quotKerEquivOfSurjective hψ_surj).symm (ψ_lin a) =
        Submodule.Quotient.mk a :=
      (ψ_lin.quotKerEquivOfSurjective hψ_surj).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    change ev_Q.quotKerEquivRange (Submodule.quotEquivOfEq _ _ hker_eq
      ((ψ_lin.quotKerEquivOfSurjective hψ_surj).symm (ψ_lin a))) = _
    rw [hsymm]; rfl
  have hπ_zero_U : ∀ u ∈ U, proj u = 0 := fun u hu ↦ by
    change e_K_range.symm (g_proj (Submodule.Quotient.mk u)) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hu, map_zero, map_zero]
  have hπ_ne_zero : ∀ v ∈ V, v ∉ U → proj v ≠ 0 := fun v hvV hvU hπ0 ↦ by
    let y : LinearMap.range ev_Q := ⟨U.mkQ v, hV_le_range v hvV⟩
    have hg_y := LinearMap.congr_fun hg_proj y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hg_y
    have hπ_eq : proj v = e_K_range.symm y := by
      change e_K_range.symm (g_proj ((LinearMap.range ev_Q).subtype y)) = e_K_range.symm y
      rw [hg_y]
    rw [hπ_eq] at hπ0
    have hy0 : y = 0 := e_K_range.symm.injective (hπ0.trans (map_zero _).symm)
    exact hvU ((Submodule.Quotient.mk_eq_zero U).mp (congrArg Subtype.val hy0))
  have hπ_equiv : ∀ a : dualAlg B, ∀ v ∈ V, proj (a.1 *ᵥ v) = ψ a * proj v := fun a v hvV ↦ by
    rw [← hsup_eq_V] at hvV; rcases Submodule.mem_sup.mp hvV with ⟨u, hu, _, ⟨b, rfl⟩, rfl⟩
    rw [Matrix.mulVec_add, map_add, map_add, hπ_zero_U u hu, zero_add,
      hπ_zero_U (a.1 *ᵥ u) (hU_inv a u hu), zero_add,
      Matrix.mulVec_mulVec, show a.1 * b.1 = (a * b).1 from rfl, hπ_ev (a * b), hπ_ev b, map_mul]
  refine ⟨instNF, proj, hdim_K, hπ_ne_zero, hπ_equiv, fun a ha0 v hvV ↦ ?_⟩
  by_contra hnotU
  have hne := hπ_ne_zero (a.1 *ᵥ v) (hV_inv a v hvV) hnotU
  rw [hπ_equiv a v hvV, ha0, zero_mul] at hne; exact hne rfl

private lemma exists_simple_subquotient_numberField {d k : ℕ}
    {B : Fin k → Matrix (Fin d) (Fin d) ℚ}
    (hcomm : Pairwise fun i j ↦ Commute (B i) (B j))
    {U V : Submodule ℚ (Fin d → ℚ)} (hUV : U < V)
    (hU_inv : ∀ a : dualAlg B, ∀ u ∈ U, a.1 *ᵥ u ∈ U)
    (hV_inv : ∀ a : dualAlg B, ∀ v ∈ V, a.1 *ᵥ v ∈ V)
    (hmax : ∀ U' : Submodule ℚ (Fin d → ℚ), U < U' → U' ≤ V →
      (∀ a : dualAlg B, ∀ u ∈ U', a.1 *ᵥ u ∈ U') → U' = V) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (ψ : dualAlg B →+* K) (proj : (Fin d → ℚ) →ₗ[ℚ] K),
      Module.finrank ℚ K ≤ d ∧
      (∀ v ∈ V, v ∉ U → proj v ≠ 0) ∧
      (∀ a : dualAlg B, ∀ v ∈ V, proj (a.1 *ᵥ v) = ψ a * proj v) ∧
      (∀ a : dualAlg B, ψ a = 0 → ∀ v ∈ V, a.1 *ᵥ v ∈ U) := by
  classical
  let instComm : CommRing (dualAlg B) := dualAlgCommRing hcomm
  obtain ⟨v₀, hv₀V, hv₀U⟩ : ∃ v₀ ∈ V, v₀ ∉ U := Set.not_subset.mp (not_le_of_gt hUV)
  let orbitSub : (Fin d → ℚ) → Submodule ℚ (Fin d → ℚ) := fun w ↦
    { carrier := {u | ∃ a : dualAlg B, u = a.1 *ᵥ w}
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (Matrix.add_mulVec a.1 b.1 w).symm⟩
      zero_mem' := ⟨0, (Matrix.zero_mulVec w).symm⟩
      smul_mem' := by
        rintro q _ ⟨a, rfl⟩
        exact ⟨q • a, by change q • (a.1 *ᵥ w) = (q • a.1) *ᵥ w; rw [Matrix.smul_mulVec]⟩ }
  have horbit_eq_V : ∀ w ∈ V, w ∉ U → U ⊔ orbitSub w = V := fun w hwV hwU ↦ by
    refine hmax (U ⊔ orbitSub w)
      (lt_of_le_of_ne le_sup_left fun heq ↦
        hwU (heq ▸ Submodule.mem_sup_right ⟨1, (Matrix.one_mulVec w).symm⟩))
      (sup_le hUV.le (by rintro _ ⟨a, rfl⟩; exact hV_inv a w hwV)) ?_
    intro a u hu; rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, _, ⟨b, rfl⟩, rfl⟩
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hU_inv a u₁ hu₁))
      (Submodule.mem_sup_right ⟨a * b, by change a.1 *ᵥ (b.1 *ᵥ w) = (a.1 * b.1) *ᵥ w; simp⟩)
  let I : Ideal (dualAlg B) :=
    { carrier := {a | a.1 *ᵥ v₀ ∈ U}
      add_mem' := fun {a b} ha hb ↦ by
        change (a.1 + b.1) *ᵥ v₀ ∈ U; rw [Matrix.add_mulVec]; exact U.add_mem ha hb
      zero_mem' := by change (0 : Matrix _ _ _) *ᵥ v₀ ∈ U; simp
      smul_mem' := fun c {a} ha ↦ by
        change (c.1 * a.1) *ᵥ v₀ ∈ U; rw [← Matrix.mulVec_mulVec]; exact hU_inv c _ ha }
  have hI_max : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hv₀U (by change (1 : Matrix _ _ _) *ᵥ v₀ ∈ U at h1; simpa using h1),
      fun J x hIJ hxI hxJ ↦ ?_⟩
    have hv₀_mem : v₀ ∈ U ⊔ orbitSub (x.1 *ᵥ v₀) :=
      (horbit_eq_V (x.1 *ᵥ v₀) (hV_inv x v₀ hv₀V) hxI).symm ▸ hv₀V
    rcases Submodule.mem_sup.mp hv₀_mem with ⟨u₁, hu₁, _, ⟨a, rfl⟩, hv₀_eq⟩
    have hmem_I : (1 - a * x : dualAlg B) ∈ I := by
      change (1 - a.1 * x.1) *ᵥ v₀ ∈ U
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        (congrArg (· - a.1 *ᵥ (x.1 *ᵥ v₀)) hv₀_eq.symm).trans
          (add_sub_cancel_right u₁ (a.1 *ᵥ (x.1 *ᵥ v₀)))]
      exact hu₁
    rw [show (1 : dualAlg B) = (1 - a * x) + a * x by ring]
    exact J.add_mem (hIJ hmem_I) (J.mul_mem_left a hxJ)
  let instFieldQ : Field (dualAlg B ⧸ I) := Ideal.Quotient.field I
  let K : Type := FieldCarrier (dualAlg B ⧸ I)
  let eK : K ≃ (dualAlg B ⧸ I) := fieldCarrier_equiv (dualAlg B ⧸ I)
  let instFieldK : Field K := eK.field
  let eRing : (dualAlg B ⧸ I) ≃+* K := eK.ringEquiv.symm
  let ψ : dualAlg B →+* K := eRing.toRingHom.comp (Ideal.Quotient.mk I)
  have hψ_surj : Function.Surjective ψ := eRing.surjective.comp Ideal.Quotient.mk_surjective
  have hker : ∀ a : dualAlg B, ψ a = 0 ↔ a.1 *ᵥ v₀ ∈ U := fun a ↦ by
    change eRing (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
    rw [map_eq_zero_iff eRing eRing.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨instNF, proj, hdim_K, hπ_ne_zero, hπ_equiv, hψ_zero_imp⟩ :=
    exists_simple_subquotient_numberField_aux hUV hU_inv hV_inv hmax ψ hψ_surj hv₀V hv₀U hker
  exact ⟨K, instFieldK, instNF, ψ, proj, hdim_K, hπ_ne_zero, hπ_equiv, hψ_zero_imp⟩

end InvariantSubspaceInduction

/-! ### 5. Unconditional Dual-Orbit Lower Bounds -/

section MainOrbitBounds

private lemma isIntegral_map_ringHom {S K : Type*} [Ring S] [Algebra ℤ S] [Field K]
    (ψ : S →+* K) {a : S} (ha : IsIntegral ℤ a) : IsIntegral ℤ (ψ a) :=
  ha.map_of_comp_eq (RingHom.id ℤ) ψ (RingHom.ext fun z ↦ by simp)

private lemma commute_ratDualGL_val {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) (hcomm : Pairwise fun i j ↦ Commute (T i) (T j)) :
    Pairwise fun i j ↦ Commute (ratDualGL (hT i)).val (ratDualGL (hT j)).val :=
  fun i j hij ↦ show (ratDualGL (hT i)).val * (ratDualGL (hT j)).val =
      (ratDualGL (hT j)).val * (ratDualGL (hT i)).val by
    rw [ratDualGL_val, ratDualGL_val, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.transpose_mul, ← Matrix.transpose_mul, (hcomm hij).eq]

private lemma dualAlg_units_and_list_prod {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) :
    let B : Fin k → Matrix (Fin d) (Fin d) ℚ := fun i ↦ (ratDualGL (hT i)).val
    ∃ b : Fin k → (dualAlg B)ˣ,
      (∀ i : Fin k, (b i : dualAlg B).1 = B i) ∧
      (∀ i : Fin k, IsIntegral ℤ (b i : dualAlg B)) ∧
      (∀ n : Fin k → ℤ,
        (((List.ofFn fun i : Fin k ↦ b i ^ n i).prod : (dualAlg B)ˣ) : dualAlg B).1 =
          (multiRatDualGL hT n).val) := by
  intro B
  have hB_mem : ∀ i : Fin k, B i ∈ dualAlg B := fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩
  have hB_det : ∀ i : Fin k, (B i).det ≠ 0 := fun i ↦ by
    have hmap : (B i).det = ((T i)ᵀ.det : ℚ) := by
      simpa [B] using (RingHom.map_det (Int.castRingHom ℚ) (T i)ᵀ).symm
    rw [hmap, Matrix.det_transpose]; exact Int.cast_ne_zero.mpr (hT i)
  let b : Fin k → (dualAlg B)ˣ := fun i ↦
    { val := ⟨B i, hB_mem i⟩
      inv := ⟨(B i)⁻¹, nonsing_inv_mem_adjoin (hB_det i) (hB_mem i)⟩
      val_inv := Subtype.ext (Matrix.mul_nonsing_inv (B i) (isUnit_iff_ne_zero.mpr (hB_det i)))
      inv_val := Subtype.ext (Matrix.nonsing_inv_mul (B i) (isUnit_iff_ne_zero.mpr (hB_det i))) }
  refine ⟨b, fun _ ↦ rfl, fun i ↦ isIntegral_int_subalgebra_matrix (T i)ᵀ (hB_mem i), fun n ↦ ?_⟩
  let f : (dualAlg B)ˣ →* GL (Fin d) ℚ := Units.map (dualAlg B).val.toMonoidHom
  have hf_list : f (List.ofFn fun i : Fin k ↦ b i ^ n i).prod = multiRatDualGL hT n := by
    rw [map_list_prod, multiRatDualGL_def]
    congr 1; apply List.ext_getElem (by simp); intro j hj _
    simp only [List.getElem_map, List.getElem_ofFn]
    set i : Fin k := ⟨j, by simpa using hj⟩
    have hbi : f (b i) = ratDualGL (hT i) := Units.ext rfl
    rw [f.map_zpow, hbi]
  exact congrArg Units.val hf_list

private lemma ringHom_map_units_list_ofFn_zpow {R K : Type*} [Ring R] [Field K] {k : ℕ}
    (ψ : R →+* K) (b : Fin k → Rˣ) (n : Fin k → ℤ) :
    ψ (((List.ofFn fun i : Fin k ↦ b i ^ n i).prod : Rˣ) : R) =
      ∏ i : Fin k, ψ (b i : R) ^ n i := by
  have hcoe : ∀ l : List Rˣ, ψ ((l.prod : Rˣ) : R) = (l.map fun u : Rˣ ↦ ψ (u : R)).prod :=
    fun l ↦ by
      induction l with
      | nil => simp
      | cons u t ih =>
        rw [List.prod_cons, Units.val_mul, map_mul, ih, List.map_cons, List.prod_cons]
  rw [hcoe, Fin.prod_univ_def]
  congr 1; apply List.ext_getElem (by simp); intro j hj _
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange]
  set i : Fin k := ⟨j, by simpa using hj⟩
  let f : Rˣ →* Kˣ := Units.map ψ.toMonoidHom
  have h1 : (f (b i ^ n i) : K) = ((f (b i) ^ n i : Kˣ) : K) :=
    congrArg Units.val (f.map_zpow (b i) (n i))
  exact h1.trans (Units.val_zpow_eq_zpow_val (f (b i)) (n i))

private lemma mulVec_map_intCast_rat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) :
    (M.map (Int.castRingHom ℚ)) *ᵥ (fun r ↦ (v r : ℚ)) = fun r ↦ ((M *ᵥ v) r : ℚ) := by
  ext r; simp [Matrix.mulVec, dotProduct]

private lemma no_torsion_relation_on_subquotient {d k : ℕ}
    {T : Fin k → Matrix (Fin d) (Fin d) ℤ} (hT : ∀ i : Fin k, (T i).det ≠ 0)
    (hno_fix : ∀ n : Fin k → ℤ, n ≠ 0 → ∀ v : Fin d → ℚ, v ≠ 0 →
      (multiRatDualGL hT n).val *ᵥ v ≠ v)
    {B : Fin k → Matrix (Fin d) (Fin d) ℚ}
    {b : Fin k → (dualAlg B)ˣ}
    (hb_prod : ∀ n : Fin k → ℤ,
      (((List.ofFn fun i : Fin k ↦ b i ^ n i).prod : (dualAlg B)ˣ) : dualAlg B).1 =
        (multiRatDualGL hT n).val)
    {U V : Submodule ℚ (Fin d → ℚ)} (hUV : U < V)
    {K : Type} [Field K] (ψ : dualAlg B →+* K)
    (hψ_zero_imp : ∀ a : dualAlg B, ψ a = 0 → ∀ v ∈ V, a.1 *ᵥ v ∈ U) :
    ∀ n : Fin k → ℤ, n ≠ 0 → ∀ m : ℕ, 1 ≤ m →
      ∏ i : Fin k, ψ (b i : dualAlg B) ^ (m • n i) ≠ 1 := by
  classical
  intro n hn m hm hrel
  have hmn_ne : m • n ≠ 0 := fun h0 ↦ hn <| funext fun i ↦ by
    have hi : (m : ℤ) * n i = 0 := by simpa [nsmul_eq_mul] using congrFun h0 i
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  let u_mn : (dualAlg B)ˣ := (List.ofFn fun i : Fin k ↦ b i ^ (m • n i)).prod
  have hψ_u : ψ (u_mn : dualAlg B) = 1 :=
    (ringHom_map_units_list_ofFn_zpow ψ b (m • n)).trans hrel
  let a : dualAlg B := (u_mn : dualAlg B) - 1
  have ha_maps : ∀ v ∈ V, a.1 *ᵥ v ∈ U :=
    hψ_zero_imp a (by rw [map_sub, hψ_u, map_one, sub_self])
  let f_VU : V →ₗ[ℚ] U :=
    { toFun := fun v ↦ ⟨a.1 *ᵥ v.1, ha_maps v.1 v.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (Matrix.mulVec_add a.1 v₁.1 v₂.1)
      map_smul' := fun q v ↦ Subtype.ext (Matrix.mulVec_smul a.1 q v.1) }
  have hdim_lt := Submodule.finrank_lt_finrank_of_lt hUV
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker f_VU) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f_VU
    have hle := Submodule.finrank_le (LinearMap.range f_VU)
    omega
  have hker_ne_bot : LinearMap.ker f_VU ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hw1_ne : w.1 ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
  have ha_w : a.1 *ᵥ w.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw_ker)
  have hfix : (multiRatDualGL hT (m • n)).val *ᵥ w.1 = w.1 := by
    rw [← hb_prod (m • n)]
    change (u_mn : dualAlg B).1 *ᵥ w.1 = w.1
    have hsub0 : ((u_mn : dualAlg B).1 - 1) *ᵥ w.1 = 0 := ha_w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsub0
    exact sub_eq_zero.mp hsub0
  exact hno_fix (m • n) hmn_ne w.1 hw1_ne hfix

private lemma orbit_lower_bound_of_subquotient_lyapunov {d : ℕ} {ι : Type*}
    {M : ι → Matrix (Fin d) (Fin d) ℤ} {norm_n : ι → ℕ}
    {S : Subalgebra ℚ (Matrix (Fin d) (Fin d) ℚ)}
    (b_act : ι → S)
    (hact_eq : ∀ n : ι, (b_act n).1 = (M n)ᵀ.map (Int.castRingHom ℚ))
    {U V : Submodule ℚ (Fin d → ℚ)}
    {K : Type} [Field K] [NumberField K] (ψ : S →+* K) (proj : (Fin d → ℚ) →ₗ[ℚ] K)
    (hdim_K : Module.finrank ℚ K ≤ d)
    (hπ_ne : ∀ v ∈ V, v ∉ U → proj v ≠ 0)
    (hπ_eq : ∀ a : S, ∀ v ∈ V, proj (a.1 *ᵥ v) = ψ a * proj v)
    {c_U τ_U τ_W : ℝ} (hc_U : 0 < c_U) (hτ_U : 0 < τ_U) (hτ_W : 0 < τ_W)
    (hlyap : ∀ n : ι, ∃ φ : K →+* ℂ, Real.exp (τ_W * (norm_n n : ℝ)) ≤ ‖φ (ψ (b_act n))‖)
    (hbd_U : ∀ n : ι, ∀ m : Fin d → ℤ, m ≠ 0 → (fun s ↦ (m s : ℚ)) ∈ U →
      c_U * Real.exp (τ_U * (norm_n n : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) ≤
        (intL1Norm ((M n)ᵀ *ᵥ m) : ℝ)) :
    ∃ c₀ > 0, ∃ τ > 0, ∀ n : ι, ∀ m : Fin d → ℤ, m ≠ 0 → (fun s ↦ (m s : ℚ)) ∈ V →
      c₀ * Real.exp (τ * (norm_n n : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) ≤
        (intL1Norm ((M n)ᵀ *ᵥ m) : ℝ) := by
  obtain ⟨D, _, C₁, hC₁_ge1, _, hβ_upper, hβ_lower⟩ := exists_house_projection_bound hdim_K proj
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  let c_W : ℝ := C₁⁻¹ * C₁ ^ (-(d : ℝ))
  have hc_W : 0 < c_W := mul_pos (inv_pos.mpr hC₁_pos) (Real.rpow_pos_of_pos hC₁_pos _)
  refine ⟨min c_U c_W, lt_min hc_U hc_W, min τ_U τ_W, lt_min hτ_U hτ_W, fun n m hm hmV ↦ ?_⟩
  have hm_rpos : (0 : ℝ) < (intL1Norm m : ℝ) := by exact_mod_cast intL1Norm_pos_iff.mpr hm
  by_cases hmU : (fun s ↦ (m s : ℚ)) ∈ U
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hm_rpos _).le)
      (hbd_U n m hm hmU)
    exact mul_le_mul (min_le_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
      (Real.exp_pos _).le hc_U.le
  · obtain ⟨φ, hφ⟩ := hlyap n
    let m' : Fin d → ℤ := (M n)ᵀ *ᵥ m
    have hβ_eq : (D : K) * proj (fun s ↦ (m' s : ℚ)) =
        ψ (b_act n) * ((D : K) * proj (fun s ↦ (m s : ℚ))) := by
      have hm' : (fun s ↦ (m' s : ℚ)) = (b_act n).1 *ᵥ (fun s ↦ (m s : ℚ)) := by
        rw [hact_eq n, mulVec_map_intCast_rat]
      rw [hm', hπ_eq (b_act n) _ hmV]; ring
    have hcomb : Real.exp (τ_W * (norm_n n : ℝ)) *
          (C₁ ^ (-(d : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ))) ≤ C₁ * (intL1Norm m' : ℝ) := by
      calc Real.exp (τ_W * (norm_n n : ℝ)) * (C₁ ^ (-(d : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)))
          ≤ ‖φ (ψ (b_act n))‖ * ‖φ ((D : K) * proj (fun s ↦ (m s : ℚ)))‖ :=
            mul_le_mul hφ (hβ_lower m (hπ_ne _ hmV hmU) φ) (by positivity) (norm_nonneg _)
        _ = ‖φ ((D : K) * proj (fun s ↦ (m' s : ℚ)))‖ := by
            rw [← norm_mul, ← φ.map_mul, ← hβ_eq]
        _ ≤ C₁ * (intL1Norm m' : ℝ) := hβ_upper m' φ
    have hdiv : c_W * Real.exp (τ_W * (norm_n n : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) ≤
        (intL1Norm m' : ℝ) := by
      have hmul_inv := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hC₁_pos).le
      have hrhs : C₁⁻¹ * (C₁ * (intL1Norm m' : ℝ)) = (intL1Norm m' : ℝ) :=
        inv_mul_cancel_left₀ hC₁_pos.ne' _
      have hlhs : C₁⁻¹ * (Real.exp (τ_W * (norm_n n : ℝ)) *
          (C₁ ^ (-(d : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)))) =
            c_W * Real.exp (τ_W * (norm_n n : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) := by
        dsimp [c_W]; ring
      rwa [hrhs, hlhs] at hmul_inv
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hm_rpos _).le) hdiv
    exact mul_le_mul (min_le_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
      (Real.exp_pos _).le hc_W.le

/-- **Unconditional dual-orbit growth for higher-rank commuting toral automorphism actions.**
For $d \ge 1$ and pairwise commuting $T_1, \dots, T_k \in \mathrm{GL}_d(\mathbb{Z})$ such that
$\det(I_d - T^{\mathbf{n}}) \ne 0$ for all $\mathbf{n} \in \mathbb{Z}^k \setminus \{0\}$, there
exist $c_0 > 0$ and $\tau > 0$ such that
$|(T^{\mathbf{n}})^{\mathsf{t}} m|_1 \ge c_0 e^{\tau |\mathbf{n}|_1} |m|_1^{-d}$ for all
$\mathbf{n} \in \mathbb{Z}^k$ and $m \in \mathbb{Z}^d \setminus \{0\}$. -/
theorem exists_multiAutomorphismGL_orbit_lower_bound {d k : ℕ} (hd : 1 ≤ d)
    {T : Fin k → GL (Fin d) ℤ} (hcomm : Pairwise fun i j ↦ Commute (T i) (T j))
    (hno_fix : ∀ n : Fin k → ℤ, n ≠ 0 → (1 - (multiAutomorphismGL T n).val).det ≠ 0) :
    ∃ c₀ > 0, ∃ τ > 0, ∀ n : Fin k → ℤ, ∀ m : Fin d → ℤ, m ≠ 0 →
      c₀ * Real.exp (τ * (intL1Norm n : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) ≤
        (intL1Norm ((multiAutomorphismGL T n).valᵀ *ᵥ m) : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n m hm ↦ ?_⟩
    have hn0 : n = 0 := Subsingleton.elim n 0; subst hn0
    rw [intL1Norm_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, one_mul,
      multiAutomorphismGL_zero, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]
    have hm_ge1 : (1 : ℝ) ≤ (intL1Norm m : ℝ) := by exact_mod_cast intL1Norm_pos_iff.mpr hm
    exact (Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (neg_nonpos.mpr hd_pos.le)).trans hm_ge1
  · let T_mat : Fin k → Matrix (Fin d) (Fin d) ℤ := fun i ↦ (T i).val
    have hT_det : ∀ i : Fin k, (T_mat i).det ≠ 0 := fun i h0 ↦ by
      have h1 := congrArg Matrix.det (T i).mul_inv
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
    have hcomm_mat : Pairwise fun i j ↦ Commute (T_mat i) (T_mat j) :=
      fun _ _ hij ↦ congrArg Units.val (hcomm hij)
    have hrat_eq : ∀ n : Fin k → ℤ,
        (multiRatDualGL hT_det n).val =
          (multiAutomorphismGL T n).valᵀ.map (Int.castRingHom ℚ) := fun n ↦ by
      have hrev_gl : ∀ l : List (GL (Fin d) ℤ), (∀ x ∈ l, ∀ y ∈ l, Commute x y) →
          l.prod.valᵀ = (l.map fun g : GL (Fin d) ℤ ↦ g.valᵀ).prod := fun l hl ↦ by
        induction l with
        | nil => simp
        | cons a t ih =>
          have hca := commute_list_prod_aux fun x hx ↦
            hl a List.mem_cons_self x (List.mem_cons_of_mem a hx)
          rw [List.prod_cons, hca.eq, Units.val_mul, Matrix.transpose_mul, ih fun x hx y hy ↦
            hl x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy), List.map_cons,
            List.prod_cons]
      have hgl_trans : (multiAutomorphismGL T n).valᵀ =
          (List.ofFn fun i : Fin k ↦ (T i ^ n i).valᵀ).prod := by
        rw [multiAutomorphismGL_def, hrev_gl]
        · congr 1; apply List.ext_getElem (by simp); intro _ _ _; simp
        · intro x hx y hy
          rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
          by_cases hij : i = j
          · subst hij; exact Commute.zpow_zpow_self _ _ _
          · exact ((hcomm hij).zpow_left _).zpow_right _
      have hval_q : ∀ l : List (GL (Fin d) ℚ), l.prod.val = (l.map Units.val).prod := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a t ih => rw [List.prod_cons, List.map_cons, List.prod_cons, Units.val_mul, ih]
      have hmap_p : ∀ l : List (Matrix (Fin d) (Fin d) ℤ),
          l.prod.map (Int.castRingHom ℚ) = (l.map (Matrix.map · (Int.castRingHom ℚ))).prod :=
        fun l ↦ by
          induction l with
          | nil => ext a b; simp [Matrix.one_apply]
          | cons a t ih => rw [List.prod_cons, Matrix.map_mul, ih, List.map_cons, List.prod_cons]
      rw [hgl_trans, multiRatDualGL_def, hval_q, hmap_p]
      congr 1; apply List.ext_getElem (by simp); intro j hj _
      simp only [List.getElem_ofFn, List.getElem_map]
      set i : Fin k := ⟨j, by simpa using hj⟩
      have hnat : ∀ (g : GL (Fin d) ℤ) (hdet : g.val.det ≠ 0) (r : ℕ),
          (ratDualGL hdet ^ r).val = (g ^ r).valᵀ.map (Int.castRingHom ℚ) := fun g hdet r ↦ by
        induction r with
        | zero => ext a b; simp [Matrix.one_apply]
        | succ r ihr =>
          rw [pow_succ, Units.val_mul, ratDualGL_val, ihr, ← Matrix.map_mul,
            ← Matrix.transpose_mul, ← Units.val_mul, ← pow_succ']
      rcases n i with r | r
      · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hnat (T i) (hT_det i) r
      · rw [zpow_negSucc, zpow_negSucc]
        have hinv_det : ((T i)⁻¹ : GL (Fin d) ℤ).val.det ≠ 0 := fun h0 ↦ by
          have h1 := congrArg Matrix.det (T i).inv_mul
          rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
        have hinv_eq : (ratDualGL (hT_det i))⁻¹ = ratDualGL hinv_det := by
          apply Units.ext
          refine IsUnit.mul_left_cancel (ratDualGL (hT_det i)).isUnit ?_
          change ((ratDualGL (hT_det i) * (ratDualGL (hT_det i))⁻¹ : GL (Fin d) ℚ)).val =
            (ratDualGL (hT_det i)).val * (ratDualGL hinv_det).val
          rw [mul_inv_cancel, Units.val_one, ratDualGL_val, ratDualGL_val, ← Matrix.map_mul,
            ← Matrix.transpose_mul, ← Units.val_mul (T i)⁻¹ (T i), inv_mul_cancel,
            Units.val_one, Matrix.transpose_one]
          ext a b; simp [Matrix.one_apply]
        rw [← inv_pow, hinv_eq, ← inv_pow]; exact hnat (T i)⁻¹ hinv_det (r + 1)
    have hno_fix_rat : ∀ n : Fin k → ℤ, n ≠ 0 → ∀ v : Fin d → ℚ, v ≠ 0 →
        (multiRatDualGL hT_det n).val *ᵥ v ≠ v := fun n hn v hv hfix ↦ by
      have hdet_ne : ((1 : Matrix (Fin d) (Fin d) ℚ) - (multiRatDualGL hT_det n).val).det ≠ 0 := by
        rw [hrat_eq n]
        have hmat_eq : (1 : Matrix (Fin d) (Fin d) ℚ) -
            (multiAutomorphismGL T n).valᵀ.map (Int.castRingHom ℚ) =
              (((1 : Matrix (Fin d) (Fin d) ℤ) - (multiAutomorphismGL T n).val)ᵀ).map
                (Int.castRingHom ℚ) := by ext a b; simp [Matrix.one_apply]
        rw [hmat_eq]
        have hdet_map : ((((1 : Matrix (Fin d) (Fin d) ℤ) -
            (multiAutomorphismGL T n).val)ᵀ).map (Int.castRingHom ℚ)).det =
              ((((1 : Matrix (Fin d) (Fin d) ℤ) - (multiAutomorphismGL T n).val)ᵀ).det : ℚ) := by
          simpa using (RingHom.map_det (Int.castRingHom ℚ)
            ((1 : Matrix (Fin d) (Fin d) ℤ) - (multiAutomorphismGL T n).val)ᵀ).symm
        rw [hdet_map, Matrix.det_transpose]; exact Int.cast_ne_zero.mpr (hno_fix n hn)
      exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]⟩)
    let B : Fin k → Matrix (Fin d) (Fin d) ℚ := fun i ↦ (ratDualGL (hT_det i)).val
    have hB_comm := commute_ratDualGL_val hT_det hcomm_mat
    obtain ⟨b, hb_val, hb_int, hb_prod⟩ := dualAlg_units_and_list_prod hT_det
    have hb_inv_int : ∀ i : Fin k, IsIntegral ℤ ((b i)⁻¹ : (dualAlg B)ˣ).val := fun i ↦ by
      have hinv_eq : (((b i)⁻¹ : (dualAlg B)ˣ) : dualAlg B).1 =
          ((T i)⁻¹ : GL (Fin d) ℤ).valᵀ.map (Int.castRingHom ℚ) := by
        have hmul1 : B i * (((b i)⁻¹ : (dualAlg B)ˣ) : dualAlg B).1 = 1 := by
          have hv : (b i : dualAlg B).1 = B i := hb_val i
          rw [← hv]; exact congrArg Subtype.val (b i).mul_inv
        have hmul2 : B i * (((T i)⁻¹ : GL (Fin d) ℤ).valᵀ.map (Int.castRingHom ℚ)) = 1 := by
          change (T i).valᵀ.map (Int.castRingHom ℚ) *
            (((T i)⁻¹ : GL (Fin d) ℤ).valᵀ.map (Int.castRingHom ℚ)) = 1
          rw [← Matrix.map_mul, ← Matrix.transpose_mul, ← Units.val_mul (T i)⁻¹ (T i),
            inv_mul_cancel, Units.val_one, Matrix.transpose_one]; ext a c; simp [Matrix.one_apply]
        exact IsUnit.mul_left_cancel (ratDualGL (hT_det i)).isUnit (hmul1.trans hmul2.symm)
      have hmem : ((T i)⁻¹ : GL (Fin d) ℤ).valᵀ.map (Int.castRingHom ℚ) ∈ dualAlg B := by
        rw [← hinv_eq]; exact (((b i)⁻¹ : (dualAlg B)ˣ) : dualAlg B).2
      rw [show (((b i)⁻¹ : (dualAlg B)ˣ) : dualAlg B) =
        ⟨((T i)⁻¹ : GL (Fin d) ℤ).valᵀ.map (Int.castRingHom ℚ), hmem⟩ from Subtype.ext hinv_eq]
      exact isIntegral_int_subalgebra_matrix ((T i)⁻¹ : GL (Fin d) ℤ).valᵀ hmem
    have hind : ∀ (r : ℕ) (V : Submodule ℚ (Fin d → ℚ)),
        Module.finrank ℚ V = r → (∀ a : dualAlg B, ∀ v ∈ V, a.1 *ᵥ v ∈ V) →
        ∃ c₀ > 0, ∃ τ > 0, ∀ n : Fin k → ℤ, ∀ m : Fin d → ℤ, m ≠ 0 →
          (fun s ↦ (m s : ℚ)) ∈ V →
          c₀ * Real.exp (τ * (intL1Norm n : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) ≤
            (intL1Norm ((multiAutomorphismGL T n).valᵀ *ᵥ m) : ℝ) := by
      intro r; induction r using Nat.strong_induction_on with
      | _ r ihr =>
        intro V hV_dim hV_inv
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ m hm hmV ↦ ?_⟩
          rw [Submodule.finrank_eq_zero.mp hV_dim, Submodule.mem_bot] at hmV
          exact absurd (funext fun s ↦ Int.cast_eq_zero.mp (congrFun hmV s)) hm
        · obtain ⟨U, hUV, hU_inv, hU_max⟩ :=
            exists_maximal_proper_invariant (S := dualAlg B) (hV_dim.symm ▸ hr_pos)
          obtain ⟨c_U, hc_U, τ_U, hτ_U, hbd_U⟩ := ihr (Module.finrank ℚ U)
            (hV_dim ▸ Submodule.finrank_lt_finrank_of_lt hUV) U rfl hU_inv
          obtain ⟨K, instFieldK, instNF, ψ, proj, hdim_K, hπ_ne, hπ_eq, hψ_imp⟩ :=
            exists_simple_subquotient_numberField hB_comm hUV hU_inv hV_inv hU_max
          have hno_rel := no_torsion_relation_on_subquotient hT_det hno_fix_rat hb_prod hUV ψ hψ_imp
          have hψ_int : ∀ i : Fin k, IsIntegral ℤ (ψ (b i : dualAlg B)) :=
            fun i ↦ isIntegral_map_ringHom ψ (hb_int i)
          have hψ_inv_int : ∀ i : Fin k, IsIntegral ℤ (ψ (((b i)⁻¹ : (dualAlg B)ˣ) : dualAlg B)) :=
            fun i ↦ isIntegral_map_ringHom ψ (hb_inv_int i)
          let u_K : Fin k → (NumberField.RingOfIntegers K)ˣ := fun i ↦
            { val := mkRingOfIntegers (hψ_int i)
              inv := mkRingOfIntegers (hψ_inv_int i)
              val_inv := NumberField.RingOfIntegers.ext <| by
                change (mkRingOfIntegers (hψ_int i) : K) *
                  (mkRingOfIntegers (hψ_inv_int i) : K) = 1
                rw [mkRingOfIntegers_coe, mkRingOfIntegers_coe, ← map_mul, (b i).mul_inv, map_one]
              inv_val := NumberField.RingOfIntegers.ext <| by
                change (mkRingOfIntegers (hψ_inv_int i) : K) *
                  (mkRingOfIntegers (hψ_int i) : K) = 1
                rw [mkRingOfIntegers_coe, mkRingOfIntegers_coe, ← map_mul, (b i).inv_mul, map_one] }
          have hu_K_coe : ∀ i : Fin k, (algebraMap (NumberField.RingOfIntegers K) K (u_K i)) =
              ψ (b i : dualAlg B) := fun i ↦ mkRingOfIntegers_coe (hψ_int i)
          obtain ⟨τ_W, hτ_W, hlyap⟩ := exists_pos_lyapunov_zpow hk u_K
            (by simp_rw [hu_K_coe]; exact hno_rel)
          refine orbit_lower_bound_of_subquotient_lyapunov
            (M := fun n ↦ (multiAutomorphismGL T n).val) (norm_n := intL1Norm)
            (fun n ↦ (((List.ofFn fun i : Fin k ↦ b i ^ n i).prod : (dualAlg B)ˣ) : dualAlg B))
            (fun n ↦ (hb_prod n).trans (hrat_eq n)) ψ proj hdim_K hπ_ne hπ_eq hc_U hτ_U hτ_W
            (fun n ↦ ?_) hbd_U
          obtain ⟨φ, hφ⟩ := hlyap n
          refine ⟨φ, hφ.trans_eq ?_⟩
          rw [ringHom_map_units_list_ofFn_zpow ψ b n, map_prod, norm_prod]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [hu_K_coe i, map_zpow₀, norm_zpow]
    obtain ⟨c₀, hc₀, τ, hτ, htop⟩ := hind (Module.finrank ℚ (⊤ : Submodule ℚ (Fin d → ℚ)))
      ⊤ rfl fun _ _ _ ↦ Submodule.mem_top
    exact ⟨c₀, hc₀, τ, hτ, fun n m hm ↦ htop n m hm Submodule.mem_top⟩

/-- **Unconditional dual-orbit growth for higher-rank commuting nonsingular toral endomorphisms.**
For $d \ge 1$ and pairwise commuting $T_1, \dots, T_k \in \mathrm{M}_d(\mathbb{Z})$ with
$\det T_i \ne 0$ such that the rational dual action $B^{\mathbf{n}}$ fixes no nonzero vector in
$\mathbb{Q}^d$ for $\mathbf{n} \in \mathbb{Z}^k \setminus \{0\}$, there exist $c_0 > 0$ and
$\tau > 0$ such that
$|(T^{\mathbf{n}})^{\mathsf{t}} m|_1 \ge c_0 e^{\tau |\mathbf{n}|_1} |m|_1^{-d}$
for all $\mathbf{n} \in \mathbb{N}^k$ and $m \in \mathbb{Z}^d \setminus \{0\}$. -/
theorem exists_multiEndomorphismMatrix_orbit_lower_bound {d k : ℕ} (hd : 1 ≤ d)
    {T : Fin k → Matrix (Fin d) (Fin d) ℤ} (hT : ∀ i : Fin k, (T i).det ≠ 0)
    (hcomm : Pairwise fun i j ↦ Commute (T i) (T j))
    (hno_fix : ∀ n : Fin k → ℤ, n ≠ 0 → ∀ v : Fin d → ℚ, v ≠ 0 →
      (multiRatDualGL hT n).val *ᵥ v ≠ v) :
    ∃ c₀ > 0, ∃ τ > 0, ∀ n : Fin k → ℕ, ∀ m : Fin d → ℤ, m ≠ 0 →
      c₀ * Real.exp (τ * (natL1Norm n : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) ≤
        (intL1Norm ((multiEndomorphismMatrix T n)ᵀ *ᵥ m) : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n m hm ↦ ?_⟩
    have hn0 : n = 0 := Subsingleton.elim n 0; subst hn0
    have hnat0 : natL1Norm (0 : Fin 0 → ℕ) = 0 := by rw [natL1Norm_def]; simp
    rw [hnat0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, one_mul,
      multiEndomorphismMatrix_zero, Matrix.transpose_one, Matrix.one_mulVec]
    have hm_ge1 : (1 : ℝ) ≤ (intL1Norm m : ℝ) := by exact_mod_cast intL1Norm_pos_iff.mpr hm
    exact (Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (neg_nonpos.mpr hd_pos.le)).trans hm_ge1
  · let B : Fin k → Matrix (Fin d) (Fin d) ℚ := fun i ↦ (ratDualGL (hT i)).val
    have hB_comm := commute_ratDualGL_val hT hcomm
    obtain ⟨b, _, hb_int, hb_prod⟩ := dualAlg_units_and_list_prod hT
    have hind : ∀ (r : ℕ) (V : Submodule ℚ (Fin d → ℚ)),
        Module.finrank ℚ V = r → (∀ a : dualAlg B, ∀ v ∈ V, a.1 *ᵥ v ∈ V) →
        ∃ c₀ > 0, ∃ τ > 0, ∀ n : Fin k → ℕ, ∀ m : Fin d → ℤ, m ≠ 0 →
          (fun s ↦ (m s : ℚ)) ∈ V →
          c₀ * Real.exp (τ * (natL1Norm n : ℝ)) * (intL1Norm m : ℝ) ^ (-(d : ℝ)) ≤
            (intL1Norm ((multiEndomorphismMatrix T n)ᵀ *ᵥ m) : ℝ) := by
      intro r; induction r using Nat.strong_induction_on with
      | _ r ihr =>
        intro V hV_dim hV_inv
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ m hm hmV ↦ ?_⟩
          rw [Submodule.finrank_eq_zero.mp hV_dim, Submodule.mem_bot] at hmV
          exact absurd (funext fun s ↦ Int.cast_eq_zero.mp (congrFun hmV s)) hm
        · obtain ⟨U, hUV, hU_inv, hU_max⟩ :=
            exists_maximal_proper_invariant (S := dualAlg B) (hV_dim.symm ▸ hr_pos)
          obtain ⟨c_U, hc_U, τ_U, hτ_U, hbd_U⟩ := ihr (Module.finrank ℚ U)
            (hV_dim ▸ Submodule.finrank_lt_finrank_of_lt hUV) U rfl hU_inv
          obtain ⟨K, instFieldK, instNF, ψ, proj, hdim_K, hπ_ne, hπ_eq, hψ_imp⟩ :=
            exists_simple_subquotient_numberField hB_comm hUV hU_inv hV_inv hU_max
          have hno_rel := no_torsion_relation_on_subquotient hT hno_fix hb_prod hUV ψ hψ_imp
          let α : Fin k → K := fun i ↦ ψ (b i : dualAlg B)
          have hα_ne : ∀ i : Fin k, α i ≠ 0 := fun i ↦ (Units.map ψ.toMonoidHom (b i)).ne_zero
          obtain ⟨τ_W, hτ_W, hlyap⟩ :=
            exists_pos_lyapunov_pow hk hα_ne (fun i ↦ isIntegral_map_ringHom ψ (hb_int i)) hno_rel
          refine orbit_lower_bound_of_subquotient_lyapunov
            (M := fun n ↦ multiEndomorphismMatrix T n) (norm_n := natL1Norm)
            (fun n ↦ (((List.ofFn fun i : Fin k ↦ b i ^ (n i : ℤ)).prod : (dualAlg B)ˣ) :
              dualAlg B))
            (fun n ↦ (hb_prod fun i ↦ (n i : ℤ)).trans (multiRatDualGL_natCast_val hT hcomm n))
            ψ proj hdim_K hπ_ne hπ_eq hc_U hτ_U hτ_W (fun n ↦ ?_) hbd_U
          obtain ⟨φ, hφ⟩ := hlyap n
          refine ⟨φ, hφ.trans_eq ?_⟩
          rw [ringHom_map_units_list_ofFn_zpow ψ b (fun i ↦ (n i : ℤ)), map_prod, norm_prod]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [zpow_natCast, map_pow, norm_pow]
    obtain ⟨c₀, hc₀, τ, hτ, htop⟩ := hind (Module.finrank ℚ (⊤ : Submodule ℚ (Fin d → ℚ)))
      ⊤ rfl fun _ _ _ ↦ Submodule.mem_top
    exact ⟨c₀, hc₀, τ, hτ, fun n m hm ↦ htop n m hm Submodule.mem_top⟩

end MainOrbitBounds

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- **Positive witness on $d = 2$**: Arnold's cat map action `fun _ : Fin 1 ↦ catMapGL` satisfies
all hypotheses of `exists_multiAutomorphismGL_orbit_lower_bound` on `Fin 2`. -/
theorem exists_multiAutomorphismGL_orbit_lower_bound_catMapGL :
    ∃ c₀ > 0, ∃ τ > 0, ∀ n : Fin 1 → ℤ, ∀ m : Fin 2 → ℤ, m ≠ 0 →
      c₀ * Real.exp (τ * (intL1Norm n : ℝ)) * (intL1Norm m : ℝ) ^ (-(2 : ℝ)) ≤
        (intL1Norm ((multiAutomorphismGL (fun _ : Fin 1 ↦ catMapGL) n).valᵀ *ᵥ m) : ℝ) := by
  have hd : 1 ≤ 2 := by omega
  have hcomm : Pairwise fun _ _ : Fin 1 ↦ Commute catMapGL catMapGL :=
    fun _ _ _ ↦ Commute.refl _
  have hno_fix : ∀ n : Fin 1 → ℤ, n ≠ 0 →
      (1 - (multiAutomorphismGL (fun _ : Fin 1 ↦ catMapGL) n).val).det ≠ 0 := by
    intro n hn
    have hn0 : n 0 ≠ 0 := fun h0 ↦ hn (funext fun i ↦ by rw [Subsingleton.elim i 0, h0]; rfl)
    rw [show multiAutomorphismGL (fun _ : Fin 1 ↦ catMapGL) n = catMapGL ^ (n 0) by
      rw [multiAutomorphismGL_def]; simp]
    set s := (n 0).natAbs
    have hs : s ≠ 0 := Int.natAbs_ne_zero.mpr hn0
    have hcat_pow : (catMapGL ^ s).val = TauCeti.catMap ^ s := by
      rw [Units.val_pow_eq_pow_val, catMapGL_val]
    rcases Int.natAbs_eq (n 0) with hpos | hneg
    · conv_lhs => rw [hpos]; rw [zpow_natCast, hcat_pow]
      exact (TauCeti.det_one_sub_catMap_pow_neg hs).ne
    · conv_lhs => rw [hneg]; rw [_root_.zpow_neg, zpow_natCast]
      have hinv_det : ((catMapGL ^ s)⁻¹ : GL (Fin 2) ℤ).val.det ≠ 0 := fun h0 ↦ by
        have h1 := congrArg Matrix.det (catMapGL ^ s).inv_mul
        rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
      have hdet_mul := congrArg Matrix.det (show (1 - (catMapGL ^ s).val) *
          ((catMapGL ^ s)⁻¹ : GL (Fin 2) ℤ).val = ((catMapGL ^ s)⁻¹ : GL (Fin 2) ℤ).val - 1 by
        rw [Matrix.sub_mul, Matrix.one_mul, (catMapGL ^ s).mul_inv])
      rw [Matrix.det_mul, hcat_pow] at hdet_mul
      rw [show 1 - ((catMapGL ^ s)⁻¹ : GL (Fin 2) ℤ).val =
          -(((catMapGL ^ s)⁻¹ : GL (Fin 2) ℤ).val - 1) by abel,
        Matrix.det_neg, Fintype.card_fin, even_two.neg_one_pow, one_mul, ← hdet_mul]
      exact mul_ne_zero (TauCeti.det_one_sub_catMap_pow_neg hs).ne hinv_det
  simpa using exists_multiAutomorphismGL_orbit_lower_bound hd hcomm hno_fix

/-- **Negative witness on $d = 2$**: the identity action `fun _ : Fin 1 ↦ 1` on `Fin 2` violates
the non-resonance hypothesis `∀ n ≠ 0, det(1 - T^n) ≠ 0`. -/
theorem not_forall_det_one_sub_multiAutomorphismGL_one :
    ¬ ∀ n : Fin 1 → ℤ, n ≠ 0 →
      (1 - (multiAutomorphismGL (fun _ : Fin 1 ↦ (1 : GL (Fin 2) ℤ)) n).val).det ≠ 0 := by
  push Not
  refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  rw [show multiAutomorphismGL (fun _ : Fin 1 ↦ (1 : GL (Fin 2) ℤ)) (fun _ ↦ 1) = 1 by
    rw [multiAutomorphismGL_def]; simp, Units.val_one, sub_self, Matrix.det_zero]

end Witnesses

end UnitAddTorus
