module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Weil Reciprocity on Proper Integral Curves

Provides the purely algebraic Smith-normal-form determinant reciprocity identity for finite free
`K[T]`-algebras glued via `S = T⁻¹`, and derives Weil reciprocity for disjoint effective Cartier
divisors on proper integral curves over `K`.
-/

public section

universe u v w

namespace AlgebraicGeometry.CurveWeil

open Module

section PureAlgebra

private lemma neg_one_pow_mul_self (n : ℕ) {K : Type*} [CommRing K] :
    ((-1 : K) ^ n) * ((-1 : K) ^ n) = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Any nonzero polynomial over a field gives a finite-dimensional quotient `K[X] ⧸ (q)`. -/
theorem finite_quot_span_poly {K : Type u} [Field K] {q : Polynomial K} (hq : q ≠ 0) :
    Module.Finite K (Polynomial K ⧸ (Ideal.span {q} : Ideal (Polynomial K))) :=
  (AdjoinRoot.powerBasis hq).finite

/-- Determinant of a product of `K`-linear endomorphisms indexed by `Fin n`. -/
theorem det_pi_fin {K : Type u} [Field K] : ∀ (n : ℕ)
    (M : Fin n → Type w) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, Module.Finite K (M i)] (f : ∀ i, M i →ₗ[K] M i),
    (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i) :
        (∀ i, M i) →ₗ[K] (∀ i, M i)).det = ∏ i, (f i).det
  | 0, M, _, _, _, f => by
    rw [Fin.prod_univ_zero]
    exact LinearMap.det_eq_one_of_subsingleton _
  | n + 1, M, _, _, _, f => by
    let eqv : (∀ i : Fin (n + 1), M i) ≃ₗ[K] (M 0 × ∀ i : Fin n, M i.succ) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p i ↦ Fin.cases p.1 p.2 i
        left_inv := fun v ↦ by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ by
          ext
          · rfl
          · rfl }
    let g₁ : M 0 →ₗ[K] M 0 := f 0
    let g₂ : (∀ i : Fin n, M i.succ) →ₗ[K] (∀ i : Fin n, M i.succ) :=
      LinearMap.pi fun i ↦ (f i.succ).comp (LinearMap.proj i)
    have hconj : LinearMap.prodMap g₁ g₂ =
        eqv.toLinearMap ∘ₗ (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)) ∘ₗ
          eqv.symm.toLinearMap :=
      LinearMap.ext fun _ ↦ Prod.ext rfl rfl
    have hdet : (LinearMap.pi fun i : Fin (n + 1) ↦ (f i).comp (LinearMap.proj i)).det =
        g₁.det * g₂.det := by
      have hc := LinearMap.det_conj
        (LinearMap.pi fun i : Fin (n + 1) ↦ (f i).comp (LinearMap.proj i)) eqv
      rw [← hconj, LinearMap.det_prodMap] at hc
      exact hc.symm
    rw [hdet, det_pi_fin n (fun i ↦ M i.succ) (fun i ↦ f i.succ), Fin.prod_univ_succ]

/-- On `K[X] ⧸ (q)` (`q ≠ 0`), multiplication by `X` has `K`-determinant relating `q(0)`,
`leadingCoeff q`, and `(-1) ^ q.natDegree`. -/
theorem adjoinRoot_mulX_det {K : Type u} [Field K] {q : Polynomial K} (hq : q ≠ 0) :
    let Q := Polynomial K ⧸ (Ideal.span {q} : Ideal (Polynomial K))
    q.eval 0 = q.leadingCoeff * (-1) ^ q.natDegree *
      (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q}) Polynomial.X) :
        Q →ₗ[K] Q).det ∧
    Module.finrank K Q = q.natDegree := by
  classical
  let c : Kˣ := Units.mk0 q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)
  let q₀ : Polynomial K := Polynomial.C ((c⁻¹ : Kˣ) : K) * q
  have hq₀_monic : q₀.Monic := by
    dsimp only [q₀]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit (Units.isUnit c⁻¹)]
    change (q.leadingCoeff)⁻¹ * q.leadingCoeff = 1
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq)
  have hq₀_ne : q₀ ≠ 0 := hq₀_monic.ne_zero
  have hq₀_deg : q₀.natDegree = q.natDegree := by
    dsimp only [q₀]
    exact Polynomial.natDegree_C_mul (Units.ne_zero c⁻¹)
  have hspan : (Ideal.span {q} : Ideal (Polynomial K)) = Ideal.span {q₀} := by
    symm
    exact Ideal.span_singleton_mul_left_unit ((Units.isUnit c⁻¹).map Polynomial.C) q
  let e : (Polynomial K ⧸ (Ideal.span {q} : Ideal (Polynomial K))) ≃ₐ[K] AdjoinRoot q₀ :=
    { Ideal.quotEquivOfEq hspan with
      commutes' := fun _ ↦ rfl }
  let pb : PowerBasis K (AdjoinRoot q₀) := AdjoinRoot.powerBasis hq₀_ne
  have hfin_q₀ : Module.Finite K (AdjoinRoot q₀) := pb.finite
  have hfin_q : Module.Finite K (Polynomial K ⧸ (Ideal.span {q} : Ideal (Polynomial K))) :=
    Module.Finite.equiv e.symm.toLinearEquiv
  have hdim : Module.finrank K (Polynomial K ⧸ (Ideal.span {q} : Ideal (Polynomial K))) =
      q.natDegree := by
    rw [e.toLinearEquiv.finrank_eq, pb.finrank]
    exact hq₀_deg
  have hgen : pb.gen = Ideal.Quotient.mk (Ideal.span {q₀}) Polynomial.X := rfl
  have hnorm_pb : Algebra.norm K pb.gen = (-1) ^ pb.dim * q₀.coeff 0 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb,
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hq₀_monic]
  have he_X : e (Ideal.Quotient.mk (Ideal.span {q}) Polynomial.X) = pb.gen := rfl
  have hdet_eq :
      (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q}) Polynomial.X) :
        (Polynomial K ⧸ (Ideal.span {q} : Ideal (Polynomial K))) →ₗ[K] _).det =
      Algebra.norm K pb.gen := by
    rw [← he_X, Algebra.norm_apply]
    change (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q}) Polynomial.X)).det =
      (LinearMap.mulLeft K (e (Ideal.Quotient.mk (Ideal.span {q}) Polynomial.X))).det
    have hconj : LinearMap.mulLeft K (e (Ideal.Quotient.mk (Ideal.span {q}) Polynomial.X)) =
        e.toLinearEquiv.toLinearMap ∘ₗ
          LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q}) Polynomial.X) ∘ₗ
          e.symm.toLinearEquiv.toLinearMap := by
      ext x
      simp [LinearMap.mulLeft_apply, map_mul]
    rw [hconj]
    exact (LinearMap.det_conj _ e.toLinearEquiv).symm
  have hpb_dim : pb.dim = q.natDegree := hq₀_deg
  have hq₀_coeff0 : q₀.coeff 0 = (q.leadingCoeff)⁻¹ * q.eval 0 := by
    dsimp only [q₀]
    rw [Polynomial.coeff_C_mul, ← Polynomial.coeff_zero_eq_eval_zero]
    rfl
  refine ⟨?_, hdim⟩
  rw [hdet_eq, hnorm_pb, hpb_dim, hq₀_coeff0]
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  calc q.eval 0
      = q.leadingCoeff * ((q.leadingCoeff)⁻¹ * q.eval 0) := by
          rw [mul_inv_cancel_left₀ hlc]
    _ = q.leadingCoeff * (((-1 : K) ^ q.natDegree * (-1 : K) ^ q.natDegree) *
          ((q.leadingCoeff)⁻¹ * q.eval 0)) := by
          rw [neg_one_pow_mul_self, one_mul]
    _ = q.leadingCoeff * (-1) ^ q.natDegree * ((-1) ^ q.natDegree *
          ((q.leadingCoeff)⁻¹ * q.eval 0)) := by ring

private lemma dvd_X_iff_eval_zero {K : Type u} [Field K] (p : Polynomial K) :
    Polynomial.X ∣ p ↔ p.eval 0 = 0 := by
  rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → (α →₀ M)) (a : α) : (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

/-- Smith normal form formula relating `det_{K[X]}(mulLeft a)` and `det_K(X̄ on B/(a))`. -/
theorem smith_poly_det_mul_quot {K : Type u} [Field K] {d : ℕ}
    {B : Type v} [CommRing B] [IsDomain B] [Algebra (Polynomial K) B]
    [Algebra K B] [IsScalarTower K (Polynomial K) B]
    (b : Basis (Fin d) (Polynomial K) B) {a : B} (ha : a ≠ 0) :
    let I : Ideal B := Ideal.span {a}
    let P : Polynomial K := (LinearMap.mulLeft (Polynomial K) a : B →ₗ[Polynomial K] B).det
    Module.Finite K (B ⧸ I) ∧
    P ≠ 0 ∧
    P.eval 0 = P.leadingCoeff * (-1) ^ Module.finrank K (B ⧸ I) *
      (LinearMap.mulLeft K (Ideal.Quotient.mk I (algebraMap (Polynomial K) B Polynomial.X)) :
        (B ⧸ I) →ₗ[K] (B ⧸ I)).det ∧
    Module.finrank K (B ⧸ I) = P.natDegree := by
  classical
  let I : Ideal B := Ideal.span {a}
  have hI : I ≠ ⊥ := fun h ↦ ha (Ideal.span_singleton_eq_bot.mp h)
  let b' : Basis (Fin d) (Polynomial K) B := Ideal.ringBasis b I hI
  let q : Fin d → Polynomial K := Ideal.smithCoeffs b I hI
  let ab' : Basis (Fin d) (Polynomial K) I := Ideal.selfBasis b I hI
  have hq_ne : ∀ i, q i ≠ 0 := Ideal.smithCoeffs_ne_zero b I hI
  have hab'_def : ∀ i, (ab' i : B) = q i • b' i := Ideal.selfBasis_def b I hI
  let e_a : B ≃ₗ[Polynomial K] (I.restrictScalars (Polynomial K)) :=
    { toFun := fun x ↦ ⟨a * x, Ideal.mem_span_singleton.mpr ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x y)
      map_smul' := fun r x ↦ Subtype.ext (by
        change a * (r • x) = r • (a * x)
        rw [Algebra.smul_def, Algebra.smul_def]
        ring)
      invFun := fun y ↦ (Ideal.mem_span_singleton.mp y.2).choose
      left_inv := fun x ↦ mul_left_cancel₀ ha
        ((Ideal.mem_span_singleton.mp (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)).choose_spec.symm)
      right_inv := fun y ↦ Subtype.ext
        ((Ideal.mem_span_singleton.mp y.2).choose_spec.symm) }
  let b_z : Basis (Fin d) (Polynomial K) B := ab'.map e_a.symm
  let u : B ≃ₗ[Polynomial K] B := b'.equiv b_z (Equiv.refl (Fin d))
  let D : B →ₗ[Polynomial K] B := Matrix.toLin b' b' (Matrix.diagonal q)
  have hmul_comp : (LinearMap.mulLeft (Polynomial K) a : B →ₗ[Polynomial K] B).comp
      u.toLinearMap = D := by
    refine b'.ext fun i ↦ ?_
    rw [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, b'.equiv_apply,
      Equiv.refl_apply, LinearMap.mulLeft_apply]
    have hez : (e_a (b_z i) : B) = (ab' i : B) := by
      have hy : (⟨(ab' i : B), (ab' i).2⟩ : I.restrictScalars (Polynomial K)) = ab' i := rfl
      exact congrArg Subtype.val
        (e_a.apply_symm_apply (⟨(ab' i : B), (ab' i).2⟩ : I.restrictScalars (Polynomial K)))
    change (e_a (b_z i) : B) = D (b' i)
    rw [hez, hab'_def]
    simp only [D, Matrix.toLin_self]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let P : Polynomial K := (LinearMap.mulLeft (Polynomial K) a : B →ₗ[Polynomial K] B).det
  have hD_det : D.det = ∏ i, q i := by
    dsimp only [D]
    rw [LinearMap.det_toLin, Matrix.det_diagonal]
  have hdet_mul : P * u.toLinearMap.det = ∏ i, q i := by
    rw [← LinearMap.det_comp, hmul_comp, hD_det]
  have hu_unit : IsUnit u.toLinearMap.det := by
    refine LinearMap.isUnit_det _ ⟨⟨u.toLinearMap, u.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · ext x; simp
    · ext x; simp
  obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hu_unit
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc
    exact absurd hc.2.symm hu_unit.ne_zero
  let cu : Kˣ := Units.mk0 c hc_ne
  have hprod_eq : ∏ i, q i = Polynomial.C (cu : K) * P := by
    rw [← hdet_mul, ← hc.2, mul_comm]
    rfl
  have hprod_ne : (∏ i, q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq_ne i
  have hP_ne : P ≠ 0 := fun h0 ↦ hprod_ne (by rw [hprod_eq, h0, mul_zero])
  let Q : Type _ := ∀ i : Fin d, Polynomial K ⧸ (Ideal.span {q i} : Ideal (Polynomial K))
  have hfin_comp : ∀ i,
      Module.Finite K (Polynomial K ⧸ (Ideal.span {q i} : Ideal (Polynomial K))) :=
    fun i ↦ finite_quot_span_poly (hq_ne i)
  have hfin_Q : Module.Finite K Q := Module.Finite.pi
  let Φ : B →ₗ[Polynomial K] Q :=
    { toFun := fun x i ↦ Ideal.Quotient.mk (Ideal.span {q i}) (b'.repr x i)
      map_add' := fun x y ↦ funext fun i ↦ by
        rw [map_add, Finsupp.coe_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun r x ↦ funext fun i ↦ by
        simp only [RingHom.id_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        change Ideal.Quotient.mk (Ideal.span {q i}) (r * b'.repr x i) =
          r • Ideal.Quotient.mk (Ideal.span {q i}) (b'.repr x i)
        rw [Algebra.smul_def, map_mul]
        rfl }
  have hΦ_surj : Function.Surjective Φ := by
    intro v
    refine ⟨∑ i, Quotient.out (v i) • b' i, funext fun i ↦ ?_⟩
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, finsupp_sum_apply]
    simp only [map_smul, Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Quotient.out_eq (v i)
  have hΦ_ker : LinearMap.ker Φ = I.restrictScalars (Polynomial K) := by
    apply le_antisymm
    · intro x hx
      have hx' : ∀ i, b'.repr x i ∈ Ideal.span {q i} := fun i ↦
        Ideal.Quotient.eq_zero_iff_mem.mp (congr_fun hx i)
      choose r hr using fun i ↦ Ideal.mem_span_singleton.mp (hx' i)
      have hx_sum : x = ∑ i, r i • (ab' i : B) := by
        calc x = ∑ i, b'.repr x i • b' i := (b'.sum_repr x).symm
          _ = ∑ i, (q i * r i) • b' i := Finset.sum_congr rfl fun i _ ↦ by rw [hr i]
          _ = ∑ i, r i • (q i • b' i) := Finset.sum_congr rfl fun i _ ↦ by
                rw [mul_comm, mul_smul]
          _ = ∑ i, r i • (ab' i : B) := Finset.sum_congr rfl fun i _ ↦ by rw [hab'_def i]
      rw [hx_sum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ab' i).2
    · intro x hx
      change x ∈ I at hx
      let y : I := ⟨x, hx⟩
      have hy : y = ∑ i, ab'.repr y i • ab' i := (ab'.sum_repr y).symm
      have hx_eq : x = ∑ i, ab'.repr y i • (ab' i : B) := by
        calc x = (y : B) := rfl
          _ = ↑(∑ i, ab'.repr y i • ab' i) := congrArg Subtype.val hy
          _ = ∑ i, ab'.repr y i • (ab' i : B) := by
            rw [Submodule.coe_sum]
            exact Finset.sum_congr rfl fun i _ ↦ rfl
      ext i
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx_eq, map_sum, finsupp_sum_apply]
      simp only [hab'_def, map_smul, Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      change Ideal.Quotient.mk (Ideal.span {q i}) (ab'.repr y i * q i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨ab'.repr y i, mul_comm _ _⟩
  let ΦK : B →ₗ[K] Q := Φ.restrictScalars K
  have hΦK_ker : LinearMap.ker ΦK = I.restrictScalars K := by
    ext x
    exact SetLike.ext_iff.mp hΦ_ker x
  let ΨK : (B ⧸ I) ≃ₗ[K] Q :=
    (Submodule.quotEquivOfEq (I.restrictScalars K) (LinearMap.ker ΦK) hΦK_ker.symm).trans
      (ΦK.quotKerEquivOfSurjective hΦ_surj)
  have hfin_BI : Module.Finite K (B ⧸ I) := Module.Finite.equiv ΨK.symm
  let tB : B := algebraMap (Polynomial K) B Polynomial.X
  have hΨ_mulX : ∀ (i : Fin d) (z : B ⧸ I),
      ΨK (Ideal.Quotient.mk I tB * z) i =
        Ideal.Quotient.mk (Ideal.span {q i}) Polynomial.X * ΨK z i := by
    intro i z
    induction z using Quotient.inductionOn' with
    | h x =>
      change Φ (tB * x) i = Ideal.Quotient.mk (Ideal.span {q i}) Polynomial.X * Φ x i
      have htx : tB * x = Polynomial.X • x := (Algebra.smul_def Polynomial.X x).symm
      rw [htx, Φ.map_smul]
      rfl
  let f_comp : ∀ i : Fin d,
      (Polynomial K ⧸ (Ideal.span {q i} : Ideal (Polynomial K))) →ₗ[K]
        (Polynomial K ⧸ (Ideal.span {q i} : Ideal (Polynomial K))) :=
    fun i ↦ LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q i}) Polynomial.X)
  have hconj : (LinearMap.pi fun i ↦ (f_comp i).comp (LinearMap.proj i) : Q →ₗ[K] Q) =
      ΨK.toLinearMap ∘ₗ
        (LinearMap.mulLeft K (Ideal.Quotient.mk I tB) : (B ⧸ I) →ₗ[K] (B ⧸ I)) ∘ₗ
        ΨK.symm.toLinearMap := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change Ideal.Quotient.mk (Ideal.span {q i}) Polynomial.X * v i =
      ΨK (Ideal.Quotient.mk I tB * ΨK.symm v) i
    rw [hΨ_mulX, ΨK.apply_symm_apply]
  have hdet_quot : (LinearMap.mulLeft K (Ideal.Quotient.mk I tB) :
      (B ⧸ I) →ₗ[K] (B ⧸ I)).det = ∏ i, (f_comp i).det := by
    have h1 := det_pi_fin d (fun i ↦ Polynomial K ⧸ (Ideal.span {q i} : Ideal (Polynomial K)))
      f_comp
    rw [hconj, LinearMap.det_conj] at h1
    exact h1
  have hadj : ∀ i, (q i).eval 0 = (q i).leadingCoeff * (-1) ^ (q i).natDegree * (f_comp i).det ∧
      Module.finrank K (Polynomial K ⧸ (Ideal.span {q i} : Ideal (Polynomial K))) =
        (q i).natDegree :=
    fun i ↦ adjoinRoot_mulX_det (hq_ne i)
  have hdim_BI : Module.finrank K (B ⧸ I) = P.natDegree := by
    rw [ΨK.finrank_eq, Module.finrank_pi_fintype (R := K)]
    simp_rw [fun i ↦ (hadj i).2]
    rw [← Polynomial.natDegree_prod _ _ (fun i _ ↦ hq_ne i), hprod_eq,
      Polynomial.natDegree_C_mul cu.ne_zero]
  refine ⟨hfin_BI, hP_ne, ?_, hdim_BI⟩
  have h_prod_eval : (∏ i, q i).eval 0 = ∏ i, (q i).eval 0 :=
    Polynomial.eval_prod Finset.univ q 0
  have h_prod_lc : (∏ i, q i).leadingCoeff = ∏ i, (q i).leadingCoeff :=
    Polynomial.leadingCoeff_prod (Finset.univ) q
  have h_prod_deg : ∑ i, (q i).natDegree = Module.finrank K (B ⧸ I) := by
    rw [hdim_BI, ← Polynomial.natDegree_C_mul cu.ne_zero, ← hprod_eq,
      Polynomial.natDegree_prod _ _ (fun i _ ↦ hq_ne i)]
  have h_eval_lhs : (∏ i, q i).eval 0 = (cu : K) * P.eval 0 := by
    rw [hprod_eq, Polynomial.eval_mul, Polynomial.eval_C]
  have h_lc_eq : (∏ i, q i).leadingCoeff = (cu : K) * P.leadingCoeff := by
    rw [hprod_eq, Polynomial.leadingCoeff_C_mul_of_isUnit (Units.isUnit cu)]
  have h_big : (∏ i, q i).eval 0 =
      (∏ i, q i).leadingCoeff * (-1) ^ Module.finrank K (B ⧸ I) *
        (LinearMap.mulLeft K (Ideal.Quotient.mk I tB) : (B ⧸ I) →ₗ[K] (B ⧸ I)).det := by
    calc (∏ i, q i).eval 0
        = ∏ i, (q i).eval 0 := h_prod_eval
      _ = ∏ i, ((q i).leadingCoeff * (-1) ^ (q i).natDegree * (f_comp i).det) :=
          Finset.prod_congr rfl fun i _ ↦ (hadj i).1
      _ = (∏ i, (q i).leadingCoeff) * (∏ i, (-1 : K) ^ (q i).natDegree) *
            (∏ i, (f_comp i).det) := by
          simp only [Finset.prod_mul_distrib]
      _ = (∏ i, q i).leadingCoeff * (-1) ^ (∑ i, (q i).natDegree) *
            (LinearMap.mulLeft K (Ideal.Quotient.mk I tB) : (B ⧸ I) →ₗ[K] (B ⧸ I)).det := by
          rw [← h_prod_lc, Finset.prod_pow_eq_pow_sum, hdet_quot]
      _ = (∏ i, q i).leadingCoeff * (-1) ^ Module.finrank K (B ⧸ I) *
            (LinearMap.mulLeft K (Ideal.Quotient.mk I tB) : (B ⧸ I) →ₗ[K] (B ⧸ I)).det := by
          rw [h_prod_deg]
  rw [h_eval_lhs, h_lc_eq, mul_assoc, mul_assoc (cu : K), ← mul_assoc P.leadingCoeff] at h_big
  dsimp only [P, I, tB] at h_big
  exact mul_left_cancel₀ cu.ne_zero h_big

/-- Evaluating `det_{K[X]}(mulLeft a)` at `X = 0` equals `det_K(mulLeft ā on B/(X))`. -/
theorem det_quotX_eq_poly_eval_zero {K : Type u} [Field K] {d : ℕ}
    {B : Type v} [CommRing B] [Algebra (Polynomial K) B]
    [Algebra K B] [IsScalarTower K (Polynomial K) B]
    (b : Basis (Fin d) (Polynomial K) B) (a : B) :
    let J : Ideal B := Ideal.span {algebraMap (Polynomial K) B Polynomial.X}
    Module.Finite K (B ⧸ J) ∧
    (LinearMap.mulLeft (Polynomial K) a : B →ₗ[Polynomial K] B).det.eval 0 =
      (LinearMap.mulLeft K (Ideal.Quotient.mk J a) : (B ⧸ J) →ₗ[K] (B ⧸ J)).det := by
  classical
  let tB : B := algebraMap (Polynomial K) B Polynomial.X
  let J : Ideal B := Ideal.span {tB}
  let f₀ : B →ₗ[K] (Fin d → K) :=
    { toFun := fun x i ↦ (b.repr x i).eval 0
      map_add' := fun x y ↦ funext fun i ↦ by
        rw [map_add, Finsupp.coe_add, Pi.add_apply, Polynomial.eval_add]
        rfl
      map_smul' := fun k x ↦ funext fun i ↦ by
        rw [← algebraMap_smul (Polynomial K) k x, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, Polynomial.algebraMap_eq, Polynomial.eval_mul, Polynomial.eval_C]
        rfl }
  have hf₀_surj : Function.Surjective f₀ := by
    intro v
    refine ⟨∑ i, v i • b i, funext fun i ↦ ?_⟩
    dsimp only [f₀, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, finsupp_sum_apply, Finset.sum_eq_single i]
    · rw [← algebraMap_smul (Polynomial K) (v i) (b i), map_smul, Finsupp.coe_smul,
        Pi.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        Polynomial.algebraMap_eq, Polynomial.eval_C]
    · intro j _ hj
      rw [← algebraMap_smul (Polynomial K) (v j) (b j), map_smul, Finsupp.coe_smul,
        Pi.smul_apply, Basis.repr_self, Finsupp.single_eq_of_ne hj.symm, smul_eq_mul, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hf₀_ker : LinearMap.ker f₀ = J.restrictScalars K := by
    apply le_antisymm
    · intro x hx
      have hx0 : ∀ i, Polynomial.X ∣ b.repr x i := fun i ↦
        (dvd_X_iff_eval_zero (b.repr x i)).mpr (congr_fun hx i)
      choose r hr using hx0
      have hx_sum : x = tB * ∑ i, r i • b i := by
        calc x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
          _ = ∑ i, (Polynomial.X * r i) • b i := Finset.sum_congr rfl fun i _ ↦ by rw [hr i]
          _ = ∑ i, Polynomial.X • (r i • b i) :=
              Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
          _ = Polynomial.X • ∑ i, r i • b i := (Finset.smul_sum).symm
          _ = tB * ∑ i, r i • b i := Algebra.smul_def _ _
      exact Ideal.mem_span_singleton.mpr ⟨_, hx_sum⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      ext i
      dsimp only [f₀, LinearMap.coe_mk, AddHom.coe_mk]
      have hy : tB * y = Polynomial.X • y := (Algebra.smul_def Polynomial.X y).symm
      rw [hy, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul,
        Polynomial.eval_X, zero_mul]
      rfl
  let eJ : (B ⧸ J) ≃ₗ[K] (Fin d → K) :=
    (Submodule.quotEquivOfEq (J.restrictScalars K) (LinearMap.ker f₀) hf₀_ker.symm).trans
      (f₀.quotKerEquivOfSurjective hf₀_surj)
  have hfin_BJ : Module.Finite K (B ⧸ J) := Module.Finite.equiv eJ.symm
  refine ⟨hfin_BJ, ?_⟩
  let M : Matrix (Fin d) (Fin d) (Polynomial K) :=
    LinearMap.toMatrix b b (LinearMap.mulLeft (Polynomial K) a)
  let ev : Polynomial K →+* K := Polynomial.evalRingHom 0
  let M₀ : Matrix (Fin d) (Fin d) K := M.map ev
  let pb : Basis (Fin d) K (Fin d → K) := Pi.basisFun K (Fin d)
  have hconj : Matrix.toLin pb pb M₀ =
      eJ.toLinearMap ∘ₗ
        (LinearMap.mulLeft K (Ideal.Quotient.mk J a) : (B ⧸ J) →ₗ[K] (B ⧸ J)) ∘ₗ
        eJ.symm.toLinearMap := by
    refine pb.ext fun j ↦ ?_
    have hej_symm : eJ.symm (pb j) = Ideal.Quotient.mk J (b j) := by
      apply eJ.injective
      rw [eJ.apply_symm_apply]
      ext i
      change pb j i = (b.repr (b j) i).eval 0
      simp only [pb, Pi.basisFun_apply, Basis.repr_self, Finsupp.single_apply]
      split_ifs with h
      · subst h; simp
      · simp [h]
    rw [LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply, Function.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, hej_symm]
    change (Matrix.toLin pb pb M₀) (pb j) = f₀ (a * b j)
    rw [Matrix.toLin_self]
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp only [pb, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      change (M i j).eval 0 = (b.repr (a * b j) i).eval 0
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
    · intro k _ hk
      simp [pb, Pi.basisFun_apply, Pi.single_eq_of_ne hk.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [← LinearMap.det_toMatrix b,
    show LinearMap.toMatrix b b (LinearMap.mulLeft (Polynomial K) a) = M from rfl,
    ← Polynomial.coe_evalRingHom 0, RingHom.map_det,
    show (Polynomial.evalRingHom 0).mapMatrix M = M₀ from rfl,
    ← LinearMap.det_toLin pb M₀, hconj, LinearMap.det_conj]

/-- A `K[T]`-basis of a finite free domain `B` pushes forward to a `K(T)`-basis of `Frac(B)`. -/
noncomputable def basisFractionRing {K : Type u} [Field K] {d : ℕ}
    {B E : Type u} [CommRing B] [IsDomain B] [Field E]
    [Algebra (Polynomial K) B] [Algebra (FractionRing (Polynomial K)) E]
    [Algebra B E] [IsFractionRing B E]
    (hcompat : ∀ p : Polynomial K, algebraMap B E (algebraMap (Polynomial K) B p) =
      algebraMap (FractionRing (Polynomial K)) E
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) p))
    (b : Basis (Fin d) (Polynomial K) B) :
    Basis (Fin d) (FractionRing (Polynomial K)) E := by
  classical
  let F := FractionRing (Polynomial K)
  have hli : LinearIndependent F (fun i ↦ algebraMap B E (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose p q hq hpq using fun j ↦ IsFractionRing.div_surjective (A := Polynomial K) (g j)
    let Q : Polynomial K := ∏ j : Fin d, (q j : Polynomial K)
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (hq j)
    have hQ_eq : ∀ j, algebraMap (Polynomial K) F Q * g j =
        algebraMap (Polynomial K) F
          (p j * ∏ k ∈ Finset.univ.erase j, (q k : Polynomial K)) := by
      intro j
      have hQj : Q = (q j : Polynomial K) *
          ∏ k ∈ Finset.univ.erase j, (q k : Polynomial K) :=
        (Finset.mul_prod_erase Finset.univ
          (fun k ↦ (q k : Polynomial K)) (Finset.mem_univ j)).symm
      rw [hQj, map_mul, mul_comm (algebraMap (Polynomial K) F (q j : Polynomial K)), mul_assoc,
        ← hpq j, mul_div_cancel₀ _ (by
          rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact nonZeroDivisors.ne_zero (hq j)),
        mul_comm, ← map_mul]
    let c : Fin d → Polynomial K :=
      fun j ↦ p j * ∏ k ∈ Finset.univ.erase j, (q k : Polynomial K)
    have hsum0 : algebraMap B E (∑ j, c j • b j) = 0 := by
      calc algebraMap B E (∑ j, c j • b j)
          = ∑ j, algebraMap F E (algebraMap (Polynomial K) F (c j)) * algebraMap B E (b j) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Algebra.smul_def, map_mul, hcompat]
        _ = ∑ j, (algebraMap F E (algebraMap (Polynomial K) F Q) * algebraMap F E (g j)) *
              algebraMap B E (b j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← map_mul, ← hQ_eq j]
        _ = algebraMap F E (algebraMap (Polynomial K) F Q) *
              ∑ j, g j • algebraMap B E (b j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Algebra.smul_def, mul_assoc]
        _ = 0 := by rw [hg, mul_zero]
    have hsumB : ∑ j, c j • b j = 0 :=
      IsFractionRing.injective B E (hsum0.trans (map_zero _).symm)
    have hci : c i = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hsumB i
    have hQi : algebraMap (Polynomial K) F Q ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact hQ_ne
    have hprod_gi : algebraMap (Polynomial K) F Q * g i = 0 := by
      rw [hQ_eq i]
      dsimp only [c] at hci
      rw [hci, map_zero]
    exact (mul_eq_zero.mp hprod_gi).resolve_left hQi
  let V : Submodule F E := Submodule.span F (Set.range (fun i ↦ algebraMap B E (b i)))
  have hfin_V : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range _)
  have hmem_B : ∀ y : B, algebraMap B E y ∈ V := by
    intro y
    rw [← b.sum_repr y, map_sum]
    refine Submodule.sum_mem V fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hcompat, ← Algebra.smul_def]
    exact Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩)
  have htop : V = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨num, den, hden, hx⟩ := IsFractionRing.div_surjective (A := B) x
    have hden_ne : algebraMap B E (den : B) ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact nonZeroDivisors.ne_zero hden
    let m_den : V →ₗ[F] V :=
      { toFun := fun v ↦ ⟨algebraMap B E (den : B) * v.1, by
          refine Submodule.span_induction (fun y hy ↦ ?_) ?_ ?_ ?_ v.2
          · obtain ⟨j, rfl⟩ := hy
            rw [← map_mul]; exact hmem_B _
          · rw [mul_zero]; exact V.zero_mem
          · intro u w _ _ hu hw; rw [mul_add]; exact V.add_mem hu hw
          · intro r u _ hu; rw [mul_smul_comm]; exact V.smul_mem r hu⟩
        map_add' := fun u w ↦ Subtype.ext (mul_add _ u.1 w.1)
        map_smul' := fun r u ↦ Subtype.ext (mul_smul_comm r _ u.1) }
    have hm_inj : Function.Injective m_den := by
      intro u w huw
      exact Subtype.ext (mul_left_cancel₀ hden_ne (congrArg Subtype.val huw))
    have hm_surj : Function.Surjective m_den := LinearMap.surjective_of_injective hm_inj
    obtain ⟨w, hw⟩ := hm_surj ⟨algebraMap B E num, hmem_B num⟩
    have hx_eq : x = w.1 := by
      rw [← hx, div_eq_iff hden_ne, mul_comm]
      exact (congrArg Subtype.val hw).symm
    rw [hx_eq]
    exact w.2
  exact Basis.mk hli htop.ge

@[simp]
theorem basisFractionRing_apply {K : Type u} [Field K] {d : ℕ}
    {B E : Type u} [CommRing B] [IsDomain B] [Field E]
    [Algebra (Polynomial K) B] [Algebra (FractionRing (Polynomial K)) E]
    [Algebra B E] [IsFractionRing B E]
    (hcompat : ∀ p : Polynomial K, algebraMap B E (algebraMap (Polynomial K) B p) =
      algebraMap (FractionRing (Polynomial K)) E
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) p))
    (b : Basis (Fin d) (Polynomial K) B) (i : Fin d) :
    basisFractionRing hcompat b i = algebraMap B E (b i) := by
  dsimp only [basisFractionRing]
  rw [Basis.coe_mk]

/-- Algebraic core of Weil reciprocity for two finite free `K[T]` / `K[S]` models of `E` glued
along `S = T⁻¹`. -/
theorem weil_algebraic_core {K : Type u} [Field K] {E : Type u} [Field E] [Algebra K E]
    (t : Eˣ) (ht : ∀ p : Polynomial K, Polynomial.aeval (t : E) p = 0 → p = 0)
    {d₀ d₁ : ℕ}
    {B₀ B₁ : Type u} [CommRing B₀] [IsDomain B₀] [CommRing B₁] [IsDomain B₁]
    [Algebra K B₀] [Algebra (Polynomial K) B₀] [IsScalarTower K (Polynomial K) B₀]
    [Algebra B₀ E] [IsScalarTower K B₀ E] [IsFractionRing B₀ E]
    [Algebra K B₁] [Algebra (Polynomial K) B₁] [IsScalarTower K (Polynomial K) B₁]
    [Algebra B₁ E] [IsScalarTower K B₁ E] [IsFractionRing B₁ E]
    (ht₀ : algebraMap B₀ E (algebraMap (Polynomial K) B₀ Polynomial.X) = (t : E))
    (ht₁ : algebraMap B₁ E (algebraMap (Polynomial K) B₁ Polynomial.X) = ((t⁻¹ : Eˣ) : E))
    (b₀ : Basis (Fin d₀) (Polynomial K) B₀) (b₁ : Basis (Fin d₁) (Polynomial K) B₁)
    (k : ℕ) (a₀ b₀_el : B₀) (ha₀ : a₀ ≠ 0) (hb₀ : b₀_el ≠ 0)
    (a₁ b₁_el : B₁)
    (ha₁ : algebraMap B₁ E a₁ = ((t⁻¹ : Eˣ) : E) ^ k * algebraMap B₀ E a₀)
    (hb₁ : algebraMap B₁ E b₁_el = ((t⁻¹ : Eˣ) : E) ^ k * algebraMap B₀ E b₀_el)
    (h_unit_a₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {a₀})
      (algebraMap (Polynomial K) B₀ Polynomial.X)))
    (h_unit_b₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {b₀_el})
      (algebraMap (Polynomial K) B₀ Polynomial.X)))
    (h_unit_a₁ : IsUnit (Ideal.Quotient.mk (Ideal.span {a₁})
      (algebraMap (Polynomial K) B₁ Polynomial.X)))
    (h_unit_b₁ : IsUnit (Ideal.Quotient.mk (Ideal.span {b₁_el})
      (algebraMap (Polynomial K) B₁ Polynomial.X))) :
    let J₀ : Ideal B₀ := Ideal.span {algebraMap (Polynomial K) B₀ Polynomial.X}
    let J₁ : Ideal B₁ := Ideal.span {algebraMap (Polynomial K) B₁ Polynomial.X}
    let I_a₀ : Ideal B₀ := Ideal.span {a₀}
    let I_b₀ : Ideal B₀ := Ideal.span {b₀_el}
    let X₀ := algebraMap (Polynomial K) B₀ Polynomial.X
    Module.Finite K (B₀ ⧸ J₀) ∧
    Module.Finite K (B₁ ⧸ J₁) ∧
    Module.Finite K (B₀ ⧸ I_a₀) ∧
    Module.Finite K (B₀ ⧸ I_b₀) ∧
    (LinearMap.mulLeft K (Ideal.Quotient.mk J₀ a₀) :
      (B₀ ⧸ J₀) →ₗ[K] (B₀ ⧸ J₀)).det *
      (LinearMap.mulLeft K (Ideal.Quotient.mk J₁ b₁_el) :
        (B₁ ⧸ J₁) →ₗ[K] (B₁ ⧸ J₁)).det *
      (LinearMap.mulLeft K (Ideal.Quotient.mk I_b₀ X₀) :
        (B₀ ⧸ I_b₀) →ₗ[K] (B₀ ⧸ I_b₀)).det =
    (LinearMap.mulLeft K (Ideal.Quotient.mk J₀ b₀_el) :
      (B₀ ⧸ J₀) →ₗ[K] (B₀ ⧸ J₀)).det *
      (LinearMap.mulLeft K (Ideal.Quotient.mk J₁ a₁) :
        (B₁ ⧸ J₁) →ₗ[K] (B₁ ⧸ J₁)).det *
      (LinearMap.mulLeft K (Ideal.Quotient.mk I_a₀ X₀) :
        (B₀ ⧸ I_a₀) →ₗ[K] (B₀ ⧸ I_a₀)).det := by
  classical
  have ha₁_ne : a₁ ≠ 0 := by
    intro h0
    have h1 : algebraMap B₁ E a₁ = 0 := by rw [h0, map_zero]
    rw [ha₁, mul_eq_zero] at h1
    rcases h1 with ht_0 | ha₀_0
    · exact Units.ne_zero (t⁻¹ ^ k) ht_0
    · exact ha₀ (IsFractionRing.injective B₀ E (ha₀_0.trans (map_zero _).symm))
  have hb₁_ne : b₁_el ≠ 0 := by
    intro h0
    have h1 : algebraMap B₁ E b₁_el = 0 := by rw [h0, map_zero]
    rw [hb₁, mul_eq_zero] at h1
    rcases h1 with ht_0 | hb₀_0
    · exact Units.ne_zero (t⁻¹ ^ k) ht_0
    · exact hb₀ (IsFractionRing.injective B₀ E (hb₀_0.trans (map_zero _).symm))
  have hsnf_a₀ := smith_poly_det_mul_quot b₀ ha₀
  have hsnf_b₀ := smith_poly_det_mul_quot b₀ hb₀
  have hsnf_a₁ := smith_poly_det_mul_quot b₁ ha₁_ne
  have hsnf_b₁ := smith_poly_det_mul_quot b₁ hb₁_ne
  have hqX_a₀ := det_quotX_eq_poly_eval_zero b₀ a₀
  have hqX_b₀ := det_quotX_eq_poly_eval_zero b₀ b₀_el
  have hqX_a₁ := det_quotX_eq_poly_eval_zero b₁ a₁
  have hqX_b₁ := det_quotX_eq_poly_eval_zero b₁ b₁_el
  refine ⟨hqX_a₀.1, hqX_a₁.1, hsnf_a₀.1, hsnf_b₀.1, ?_⟩
  let F := FractionRing (Polynomial K)
  let ev₀ : Polynomial K →ₐ[K] E := Polynomial.aeval (t : E)
  let ev₁ : Polynomial K →ₐ[K] E := Polynomial.aeval ((t⁻¹ : Eˣ) : E)
  have hev₀_inj : Function.Injective ev₀ :=
    (injective_iff_map_eq_zero ev₀).mpr ht
  have ht_inv : ∀ p : Polynomial K, Polynomial.aeval ((t⁻¹ : Eˣ) : E) p = 0 → p = 0 := by
    intro p hp
    have hmul : Polynomial.aeval (t : E) p.reverse = 0 := by
      have h0 : p.eval₂ (algebraMap K E) ((t⁻¹ : Eˣ) : E) = 0 := hp
      have hr := @Polynomial.eval₂_reverse_mul_pow _ _ _ _ (algebraMap K E) ((t⁻¹ : Eˣ) : E)
        (Units.isUnit t⁻¹).invertible p
      rw [h0] at hr
      have hinvOf_t : @Invertible.invOf E _ _ ((t⁻¹ : Eˣ) : E)
          (Units.isUnit t⁻¹).invertible = (t : E) :=
        @invOf_eq_right_inv E _ ((t⁻¹ : Eˣ) : E) (t : E)
          (Units.isUnit t⁻¹).invertible (by simp)
      rw [hinvOf_t] at hr
      have hne : ((t⁻¹ : Eˣ) : E) ^ p.natDegree ≠ 0 := Units.ne_zero (t⁻¹ ^ p.natDegree)
      exact (mul_eq_zero.mp hr).resolve_right hne
    have hprev := ht p.reverse hmul
    by_contra hp0
    have htop := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hcoeff0 : (p.reverse).coeff 0 = p.leadingCoeff := Polynomial.coeff_zero_reverse p
    rw [hprev, Polynomial.coeff_zero] at hcoeff0
    exact htop hcoeff0.symm
  let φ₀ : F →ₐ[K] E :=
    { toRingHom := IsFractionRing.lift (g := ev₀.toRingHom) hev₀_inj
      commutes' := fun c ↦ by
        change IsFractionRing.lift hev₀_inj (algebraMap (Polynomial K) F (Polynomial.C c)) = _
        rw [IsFractionRing.lift_algebraMap]
        exact ev₀.commutes c }
  have hB₀_poly : ∀ p : Polynomial K,
      algebraMap B₀ E (algebraMap (Polynomial K) B₀ p) = ev₀ p := by
    let g : Polynomial K →ₐ[K] E :=
      { toRingHom := (algebraMap B₀ E).comp (algebraMap (Polynomial K) B₀)
        commutes' := fun c ↦ by
          change algebraMap B₀ E
            (algebraMap (Polynomial K) B₀ (algebraMap K (Polynomial K) c)) = _
          rw [← IsScalarTower.algebraMap_apply K (Polynomial K) B₀ c,
            ← IsScalarTower.algebraMap_apply K B₀ E c] }
    have hg_eq : g = ev₀ := Polynomial.algHom_ext (by
      change algebraMap B₀ E (algebraMap (Polynomial K) B₀ Polynomial.X) = ev₀ Polynomial.X
      rw [Polynomial.aeval_X]; exact ht₀)
    intro p; exact congrArg (fun f ↦ f p) hg_eq
  have hB₁_poly : ∀ p : Polynomial K,
      algebraMap B₁ E (algebraMap (Polynomial K) B₁ p) = ev₁ p := by
    let g : Polynomial K →ₐ[K] E :=
      { toRingHom := (algebraMap B₁ E).comp (algebraMap (Polynomial K) B₁)
        commutes' := fun c ↦ by
          change algebraMap B₁ E (algebraMap (Polynomial K) B₁
            (algebraMap K (Polynomial K) c)) = _
          rw [← IsScalarTower.algebraMap_apply K (Polynomial K) B₁ c,
            ← IsScalarTower.algebraMap_apply K B₁ E c] }
    have hg_eq : g = ev₁ := Polynomial.algHom_ext (by
      change algebraMap B₁ E (algebraMap (Polynomial K) B₁ Polynomial.X) = ev₁ Polynomial.X
      rw [Polynomial.aeval_X]; exact ht₁)
    intro p; exact congrArg (fun f ↦ f p) hg_eq
  let _ : Algebra F E := φ₀.toRingHom.toAlgebra
  have hcompat0 : ∀ p : Polynomial K, algebraMap B₀ E (algebraMap (Polynomial K) B₀ p) =
      algebraMap F E (algebraMap (Polynomial K) F p) := fun p ↦ by
    change algebraMap B₀ E (algebraMap (Polynomial K) B₀ p) =
      φ₀ (algebraMap (Polynomial K) F p)
    rw [hB₀_poly p]
    change ev₀ p = IsFractionRing.lift hev₀_inj (algebraMap (Polynomial K) F p)
    rw [IsFractionRing.lift_algebraMap]; rfl
  let b₀_E : Basis (Fin d₀) F E := basisFractionRing (B := B₀) (E := E) hcompat0 b₀
  let X_F : F := algebraMap (Polynomial K) F Polynomial.X
  have hX_F_ne : X_F ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact Polynomial.X_ne_zero
  let τ : Polynomial K →+* F := Polynomial.eval₂RingHom (algebraMap K F) X_F⁻¹
  have hφ₀_τ : ∀ p : Polynomial K, φ₀ (τ p) = ev₁ p := by
    intro p
    let g₁ : Polynomial K →ₐ[K] E :=
      { toRingHom := φ₀.toRingHom.comp τ
        commutes' := fun c ↦ by
          change φ₀ (Polynomial.eval₂ (algebraMap K F) X_F⁻¹ (Polynomial.C c)) = _
          rw [Polynomial.eval₂_C]
          exact φ₀.commutes c }
    have hg₁ : g₁ = ev₁ := Polynomial.algHom_ext (by
      change φ₀ (Polynomial.eval₂ (algebraMap K F) X_F⁻¹ Polynomial.X) = ev₁ Polynomial.X
      rw [Polynomial.eval₂_X, Polynomial.aeval_X, map_inv₀]
      have hX_eq : φ₀ X_F = (t : E) := by
        change IsFractionRing.lift hev₀_inj (algebraMap (Polynomial K) F Polynomial.X) = (t : E)
        rw [IsFractionRing.lift_algebraMap]
        exact Polynomial.aeval_X (t : E)
      rw [hX_eq, ← Units.val_inv_eq_inv_val t])
    exact congrArg (fun f ↦ f p) hg₁
  have hτ_inj : Function.Injective τ := by
    intro p q hpq
    have h1 : ev₁ p = ev₁ q := by rw [← hφ₀_τ p, ← hφ₀_τ q, hpq]
    exact (injective_iff_map_eq_zero ev₁).mpr ht_inv h1
  let σ : F →+* F := IsFractionRing.lift (g := τ) hτ_inj
  have hσ_poly : ∀ p : Polynomial K, σ (algebraMap (Polynomial K) F p) = τ p := fun p ↦
    IsFractionRing.lift_algebraMap hτ_inj p
  have hev₁_inj : Function.Injective ev₁.toRingHom :=
    (injective_iff_map_eq_zero ev₁.toRingHom).mpr ht_inv
  have hφ₀_σ : ∀ x : F,
      φ₀ (σ x) = IsFractionRing.lift (g := ev₁.toRingHom) hev₁_inj x := by
    intro x
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) x
    have hq_ne : algebraMap (Polynomial K) F (q : Polynomial K) ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact nonZeroDivisors.ne_zero hq
    rw [map_div₀, map_div₀, map_div₀, hσ_poly, hσ_poly, hφ₀_τ, hφ₀_τ,
      IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    rfl
  have hσ_invol : σ.comp σ = RingHom.id F := by
    refine IsFractionRing.ringHom_ext (A := Polynomial K) ?_
    intro x
    induction x using Polynomial.induction_on' with
    | add p q hp hq =>
      change σ (σ (algebraMap (Polynomial K) F (p + q))) =
        algebraMap (Polynomial K) F (p + q)
      rw [map_add, map_add, map_add]
      rw [RingHom.comp_apply, RingHom.id_apply] at hp hq
      rw [hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      change σ (σ (algebraMap (Polynomial K) F (Polynomial.C a * Polynomial.X ^ n))) =
        algebraMap (Polynomial K) F (Polynomial.C a * Polynomial.X ^ n)
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      have hC_eq : τ (Polynomial.C a) = algebraMap (Polynomial K) F (Polynomial.C a) := by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact (IsScalarTower.algebraMap_apply K (Polynomial K) F a).symm
      have hCa : σ (σ (algebraMap (Polynomial K) F (Polynomial.C a))) =
          algebraMap (Polynomial K) F (Polynomial.C a) := by
        rw [hσ_poly, hC_eq, hσ_poly, hC_eq]
      have hX : σ (σ X_F) = X_F := by
        rw [show σ X_F = τ Polynomial.X from hσ_poly Polynomial.X,
          show τ Polynomial.X = X_F⁻¹ from by simp [τ], map_inv₀,
          show σ X_F = X_F⁻¹ from (hσ_poly Polynomial.X).trans (by simp [τ]), inv_inv]
      rw [hCa, show algebraMap (Polynomial K) F Polynomial.X = X_F from rfl, hX]
  have hσ_self : ∀ x : F, σ (σ x) = x := fun x ↦ RingHom.congr_fun hσ_invol x
  have hli₁ : LinearIndependent F (fun i ↦ algebraMap B₁ E (b₁ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let g' : Fin d₁ → F := fun j ↦ σ (g j)
    choose p q hq hpq using fun j ↦ IsFractionRing.div_surjective (A := Polynomial K) (g' j)
    let Q : Polynomial K := ∏ j : Fin d₁, (q j : Polynomial K)
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (hq j)
    have hQ_eq : ∀ j, algebraMap (Polynomial K) F Q * g' j =
        algebraMap (Polynomial K) F
          (p j * ∏ l ∈ Finset.univ.erase j, (q l : Polynomial K)) := by
      intro j
      have hQj : Q = (q j : Polynomial K) *
          ∏ l ∈ Finset.univ.erase j, (q l : Polynomial K) :=
        (Finset.mul_prod_erase Finset.univ
          (fun l ↦ (q l : Polynomial K)) (Finset.mem_univ j)).symm
      rw [hQj, map_mul, mul_comm (algebraMap (Polynomial K) F (q j : Polynomial K)), mul_assoc,
        ← hpq j, mul_div_cancel₀ _ (by
          rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact nonZeroDivisors.ne_zero (hq j))]
      rw [mul_comm, ← map_mul]
    let c : Fin d₁ → Polynomial K :=
      fun j ↦ p j * ∏ l ∈ Finset.univ.erase j, (q l : Polynomial K)
    have hsum0 : algebraMap B₁ E (∑ j, c j • b₁ j) = 0 := by
      calc algebraMap B₁ E (∑ j, c j • b₁ j)
          = ∑ j, ev₁ (c j) * algebraMap B₁ E (b₁ j) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Algebra.smul_def, map_mul, hB₁_poly]
        _ = ∑ j, φ₀ (σ (algebraMap (Polynomial K) F (c j))) * algebraMap B₁ E (b₁ j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hσ_poly, hφ₀_τ]
        _ = ∑ j, φ₀ (σ (algebraMap (Polynomial K) F Q * g' j)) *
              algebraMap B₁ E (b₁ j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hQ_eq j]
        _ = φ₀ (σ (algebraMap (Polynomial K) F Q)) *
              ∑ j, g j • algebraMap B₁ E (b₁ j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_mul, map_mul, show σ (g' j) = g j from hσ_self (g j), mul_assoc]
              rfl
        _ = 0 := by rw [hg, mul_zero]
    have hsumB : ∑ j, c j • b₁ j = 0 :=
      IsFractionRing.injective B₁ E (hsum0.trans (map_zero _).symm)
    have hci : c i = 0 := Fintype.linearIndependent_iff.mp b₁.linearIndependent c hsumB i
    have hQi : algebraMap (Polynomial K) F Q ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact hQ_ne
    have hprod_gi : algebraMap (Polynomial K) F Q * g' i = 0 := by
      rw [hQ_eq i]
      dsimp only [c] at hci
      rw [hci, map_zero]
    have hg'i : g' i = 0 := (mul_eq_zero.mp hprod_gi).resolve_left hQi
    calc g i = σ (g' i) := (hσ_self (g i)).symm
      _ = 0 := by rw [hg'i, map_zero]
  let V₁ : Submodule F E := Submodule.span F (Set.range (fun i ↦ algebraMap B₁ E (b₁ i)))
  have hfin_V₁ : Module.Finite F V₁ := Module.Finite.span_of_finite F (Set.finite_range _)
  have hmem_B₁ : ∀ y : B₁, algebraMap B₁ E y ∈ V₁ := by
    intro y
    rw [← b₁.sum_repr y, map_sum]
    refine Submodule.sum_mem V₁ fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hB₁_poly, ← hφ₀_τ, ← hσ_poly]
    exact Submodule.smul_mem V₁ _ (Submodule.subset_span ⟨j, rfl⟩)
  have htop₁ : V₁ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨num, den, hden, hx⟩ := IsFractionRing.div_surjective (A := B₁) x
    have hden_ne : algebraMap B₁ E (den : B₁) ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact nonZeroDivisors.ne_zero hden
    let m_den : V₁ →ₗ[F] V₁ :=
      { toFun := fun v ↦ ⟨algebraMap B₁ E (den : B₁) * v.1, by
          refine Submodule.span_induction (fun y hy ↦ ?_) ?_ ?_ ?_ v.2
          · obtain ⟨j, rfl⟩ := hy
            rw [← map_mul]; exact hmem_B₁ _
          · rw [mul_zero]; exact V₁.zero_mem
          · intro u w _ _ hu hw; rw [mul_add]; exact V₁.add_mem hu hw
          · intro r u _ hu; rw [mul_smul_comm]; exact V₁.smul_mem r hu⟩
        map_add' := fun u w ↦ Subtype.ext (mul_add _ u.1 w.1)
        map_smul' := fun r u ↦ Subtype.ext (mul_smul_comm r _ u.1) }
    have hm_inj : Function.Injective m_den := by
      intro u w huw
      exact Subtype.ext (mul_left_cancel₀ hden_ne (congrArg Subtype.val huw))
    have hm_surj : Function.Surjective m_den := LinearMap.surjective_of_injective hm_inj
    obtain ⟨w, hw⟩ := hm_surj ⟨algebraMap B₁ E num, hmem_B₁ num⟩
    have hx_eq : x = w.1 := by
      rw [← hx, div_eq_iff hden_ne, mul_comm]
      exact (congrArg Subtype.val hw).symm
    rw [hx_eq]; exact w.2
  let b₁_E : Basis (Fin d₁) F E := Basis.mk hli₁ htop₁.ge
  have hP₀_eq : ∀ x₀ : B₀,
      ev₀ ((LinearMap.mulLeft (Polynomial K) x₀ : B₀ →ₗ[Polynomial K] B₀).det) =
        φ₀ ((LinearMap.mulLeft F (algebraMap B₀ E x₀) : E →ₗ[F] E).det) := by
    intro x₀
    rw [← LinearMap.det_toMatrix b₀, ← LinearMap.det_toMatrix b₀_E]
    have hmap : ((algebraMap (Polynomial K) F).mapMatrix
        (LinearMap.toMatrix b₀ b₀ (LinearMap.mulLeft (Polynomial K) x₀))) =
        LinearMap.toMatrix b₀_E b₀_E (LinearMap.mulLeft F (algebraMap B₀ E x₀)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
        LinearMap.mulLeft_apply]
      have hsumE : algebraMap B₀ E x₀ * algebraMap B₀ E (b₀ j) =
          ∑ l, algebraMap (Polynomial K) F (b₀.repr (x₀ * b₀ j) l) •
            b₀_E l := by
        calc algebraMap B₀ E x₀ * algebraMap B₀ E (b₀ j)
            = algebraMap B₀ E (x₀ * b₀ j) := (map_mul _ _ _).symm
          _ = algebraMap B₀ E (∑ l, b₀.repr (x₀ * b₀ j) l • b₀ l) :=
              by rw [b₀.sum_repr]
          _ = ∑ l, algebraMap B₀ E (b₀.repr (x₀ * b₀ j) l • b₀ l) := map_sum _ _ _
          _ = ∑ l, algebraMap (Polynomial K) F (b₀.repr (x₀ * b₀ j) l) • b₀_E l :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [Algebra.smul_def, map_mul, hcompat0, Algebra.smul_def,
                  basisFractionRing_apply]
      have hcoord := congrArg (fun z ↦ b₀_E.repr z i) hsumE
      rw [map_sum, finsupp_sum_apply, Finset.sum_eq_single i] at hcoord
      · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
        rw [basisFractionRing_apply]
        exact hcoord.symm
      · intro l _ hl
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hl), smul_eq_mul, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [← hmap, ← RingHom.map_det]
    exact (IsFractionRing.lift_algebraMap hev₀_inj _).symm
  have hP₁_eq : ∀ x₁ : B₁,
      ev₁ ((LinearMap.mulLeft (Polynomial K) x₁ : B₁ →ₗ[Polynomial K] B₁).det) =
        φ₀ ((LinearMap.mulLeft F (algebraMap B₁ E x₁) : E →ₗ[F] E).det) := by
    intro x₁
    rw [← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix b₁_E]
    have hmap : ((σ.comp (algebraMap (Polynomial K) F)).mapMatrix
        (LinearMap.toMatrix b₁ b₁ (LinearMap.mulLeft (Polynomial K) x₁))) =
        LinearMap.toMatrix b₁_E b₁_E (LinearMap.mulLeft F (algebraMap B₁ E x₁)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.coe_comp,
        Function.comp_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
      have hsumE : algebraMap B₁ E x₁ * algebraMap B₁ E (b₁ j) =
          ∑ l, σ (algebraMap (Polynomial K) F (b₁.repr (x₁ * b₁ j) l)) • b₁_E l := by
        calc algebraMap B₁ E x₁ * algebraMap B₁ E (b₁ j)
            = algebraMap B₁ E (x₁ * b₁ j) := (map_mul _ _ _).symm
          _ = algebraMap B₁ E (∑ l, b₁.repr (x₁ * b₁ j) l • b₁ l) :=
              by rw [b₁.sum_repr]
          _ = ∑ l, algebraMap B₁ E (b₁.repr (x₁ * b₁ j) l • b₁ l) := map_sum _ _ _
          _ = ∑ l, σ (algebraMap (Polynomial K) F (b₁.repr (x₁ * b₁ j) l)) • b₁_E l :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [Algebra.smul_def, map_mul, hB₁_poly, ← hφ₀_τ, ← hσ_poly]
                change algebraMap F E (σ (algebraMap (Polynomial K) F _)) * _ = _
                rw [← Algebra.smul_def,
                  show b₁_E l = algebraMap B₁ E (b₁ l) from congr_fun (Basis.coe_mk _ _) l]
      have hcoord := congrArg (fun z ↦ b₁_E.repr z i) hsumE
      rw [map_sum, finsupp_sum_apply, Finset.sum_eq_single i] at hcoord
      · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
        rw [show b₁_E j = algebraMap B₁ E (b₁ j) from congr_fun (Basis.coe_mk _ _) j]
        exact hcoord.symm
      · intro l _ hl
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hl), smul_eq_mul, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [← hmap, ← RingHom.map_det, RingHom.coe_comp, Function.comp_apply, hσ_poly, hφ₀_τ]
  have hnorm_key : ∀ (x₀ : B₀) (x₁ : B₁),
      algebraMap B₁ E x₁ = ((t⁻¹ : Eˣ) : E) ^ k * algebraMap B₀ E x₀ →
      ev₁ ((LinearMap.mulLeft (Polynomial K) x₁ : B₁ →ₗ[Polynomial K] B₁).det) =
        ((t⁻¹ : Eˣ) : E) ^ (k * d₀) *
          ev₀ ((LinearMap.mulLeft (Polynomial K) x₀ : B₀ →ₗ[Polynomial K] B₀).det) := by
    intro x₀ x₁ hx
    rw [hP₀_eq x₀, hP₁_eq x₁]
    have hsmul : (LinearMap.mulLeft F (algebraMap B₁ E x₁) : E →ₗ[F] E) =
        (X_F⁻¹ ^ k) • (LinearMap.mulLeft F (algebraMap B₀ E x₀) : E →ₗ[F] E) := by
      ext z
      simp only [LinearMap.mulLeft_apply, LinearMap.smul_apply]
      have hφX_inv : φ₀ (X_F⁻¹ ^ k) = ((t⁻¹ : Eˣ) : E) ^ k := by
        rw [map_pow, map_inv₀]
        have hX_eq : φ₀ X_F = (t : E) := by
          change IsFractionRing.lift hev₀_inj (algebraMap (Polynomial K) F Polynomial.X) = (t : E)
          rw [IsFractionRing.lift_algebraMap]
          exact Polynomial.aeval_X (t : E)
        rw [hX_eq, ← Units.val_inv_eq_inv_val t]
      change algebraMap B₁ E x₁ * z = φ₀ (X_F⁻¹ ^ k) * (algebraMap B₀ E x₀ * z)
      rw [hφX_inv, hx, mul_assoc]
    have hfinE : Module.finrank F E = d₀ := by
      rw [Module.finrank_eq_card_basis b₀_E, Fintype.card_fin]
    have hdet := congrArg LinearMap.det hsmul
    rw [LinearMap.det_smul, hfinE] at hdet
    have hdet' := congrArg φ₀ hdet
    rw [map_mul, map_pow] at hdet'
    have hφX_inv : φ₀ (X_F⁻¹ ^ k) = ((t⁻¹ : Eˣ) : E) ^ k := by
      rw [map_pow, map_inv₀]
      have hX_eq : φ₀ X_F = (t : E) := by
        change IsFractionRing.lift hev₀_inj (algebraMap (Polynomial K) F Polynomial.X) = (t : E)
        rw [IsFractionRing.lift_algebraMap]
        exact Polynomial.aeval_X (t : E)
      rw [hX_eq, ← Units.val_inv_eq_inv_val t]
    rw [hφX_inv, ← pow_mul] at hdet'
    exact hdet'
  have hrev_key : ∀ (x₀ : B₀) (x₁ : B₁), x₀ ≠ 0 →
      algebraMap B₁ E x₁ = ((t⁻¹ : Eˣ) : E) ^ k * algebraMap B₀ E x₀ →
      IsUnit (Ideal.Quotient.mk (Ideal.span {x₀})
        (algebraMap (Polynomial K) B₀ Polynomial.X)) →
      IsUnit (Ideal.Quotient.mk (Ideal.span {x₁})
        (algebraMap (Polynomial K) B₁ Polynomial.X)) →
      let P : Polynomial K :=
        (LinearMap.mulLeft (Polynomial K) x₀ : B₀ →ₗ[Polynomial K] B₀).det
      let Q : Polynomial K :=
        (LinearMap.mulLeft (Polynomial K) x₁ : B₁ →ₗ[Polynomial K] B₁).det
      P.natDegree = k * d₀ ∧ P.leadingCoeff = Q.eval 0 := by
    intro x₀ x₁ hx₀ hx hun₀ hun₁ P Q
    have hx₁ : x₁ ≠ 0 := by
      intro h0
      have h1 : algebraMap B₁ E x₁ = 0 := by rw [h0, map_zero]
      rw [hx, mul_eq_zero] at h1
      rcases h1 with ht0 | hx0
      · exact Units.ne_zero (t⁻¹ ^ k) ht0
      · exact hx₀ (IsFractionRing.injective B₀ E (hx0.trans (map_zero _).symm))
    have hsnf₀ := smith_poly_det_mul_quot b₀ hx₀
    have hsnf₁ := smith_poly_det_mul_quot b₁ hx₁
    have hP_eval0_ne : P.eval 0 ≠ 0 := by
      rw [hsnf₀.2.2.1]
      refine mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hsnf₀.2.1)
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) ?_
      have hu_lm : IsUnit (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x₀})
          (algebraMap (Polynomial K) B₀ Polynomial.X)) :
          (B₀ ⧸ Ideal.span {x₀}) →ₗ[K] (B₀ ⧸ Ideal.span {x₀})) :=
        hun₀.map (Algebra.lmul K (B₀ ⧸ Ideal.span {x₀})).toRingHom
      exact (LinearMap.isUnit_det _ hu_lm).ne_zero
    have hQ_eval0_ne : Q.eval 0 ≠ 0 := by
      rw [hsnf₁.2.2.1]
      refine mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hsnf₁.2.1)
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) ?_
      have hu_lm : IsUnit (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x₁})
          (algebraMap (Polynomial K) B₁ Polynomial.X)) :
          (B₁ ⧸ Ideal.span {x₁}) →ₗ[K] (B₁ ⧸ Ideal.span {x₁})) :=
        hun₁.map (Algebra.lmul K (B₁ ⧸ Ideal.span {x₁})).toRingHom
      exact (LinearMap.isUnit_det _ hu_lm).ne_zero
    have hev_rel := hnorm_key x₀ x₁ hx
    change ev₁ Q = ((t⁻¹ : Eˣ) : E) ^ (k * d₀) * ev₀ P at hev_rel
    have hrev_t := @Polynomial.eval₂_reverse_mul_pow _ _ _ _ (algebraMap K E) ((t⁻¹ : Eˣ) : E)
      (Units.isUnit t⁻¹).invertible Q
    have hinv_t : ((t⁻¹ : Eˣ) : E) * (t : E) = 1 := by simp
    have hinvOf_t : @Invertible.invOf E _ _ ((t⁻¹ : Eˣ) : E) (Units.isUnit t⁻¹).invertible =
        (t : E) :=
      @invOf_eq_right_inv E _ ((t⁻¹ : Eˣ) : E) (t : E) (Units.isUnit t⁻¹).invertible hinv_t
    rw [hinvOf_t] at hrev_t
    change ev₀ Q.reverse * ((t⁻¹ : Eˣ) : E) ^ Q.natDegree = ev₁ Q at hrev_t
    have hrev_mul : ev₀ Q.reverse = (t : E) ^ Q.natDegree * ev₁ Q := by
      calc ev₀ Q.reverse
          = ev₀ Q.reverse * (((t⁻¹ : Eˣ) : E) ^ Q.natDegree * (t : E) ^ Q.natDegree) := by
              have hinv : ((t⁻¹ : Eˣ) : E) ^ Q.natDegree * (t : E) ^ Q.natDegree = 1 := by
                rw [← mul_pow, hinv_t, one_pow]
              rw [hinv, mul_one]
        _ = (t : E) ^ Q.natDegree * (ev₀ Q.reverse * ((t⁻¹ : Eˣ) : E) ^ Q.natDegree) := by
              ring
        _ = (t : E) ^ Q.natDegree * ev₁ Q := by rw [hrev_t]
    rw [hev_rel] at hrev_mul
    have hpoly_eq_E : ev₀ (Polynomial.X ^ Q.natDegree * P) =
        ev₀ (Polynomial.X ^ (k * d₀) * Q.reverse) := by
      rw [map_mul, map_mul, map_pow, map_pow,
        show ev₀ Polynomial.X = (t : E) from Polynomial.aeval_X _]
      calc (t : E) ^ Q.natDegree * ev₀ P
          = (t : E) ^ Q.natDegree *
              (((t : E) ^ (k * d₀) * ((t⁻¹ : Eˣ) : E) ^ (k * d₀)) * ev₀ P) := by
              have hinv : (t : E) ^ (k * d₀) * ((t⁻¹ : Eˣ) : E) ^ (k * d₀) = 1 := by
                rw [← mul_pow, show (t : E) * ((t⁻¹ : Eˣ) : E) = 1 by simp, one_pow]
              rw [hinv, one_mul]
        _ = (t : E) ^ (k * d₀) *
              ((t : E) ^ Q.natDegree * (((t⁻¹ : Eˣ) : E) ^ (k * d₀) * ev₀ P)) := by
              ring
        _ = (t : E) ^ (k * d₀) * ev₀ Q.reverse := by
              rw [← hrev_mul]
    have hpoly_eq : Polynomial.X ^ Q.natDegree * P = Polynomial.X ^ (k * d₀) * Q.reverse :=
      hev₀_inj hpoly_eq_E
    have hQ_tr : Q.natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr fun h0 ↦
        hQ_eval0_ne (by rw [← Polynomial.coeff_zero_eq_eval_zero, h0]))
    have hQrev_deg : Q.reverse.natDegree = Q.natDegree := by
      rw [Polynomial.reverse_natDegree, hQ_tr, Nat.sub_zero]
    have hQrev_ne : Q.reverse ≠ 0 := by
      intro h0
      have h0' : Q = 0 := Polynomial.reverse_eq_zero.mp h0
      exact hQ_eval0_ne (by rw [h0', Polynomial.eval_zero])
    have hdeg_sum := congrArg Polynomial.natDegree hpoly_eq
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hsnf₀.2.1,
      Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hQrev_ne,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow, hQrev_deg,
      add_comm (k * d₀)] at hdeg_sum
    have hP_deg : P.natDegree = k * d₀ := Nat.add_left_cancel hdeg_sum
    have hQrev_eval0 : Q.reverse.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
      exact Polynomial.leadingCoeff_ne_zero.mpr hsnf₁.2.1
    have h_exp_le : ∀ {m n : ℕ} {f g : Polynomial K}, f.eval 0 ≠ 0 →
        Polynomial.X ^ m * f = Polynomial.X ^ n * g → n ≤ m := by
      intro m n f g hf0 hfg
      by_contra hlt
      have hmn : m < n := Nat.lt_of_not_ge hlt
      have hsub : n = m + (n - m) := (Nat.add_sub_cancel' hmn.le).symm
      rw [hsub, pow_add, mul_assoc] at hfg
      have hfc : f = Polynomial.X ^ (n - m) * g :=
        mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) hfg
      have hev := congrArg (Polynomial.eval 0) hfc
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.sub_ne_zero_of_lt hmn), zero_mul] at hev
      exact hf0 hev
    have hexp_eq : Q.natDegree = k * d₀ :=
      le_antisymm (h_exp_le hQrev_eval0 hpoly_eq.symm) (h_exp_le hP_eval0_ne hpoly_eq)
    rw [hexp_eq] at hpoly_eq
    have hPQ : P = Q.reverse := mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hpoly_eq
    refine ⟨hP_deg, ?_⟩
    rw [hPQ, Polynomial.reverse_leadingCoeff]
    change Q.coeff Q.natTrailingDegree = Q.eval 0
    rw [hQ_tr, Polynomial.coeff_zero_eq_eval_zero]
  obtain ⟨hP_deg_a, hP_lc_a⟩ := hrev_key a₀ a₁ ha₀ ha₁ h_unit_a₀ h_unit_a₁
  obtain ⟨hP_deg_b, hP_lc_b⟩ := hrev_key b₀_el b₁_el hb₀ hb₁ h_unit_b₀ h_unit_b₁
  let qX_a₁ := (LinearMap.mulLeft K (Ideal.Quotient.mk
    (Ideal.span {algebraMap (Polynomial K) B₁ Polynomial.X}) a₁)).det
  let qX_b₁ := (LinearMap.mulLeft K (Ideal.Quotient.mk
    (Ideal.span {algebraMap (Polynomial K) B₁ Polynomial.X}) b₁_el)).det
  have hPa_0 := (hqX_a₀.2).symm.trans hsnf_a₀.2.2.1
  have hPb_0 := (hqX_b₀.2).symm.trans hsnf_b₀.2.2.1
  rw [hP_lc_a, hsnf_a₀.2.2.2, hP_deg_a, hqX_a₁.2] at hPa_0
  rw [hP_lc_b, hsnf_b₀.2.2.2, hP_deg_b, hqX_b₁.2] at hPb_0
  calc (LinearMap.mulLeft K (Ideal.Quotient.mk
          (Ideal.span {algebraMap (Polynomial K) B₀ Polynomial.X}) a₀)).det *
        qX_b₁ *
        (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {b₀_el})
          (algebraMap (Polynomial K) B₀ Polynomial.X))).det
      = (qX_a₁ * (-1) ^ (k * d₀) *
          (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {a₀})
            (algebraMap (Polynomial K) B₀ Polynomial.X))).det) *
          qX_b₁ *
          (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {b₀_el})
            (algebraMap (Polynomial K) B₀ Polynomial.X))).det := by
            rw [hPa_0]
    _ = (qX_b₁ * (-1) ^ (k * d₀) *
          (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {b₀_el})
            (algebraMap (Polynomial K) B₀ Polynomial.X))).det) *
          qX_a₁ *
          (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {a₀})
            (algebraMap (Polynomial K) B₀ Polynomial.X))).det := by
            ring
    _ = (LinearMap.mulLeft K (Ideal.Quotient.mk
          (Ideal.span {algebraMap (Polynomial K) B₀ Polynomial.X}) b₀_el)).det *
          qX_a₁ *
          (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {a₀})
            (algebraMap (Polynomial K) B₀ Polynomial.X))).det := by
            rw [← hPb_0]

end PureAlgebra

end AlgebraicGeometry.CurveWeil
