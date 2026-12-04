module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.AlgebraicGeometry.IdealSheaf.TransverseSubscheme
public import PaperLib.Combinatorics.Young.DoubledPartition
public import TauCeti.AlgebraicGeometry.Grassmannian.RankLocus
public import TauCeti.RingTheory.Polynomial.HasseWronskian

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Osculating Flags, Osculating Schubert Varieties, Real Subspaces, and Wronskian Divisibility

Reusable Layer 3 infrastructure for osculating flags of the rational normal curve in
`Polynomial.degreeLT K m` (`Polynomial.degreeLT_succ_eq_degreeLE` bridges to `degreeLE`),
scheme-theoretic and subspace-level osculating Schubert varieties and cells, real Grassmannian
points over `ℂ`, and the characteristic-zero Wronskian–Schubert divisibility theorem. The
Mukhin–Tarasov–Varchenko reality and transversality theorem, its `@[megatheorem_corollary]`
consequences, and base cases and sharpness counterexamples (under standard Lean axioms) live in the
companion
pillar
leaf `PaperLib.AlgebraicGeometry.FlagVarieties.MukhinTarasovVarchenko`.

## Main declarations & Source correspondence

- `\label{def:ag-flag-osculating-flag}`, `\label{prop:ag-flag-osculating-props}`:
  `projectiveLinePointEquivOption`, `osculatingBasis`, `osculatingFlag`,
  `mem_osculatingFlag_some_iff`, `mem_osculatingFlag_none_iff`,
  `osculatingFlag_some_eq_span_iterate_derivative`, `degreeLTTaylorLinearEquiv`,
  `map_osculatingFlag_some`, `map_osculatingFlag_none`.
- `\label{def:ag-flag-osculating-schubert}`, `\label{prop:ag-flag-osculating-schubert-props}`:
  `lamPivotEmb`, `osculatingSchubertIdeal`, `osculatingSchubertSet`, `osculatingSchubertCell`,
  `osculatingSchubertIdeal_le_ker_toSchemeHom_iff`,
  `osculatingSchubertCell_subset_osculatingSchubertSet`, `osculatingSchubertSet_eq_iUnion_ge`,
  `osculatingSchubertCell_eq_sdiff`, `mem_osculatingSchubertCell_iff_forall_le`,
  `existsUnique_mem_osculatingSchubertCell`, `exists_osculatingSchubert_witness_fin2`.
- `\label{def:ag-flag-real-points}`, `\label{prop:ag-flag-real-criteria}`:
  `IsRealSubspace`, `IsRealGrassmannianPoint`, `isRealSubspace_iff_exists_basis_real`,
  `isRealSubspace_iff_conj_invariant`, `isRealSubspace_span_X`, `not_isRealSubspace_span_X_add_I`.
- `\label{thm:ag-flag-wronskian-schubert}`: `hasseWronskian_basis_change`,
  `hasseWronskian_ne_zero_of_basis`,
  `natDegree_hasseWronskian_eq_of_mem_osculatingSchubertCell_none`,
  `exact_pow_dvd_hasseWronskian_of_mem_osculatingSchubertCell_some`,
  `pow_dvd_hasseWronskian_iff_exists_osculatingSchubertSet`,
  `natDegree_hasseWronskian_le_iff_exists_osculatingSchubertSet_none`,
  `exists_osculatingSchubertSet_none_of_hasseWronskian`, and classical Wronskian versions.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial Module TensorProduct
open scoped Polynomial

namespace Module.Grassmannian

/-! ### 1. Projective line `ℙ¹(K) ≃ Option K` and osculating bases / flags -/

section OsculatingFlags

variable (K : Type*) [Field K]

/-- Canonical bijection `ℙ¹(K) = Projectivization K (Fin 2 → K) ≃ Option K` sending `[x : y]` to
`some (x / y)` when `y ≠ 0` and to `none` (`∞`) when `y = 0`. -/
noncomputable def projectiveLinePointEquivOption :
    Projectivization K (Fin 2 → K) ≃ Option K where
  toFun := Projectivization.lift
    (fun v ↦ by classical exact if v.1 1 = 0 then none else some (v.1 0 / v.1 1))
    (fun a b t ht ↦ by
      classical
      have ht0 : t ≠ 0 := fun h ↦ a.2 (by rw [ht, h, zero_smul])
      rw [ht]
      change (if (t • b.1) 1 = 0 then none else some ((t • b.1) 0 / (t • b.1) 1)) =
        if b.1 1 = 0 then none else some (b.1 0 / b.1 1)
      simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right ht0]
      split_ifs with hb
      · rfl
      · exact congrArg some (mul_div_mul_left _ _ ht0))
  invFun
    | none => Projectivization.mk K ![1, 0] (fun h ↦ one_ne_zero (congr_fun h 0))
    | some a => Projectivization.mk K ![a, 1] (fun h ↦ one_ne_zero (congr_fun h 1))
  left_inv p := by
    classical
    induction p with
    | h v hv =>
      simp only [Projectivization.lift_mk]; split_ifs with hv1
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨(v 0)⁻¹, funext fun i ↦ by fin_cases i <;> simp [hv1, inv_mul_cancel₀ hv0]⟩
      · rw [Projectivization.mk_eq_mk_iff']
        exact ⟨(v 1)⁻¹, funext fun i ↦ by
          fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hv1]⟩
  right_inv a := by classical cases a <;> simp

@[simp]
theorem projectiveLinePointEquivOption_mk_of_ne_zero (v : Fin 2 → K) (hv : v ≠ 0) (hv1 : v 1 ≠ 0) :
    projectiveLinePointEquivOption K (Projectivization.mk K v hv) = some (v 0 / v 1) := by
  classical simp [projectiveLinePointEquivOption, hv1]

@[simp]
theorem projectiveLinePointEquivOption_mk_of_eq_zero (v : Fin 2 → K) (hv : v ≠ 0) (hv1 : v 1 = 0) :
    projectiveLinePointEquivOption K (Projectivization.mk K v hv) = none := by
  classical simp [projectiveLinePointEquivOption, hv1]

@[simp]
theorem projectiveLinePointEquivOption_symm_none :
    (projectiveLinePointEquivOption K).symm none =
      Projectivization.mk K ![1, 0] (fun h ↦ one_ne_zero (congr_fun h 0)) := by
  rw [projectiveLinePointEquivOption]; rfl

@[simp]
theorem projectiveLinePointEquivOption_symm_some (a : K) :
    (projectiveLinePointEquivOption K).symm (some a) =
      Projectivization.mk K ![a, 1] (fun h ↦ one_ne_zero (congr_fun h 1)) := by
  rw [projectiveLinePointEquivOption]; rfl

/-- The translation automorphism `f(X) ↦ f(X + a)` restricted to `Polynomial.degreeLT K m`. -/
noncomputable def degreeLTTaylorLinearEquiv (m : ℕ) (a : K) :
    Polynomial.degreeLT K m ≃ₗ[K] Polynomial.degreeLT K m where
  toFun f := ⟨taylor a f.1, by rw [mem_degreeLT, degree_taylor]; exact mem_degreeLT.mp f.2⟩
  invFun f := ⟨taylor (-a) f.1, by rw [mem_degreeLT, degree_taylor]; exact mem_degreeLT.mp f.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv f := Subtype.ext (by simp [taylor_taylor])
  right_inv f := Subtype.ext (by simp [taylor_taylor])

@[simp]
theorem coe_degreeLTTaylorLinearEquiv_apply (m : ℕ) (a : K) (f : Polynomial.degreeLT K m) :
    (degreeLTTaylorLinearEquiv K m a f : K[X]) = taylor a f.1 := by simp [degreeLTTaylorLinearEquiv]

@[simp]
theorem degreeLTTaylorLinearEquiv_symm (m : ℕ) (a : K) :
    (degreeLTTaylorLinearEquiv K m a).symm = degreeLTTaylorLinearEquiv K m (-a) := by
  ext f; simp [degreeLTTaylorLinearEquiv]

private noncomputable def monomialDegreeLTBasis (m : ℕ) :
    Module.Basis (Fin m) K (Polynomial.degreeLT K m) :=
  (Pi.basisFun K (Fin m)).map (degreeLTEquiv K m).symm

private theorem coe_monomialDegreeLTBasis (m : ℕ) (j : Fin m) :
    (monomialDegreeLTBasis K m j : K[X]) = X ^ j.1 := by
  rw [monomialDegreeLTBasis, Basis.map_apply, Pi.basisFun_apply]
  change (∑ i : Fin m, monomial i.1 ((Pi.single j (1 : K) : Fin m → K) i) : K[X]) = _
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [X_pow_eq_monomial]

private theorem monomialDegreeLTBasis_repr (m : ℕ) (f : Polynomial.degreeLT K m) (j : Fin m) :
    (monomialDegreeLTBasis K m).repr f j = f.1.coeff j.1 := by
  simp [monomialDegreeLTBasis, degreeLTEquiv]

/-- The osculating basis of `Polynomial.degreeLT K m` at `a : Option K`:
for `some t`, `j ↦ (X + C t) ^ (m - 1 - j.1)`; for `none` (`∞`), `j ↦ X ^ j.1`. -/
noncomputable def osculatingBasis (m : ℕ) :
    Option K → Module.Basis (Fin m) K (Polynomial.degreeLT K m)
  | none => monomialDegreeLTBasis K m
  | some t =>
      ((monomialDegreeLTBasis K m).reindex Fin.revPerm).map (degreeLTTaylorLinearEquiv K m t)

@[simp]
theorem coe_osculatingBasis_none (m : ℕ) (j : Fin m) :
    (osculatingBasis K m none j : K[X]) = X ^ j.1 := coe_monomialDegreeLTBasis K m j

@[simp]
theorem coe_osculatingBasis_some (m : ℕ) (t : K) (j : Fin m) :
    (osculatingBasis K m (some t) j : K[X]) = (X + C t) ^ (m - 1 - j.1) := by
  rw [osculatingBasis, Basis.map_apply, coe_degreeLTTaylorLinearEquiv_apply, Basis.reindex_apply,
    Fin.revPerm_symm, Fin.revPerm_apply, coe_monomialDegreeLTBasis, taylor_X_pow,
    show (Fin.rev j).1 = m - 1 - j.1 by simp only [Fin.val_rev]; omega]

@[simp]
theorem osculatingBasis_none_repr (m : ℕ) (f : Polynomial.degreeLT K m) (j : Fin m) :
    (osculatingBasis K m none).repr f j = f.1.coeff j.1 := monomialDegreeLTBasis_repr K m f j

@[simp]
theorem osculatingBasis_some_repr (m : ℕ) (t : K) (f : Polynomial.degreeLT K m) (j : Fin m) :
    (osculatingBasis K m (some t)).repr f j = (taylor (-t) f.1).coeff (m - 1 - j.1) := by
  rw [osculatingBasis, Basis.map_repr, LinearEquiv.trans_apply, Basis.repr_reindex_apply,
    Fin.revPerm_symm, Fin.revPerm_apply, monomialDegreeLTBasis_repr, degreeLTTaylorLinearEquiv_symm,
    coe_degreeLTTaylorLinearEquiv_apply,
    show (Fin.rev j).1 = m - 1 - j.1 by simp only [Fin.val_rev]; omega]

/-- The osculating complete flag `F_i(a)` on `Polynomial.degreeLT K m` at `a : Option K`. -/
noncomputable def osculatingFlag (m : ℕ) (a : Option K) :
    Fin (m + 1) → Submodule K (Polynomial.degreeLT K m) := (osculatingBasis K m a).flag

theorem osculatingFlag_def (m : ℕ) (a : Option K) (i : Fin (m + 1)) :
    osculatingFlag K m a i = (osculatingBasis K m a).flag i := by simp [osculatingFlag]

@[simp]
theorem finrank_osculatingFlag (m : ℕ) (a : Option K) (i : Fin (m + 1)) :
    Module.finrank K (osculatingFlag K m a i) = i.1 := (osculatingBasis K m a).finrank_flag i

/-- Membership in the osculating flag at `∞ = none`: `f ∈ F_i(∞) ↔ deg f < i`. -/
@[simp]
theorem mem_osculatingFlag_none_iff {m : ℕ} {i : Fin (m + 1)} {f : Polynomial.degreeLT K m} :
    f ∈ (osculatingBasis K m none).flag i ↔ f.1.degree < i.1 := by
  rw [Basis.mem_flag_iff_repr_eq_zero, degree_lt_iff_coeff_zero]
  refine ⟨fun h k hk ↦ ?_, fun h j hj ↦ by
    rw [osculatingBasis_none_repr]; exact h j.1 (Fin.le_def.mp hj)⟩
  by_cases hkm : k < m
  · simpa [osculatingBasis_none_repr] using h ⟨k, hkm⟩ (Fin.le_def.mpr hk)
  · exact (degree_lt_iff_coeff_zero f.1 m).mp (mem_degreeLT.mp f.2) k (not_lt.mp hkm)

private lemma X_add_C_pow_dvd_iff_X_pow_dvd_taylor {R : Type*} [CommRing R] (t : R) (k : ℕ)
    (f : R[X]) : (X + C t) ^ k ∣ f ↔ X ^ k ∣ taylor (-t) f := by
  have hmap : taylorAlgHom (-t) ((X + C t) ^ k) = X ^ k := by simp [taylor_apply]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨taylor (-t) q, by simpa [hmap] using congrArg (taylorAlgHom (-t)) hq⟩,
    fun ⟨q, hq⟩ ↦ ⟨taylor t q, by simpa [taylor_taylor] using congrArg (taylorAlgHom t) hq⟩⟩

/-- Membership in the osculating flag at `some t`: `f ∈ F_i(t) ↔ (X + C t)^(m - i) ∣ f`. -/
@[simp]
theorem mem_osculatingFlag_some_iff {m : ℕ} {t : K} {i : Fin (m + 1)}
    {f : Polynomial.degreeLT K m} :
    f ∈ (osculatingBasis K m (some t)).flag i ↔ (X + C t) ^ (m - i.1) ∣ f.1 := by
  rw [X_add_C_pow_dvd_iff_X_pow_dvd_taylor, X_pow_dvd_iff, Basis.mem_flag_iff_repr_eq_zero]
  refine ⟨fun h d hd ↦ ?_, fun h j hj ↦ ?_⟩
  · let j : Fin m := ⟨m - 1 - d, by have := lt_of_lt_of_le hd (Nat.sub_le m i.1); omega⟩
    simpa [osculatingBasis_some_repr, show m - 1 - j.1 = d by dsimp [j]; omega] using
      h j (Fin.le_def.mpr (by dsimp [j]; have := i.isLt; omega))
  · rw [osculatingBasis_some_repr]
    exact h (m - 1 - j.1) (by
      have hle : i.1 ≤ j.1 := Fin.le_def.mp hj
      have hjlt : j.1 < m := j.isLt
      omega)

private lemma iterate_derivative_X_add_C_pow (t : K) (n r : ℕ) :
    derivative^[r] ((X + C t) ^ n) = C ((n.descFactorial r : ℕ) : K) * (X + C t) ^ (n - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow]
    simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one,
      Nat.descFactorial_succ, Nat.cast_mul, map_mul, Nat.sub_sub, C_eq_natCast]; ring

/-- The `r`-th derivative of `(X + C t)^(m - 1)` lies in `Polynomial.degreeLT K m`. -/
theorem iterate_derivative_X_add_C_mem_degreeLT (m : ℕ) (t : K) {i : Fin (m + 1)} (r : Fin i.1) :
    derivative^[r.1] ((X + C t) ^ (m - 1)) ∈ Polynomial.degreeLT K m := by
  rw [mem_degreeLT, iterate_derivative_X_add_C_pow]
  calc (C (((m - 1).descFactorial r.1 : ℕ) : K) * (X + C t) ^ (m - 1 - r.1)).degree
      ≤ ((X + C t) ^ (m - 1 - r.1)).degree := by rw [← smul_eq_C_mul]; exact degree_smul_le _ _
    _ ≤ ((m - 1 - r.1 : ℕ) : WithBot ℕ) := by rw [degree_pow, degree_X_add_C, nsmul_one]
    _ < (m : WithBot ℕ) := by
        exact_mod_cast (show m - 1 - r.1 < m by have := r.isLt; have := i.isLt; omega)

/-- Rational normal curve osculating characterization: in characteristic zero, `F_i(t)` is the
span of `{γ(t), γ'(t), …, γ^{(i-1)}(t)}` for `γ(t) = (X + C t)^(m - 1)`. -/
theorem osculatingFlag_some_eq_span_iterate_derivative [CharZero K] (m : ℕ) (t : K)
    (i : Fin (m + 1)) :
    (osculatingBasis K m (some t)).flag i =
      Submodule.span K (Set.range fun r : Fin i.1 ↦
        (⟨derivative^[r.1] ((X + C t) ^ (m - 1)),
          iterate_derivative_X_add_C_mem_degreeLT K m t r⟩ : Polynomial.degreeLT K m)) := by
  let γ : Fin i.1 → Polynomial.degreeLT K m := fun r ↦
    ⟨derivative^[r.1] ((X + C t) ^ (m - 1)), iterate_derivative_X_add_C_mem_degreeLT K m t r⟩
  change (osculatingBasis K m (some t)).flag i = Submodule.span K (Set.range γ); rw [Basis.flag]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, hj, rfl⟩
    let r : Fin i.1 := ⟨j.1, Fin.lt_def.mp hj⟩
    have hc : (((m - 1).descFactorial r.1 : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by have := j.isLt; omega)).ne'
    have hvec : osculatingBasis K m (some t) j =
        ((((m - 1).descFactorial r.1 : ℕ) : K)⁻¹) • γ r := Subtype.ext <| by
      rw [coe_osculatingBasis_some, Submodule.coe_smul, show (γ r).1 =
        derivative^[r.1] ((X + C t) ^ (m - 1)) from rfl, iterate_derivative_X_add_C_pow,
        smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rintro _ ⟨r, rfl⟩
    let j : Fin m := ⟨r.1, lt_of_lt_of_le r.isLt (Nat.lt_succ_iff.mp i.isLt)⟩
    have hvec : γ r = (((m - 1).descFactorial r.1 : ℕ) : K) • osculatingBasis K m (some t) j :=
      Subtype.ext <| by simpa [γ, smul_eq_C_mul] using iterate_derivative_X_add_C_pow K t (m - 1) _
    rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Fin.lt_def.mpr r.isLt, rfl⟩)

/-- Translation equivariance on finite points: `f ↦ f(X + a)` maps `F_i(b)` onto `F_i(b + a)`. -/
theorem map_osculatingFlag_some (m : ℕ) (a b : K) (i : Fin (m + 1)) :
    ((osculatingBasis K m (some b)).flag i).map (degreeLTTaylorLinearEquiv K m a).toLinearMap =
      (osculatingBasis K m (some (b + a))).flag i := by
  ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨?_, fun hf ↦ ⟨(degreeLTTaylorLinearEquiv K m a).symm f, ?_,
      (degreeLTTaylorLinearEquiv K m a).apply_symm_apply f⟩⟩
  · rintro ⟨g, hg, rfl⟩; obtain ⟨q, hq⟩ := (mem_osculatingFlag_some_iff K).mp hg
    refine (mem_osculatingFlag_some_iff K).mpr ⟨taylor a q, ?_⟩
    rw [coe_degreeLTTaylorLinearEquiv_apply, hq, taylor_mul, taylor_pow]
    simp only [taylor_apply, X_comp, C_comp, map_add, add_assoc]; rw [add_comm (C a) (C b)]
  · obtain ⟨q, hq⟩ := (mem_osculatingFlag_some_iff K).mp hf
    refine (mem_osculatingFlag_some_iff K).mpr ⟨taylor (-a) q, ?_⟩
    rw [degreeLTTaylorLinearEquiv_symm, coe_degreeLTTaylorLinearEquiv_apply, hq,
      taylor_mul, taylor_pow]; simp [taylor_apply, add_assoc]

/-- Translation invariance at infinity: `f ↦ f(X + a)` preserves `F_i(∞)`. -/
theorem map_osculatingFlag_none (m : ℕ) (a : K) (i : Fin (m + 1)) :
    ((osculatingBasis K m none).flag i).map (degreeLTTaylorLinearEquiv K m a).toLinearMap =
      (osculatingBasis K m none).flag i := by
  ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_osculatingFlag_none_iff]
  exact ⟨fun ⟨g, hg, hgf⟩ ↦ by rw [← hgf]; simpa [degree_taylor] using hg,
    fun hf ↦ ⟨(degreeLTTaylorLinearEquiv K m a).symm f, by simpa [degree_taylor] using hf,
      (degreeLTTaylorLinearEquiv K m a).apply_symm_apply f⟩⟩

end OsculatingFlags

/-! ### 2. Osculating Schubert ideal sheaves, varieties, and cells -/

section OsculatingSchubert

/-- Strictly increasing pivot embedding `i ↦ m - d - λ_i + i` from `Fin d` to `Fin m` for
`lam : YoungDiagram.BoxDiagram d (m - d)` when `d ≤ m`. -/
def lamPivotEmb {d m : ℕ} (hdm : d ≤ m) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    Fin d ↪o Fin m :=
  lam.pivotEmb.trans (Fin.castOrderIso (Nat.add_sub_of_le hdm)).toOrderEmbedding

@[simp]
theorem coe_lamPivotEmb_apply {d m : ℕ} (hdm : d ≤ m) (lam : YoungDiagram.BoxDiagram d (m - d))
    (i : Fin d) : (lamPivotEmb hdm lam i : ℕ) = m - d - lam.1.rowLen i.1 + i.1 := by
  change (lam.pivotEmb i : ℕ) = _
  rw [YoungDiagram.BoxDiagram.coe_pivotEmb_apply]; have := lam.rowLen_le i.1; omega

/-- Reindexing of `osculatingBasis K m a` along `d + (m - d) = m`. -/
noncomputable def osculatingBasisAdd (K : Type*) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) : Module.Basis (Fin (d + (m - d))) K (Polynomial.degreeLT K m) :=
  (osculatingBasis K m a).reindex (Fin.castOrderIso (Nat.add_sub_of_le hdm)).symm.toEquiv

private theorem osculatingBasisAdd_flag (K : Type*) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) (j : Fin (d + (m - d) + 1)) :
    (osculatingBasisAdd K hdm a).flag j =
      (osculatingBasis K m a).flag (Fin.cast (congrArg (· + 1) (Nat.add_sub_of_le hdm)) j) := by
  ext f; simp only [Basis.mem_flag_iff_repr_eq_zero, osculatingBasisAdd, Basis.repr_reindex_apply]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · simpa [Fin.castOrderIso] using
      h (Fin.cast (Nat.add_sub_of_le hdm).symm r) (Fin.le_def.mpr (Fin.le_def.mp hr))
  · simpa [Fin.castOrderIso] using
      h (Fin.cast (Nat.add_sub_of_le hdm) r) (Fin.le_def.mpr (Fin.le_def.mp hr))

private theorem flagPivots_osculatingBasisAdd (K : Type*) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) (x : Submodule K (Polynomial.degreeLT K m)) :
    ((osculatingBasisAdd K hdm a).flagPivots x).map
        (Fin.castOrderIso (Nat.add_sub_of_le hdm)).toEquiv.toEmbedding =
      (osculatingBasis K m a).flagPivots x := by
  ext i
  simp only [Finset.mem_map, Basis.mem_flagPivots_iff_not_le, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
  refine ⟨fun ⟨j, hj, hji⟩ ↦ ?_, fun hi ↦ ⟨Fin.cast (Nat.add_sub_of_le hdm).symm i, ?_, by simp⟩⟩
  · subst hji; rwa [osculatingBasisAdd_flag, osculatingBasisAdd_flag] at hj
  · rw [osculatingBasisAdd_flag, osculatingBasisAdd_flag]
    rwa [show Fin.cast (congrArg (· + 1) (Nat.add_sub_of_le hdm))
        (Fin.cast (Nat.add_sub_of_le hdm).symm i).succ = i.succ from Fin.ext rfl,
      show Fin.cast (congrArg (· + 1) (Nat.add_sub_of_le hdm))
        (Fin.cast (Nat.add_sub_of_le hdm).symm i).castSucc = i.castSucc from Fin.ext rfl]

/-- The scheme-theoretic osculating Schubert ideal sheaf on
`Module.Grassmannian.scheme K (Polynomial.degreeLT K m) (m - d)`. -/
noncomputable def osculatingSchubertIdeal (K : Type u) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    (scheme K (Polynomial.degreeLT K m) (m - d)).IdealSheafData :=
  schemeSchubertLocus (m - d) (osculatingBasis K m a) (lamPivotEmb hdm lam)

theorem osculatingSchubertIdeal_def (K : Type u) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    osculatingSchubertIdeal K hdm a lam =
      schemeSchubertLocus (m - d) (osculatingBasis K m a) (lamPivotEmb hdm lam) := by
  simp [osculatingSchubertIdeal]

/-- The subspace-level osculating Schubert variety `X_λ(a)` of `d`-planes in `degreeLT K m`. -/
def osculatingSchubertSet (K : Type*) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    Set (Submodule K (Polynomial.degreeLT K m)) :=
  {x | Module.finrank K x = d ∧ ∀ i : Fin d, i.1 + 1 ≤
    Module.finrank K ↥(x ⊓ (osculatingBasis K m a).flag (lamPivotEmb hdm lam i).succ)}

theorem osculatingSchubertSet_def (K : Type*) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    osculatingSchubertSet K hdm a lam =
      {x : Submodule K (Polynomial.degreeLT K m) | Module.finrank K x = d ∧ ∀ i : Fin d, i.1 + 1 ≤
        Module.finrank K ↥(x ⊓ (osculatingBasis K m a).flag (lamPivotEmb hdm lam i).succ)} := by
  rw [osculatingSchubertSet]

@[simp]
theorem mem_osculatingSchubertSet_iff {K : Type*} [Field K] {d m : ℕ} {hdm : d ≤ m}
    {a : Option K} {lam : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)} :
    x ∈ osculatingSchubertSet K hdm a lam ↔ Module.finrank K x = d ∧ ∀ i : Fin d, i.1 + 1 ≤
      Module.finrank K ↥(x ⊓ (osculatingBasis K m a).flag (lamPivotEmb hdm lam i).succ) := by
  rw [osculatingSchubertSet]; rfl

/-- The subspace-level osculating Schubert cell `X°_λ(a)` via `grassmannianSchubertCell`. -/
noncomputable def osculatingSchubertCell (K : Type*) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    Set (Submodule K (Polynomial.degreeLT K m)) :=
  (osculatingBasisAdd K hdm a).grassmannianSchubertCell lam

theorem osculatingSchubertCell_def (K : Type*) [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    osculatingSchubertCell K hdm a lam =
      (osculatingBasisAdd K hdm a).grassmannianSchubertCell lam := by rw [osculatingSchubertCell]

theorem mem_osculatingSchubertCell_iff_flagPivots {K : Type*} [Field K] {d m : ℕ} {hdm : d ≤ m}
    {a : Option K} {lam : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)} :
    x ∈ osculatingSchubertCell K hdm a lam ↔
      (osculatingBasis K m a).flagPivots x = Finset.univ.map (lamPivotEmb hdm lam).toEmbedding := by
  rw [osculatingSchubertCell, Basis.mem_grassmannianSchubertCell_iff,
    ← flagPivots_osculatingBasisAdd K hdm a x,
    ← (Finset.map_injective
      (Fin.castOrderIso (Nat.add_sub_of_le hdm)).toEquiv.toEmbedding).eq_iff,
    YoungDiagram.BoxDiagram.pivotFinset_def, Finset.map_map]; rfl

theorem finrank_of_mem_osculatingSchubertCell {K : Type*} [Field K] {d m : ℕ} {hdm : d ≤ m}
    {a : Option K} {lam : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)} (hx : x ∈ osculatingSchubertCell K hdm a lam) :
    Module.finrank K x = d := Basis.finrank_of_mem_grassmannianSchubertCell hx

/-- Every `d`-dimensional subspace of `Polynomial.degreeLT K m` lies in a unique osculating
Schubert cell `osculatingSchubertCell K hdm a lam`. -/
theorem existsUnique_mem_osculatingSchubertCell {K : Type*} [Field K] {d m : ℕ} (hdm : d ≤ m)
    (a : Option K) {x : Submodule K (Polynomial.degreeLT K m)} (hx : Module.finrank K x = d) :
    ∃! lam : YoungDiagram.BoxDiagram d (m - d), x ∈ osculatingSchubertCell K hdm a lam := by
  obtain ⟨lam, hlam⟩ := Set.mem_iUnion.mp <| by
    rw [← (osculatingBasisAdd K hdm a).grassmannian_eq_iUnion_schubertCell]
    exact hx
  exact ⟨lam, hlam, fun mu hmu ↦ by_contra fun hne ↦ Set.disjoint_left.mp
    ((osculatingBasisAdd K hdm a).pairwiseDisjoint_grassmannianSchubertCell hne) hmu hlam⟩

private lemma mem_osculatingSchubertSet_iff_le_of_mem_cell {K : Type*} [Field K] {d m : ℕ}
    {hdm : d ≤ m} {a : Option K} {lam mu : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)} (hx : x ∈ osculatingSchubertCell K hdm a mu) :
    x ∈ osculatingSchubertSet K hdm a lam ↔ lam ≤ mu := by
  rw [mem_osculatingSchubertSet_iff, and_iff_right (finrank_of_mem_osculatingSchubertCell hx)]
  have hpiv := mem_osculatingSchubertCell_iff_flagPivots.mp hx
  have hcond : ∀ i : Fin d,
      i.1 + 1 ≤ Module.finrank K ↥(x ⊓ (osculatingBasis K m a).flag (lamPivotEmb hdm lam i).succ) ↔
        lamPivotEmb hdm mu i ≤ lamPivotEmb hdm lam i := fun i ↦ by
    rw [Basis.finrank_inf_flag, hpiv, Finset.filter_map, Finset.card_map,
      show (Finset.univ.filter ((fun s : Fin m ↦ s.castSucc < (lamPivotEmb hdm lam i).succ) ∘
            (lamPivotEmb hdm mu).toEmbedding)) =
          Finset.univ.filter fun r : Fin d ↦ lamPivotEmb hdm mu r ≤ lamPivotEmb hdm lam i from by
        ext r; simp [Function.comp_apply, Fin.castSucc_lt_succ_iff]]
    refine ⟨fun hle ↦ by_contra fun hgt ↦ ?_, fun hle ↦ ?_⟩
    · have hsub : (Finset.univ.filter fun r : Fin d ↦
            lamPivotEmb hdm mu r ≤ lamPivotEmb hdm lam i) ⊆ Finset.Iio i := fun r hr ↦
        Finset.mem_Iio.mpr ((lamPivotEmb hdm mu).lt_iff_lt.mp
          (lt_of_le_of_lt (Finset.mem_filter.mp hr).2 (not_le.mp hgt)))
      have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega
    · have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun r : Fin d ↦
            lamPivotEmb hdm mu r ≤ lamPivotEmb hdm lam i) := fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          ((lamPivotEmb hdm mu).monotone (Finset.mem_Iic.mp hr)).trans hle⟩
      have := Finset.card_le_card hsub; rwa [Fin.card_Iic] at this
  simp_rw [hcond]; rw [← YoungDiagram.BoxDiagram.pivotEmb_le_pivotEmb_iff]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- Each osculating Schubert cell is contained in the corresponding osculating Schubert variety. -/
theorem osculatingSchubertCell_subset_osculatingSchubertSet (K : Type*) [Field K] {d m : ℕ}
    (hdm : d ≤ m) (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    osculatingSchubertCell K hdm a lam ⊆ osculatingSchubertSet K hdm a lam :=
  fun _ hx ↦ (mem_osculatingSchubertSet_iff_le_of_mem_cell hx).mpr le_rfl

/-- Decomposition `X_λ(a) = ⋃_{μ ≥ λ} X°_μ(a)`. -/
theorem osculatingSchubertSet_eq_iUnion_ge (K : Type*) [Field K] {d m : ℕ}
    (hdm : d ≤ m) (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    osculatingSchubertSet K hdm a lam =
      ⋃ (mu : YoungDiagram.BoxDiagram d (m - d)) (_ : lam ≤ mu),
        osculatingSchubertCell K hdm a mu := by
  ext x; simp only [Set.mem_iUnion]
  refine ⟨fun hx ↦ ?_,
    fun ⟨mu, hle, hmu⟩ ↦ (mem_osculatingSchubertSet_iff_le_of_mem_cell hmu).mpr hle⟩
  obtain ⟨mu, hmu, -⟩ := existsUnique_mem_osculatingSchubertCell hdm a hx.1
  exact ⟨mu, (mem_osculatingSchubertSet_iff_le_of_mem_cell hmu).mp hx, hmu⟩

/-- Open cell as set difference: `X°_λ(a) = X_λ(a) \ ⋃_{|μ| > |λ|} X_μ(a)`. -/
theorem osculatingSchubertCell_eq_sdiff (K : Type*) [Field K] {d m : ℕ}
    (hdm : d ≤ m) (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d)) :
    osculatingSchubertCell K hdm a lam = osculatingSchubertSet K hdm a lam \
      ⋃ (mu : YoungDiagram.BoxDiagram d (m - d)) (_ : lam.1.card < mu.1.card),
        osculatingSchubertSet K hdm a mu := by
  ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
  refine ⟨fun hx ↦ ⟨osculatingSchubertCell_subset_osculatingSchubertSet K hdm a lam hx,
    fun mu hlt hmu ↦ ?_⟩, fun ⟨hxlam, hnot⟩ ↦ ?_⟩
  · have hc : mu.1.card ≤ lam.1.card := Finset.card_le_card
      (show mu.1.cells ⊆ lam.1.cells from (mem_osculatingSchubertSet_iff_le_of_mem_cell hx).mp hmu)
    omega
  · obtain ⟨mu, hmu, -⟩ := existsUnique_mem_osculatingSchubertCell hdm a hxlam.1
    have hle : lam ≤ mu := (mem_osculatingSchubertSet_iff_le_of_mem_cell hmu).mp hxlam
    by_cases heq : lam = mu
    · rwa [heq]
    · have hss := Finset.ssubset_iff_subset_ne.mpr
        ⟨hle, fun h ↦ heq (Subtype.ext (YoungDiagram.ext h))⟩
      exact absurd (osculatingSchubertCell_subset_osculatingSchubertSet K hdm a mu hmu)
        (hnot mu (Finset.card_lt_card hss))

/-- Extended 1-based row length: `λ̃_0 = m - d`, `λ̃_{i+1} = λ_i` for `i < d`, and `0` beyond. -/
def extendedRowLen {d m : ℕ} (lam : YoungDiagram.BoxDiagram d (m - d)) (i : ℕ) : ℕ :=
  if i = 0 then m - d else if i ≤ d then lam.1.rowLen (i - 1) else 0

/-- Exact dimension-jump characterization of `osculatingSchubertCell` on the intervals
`[m - d - λ̃_i + i, m - d - λ̃_{i+1} + i]` for `0 ≤ i ≤ d`. -/
theorem mem_osculatingSchubertCell_iff_forall_le {K : Type*} [Field K] {d m : ℕ} {hdm : d ≤ m}
    {a : Option K} {lam : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)} :
    x ∈ osculatingSchubertCell K hdm a lam ↔
      ∀ (i : Fin (d + 1)) (k : Fin (m + 1)),
        m - d - extendedRowLen lam i.1 + i.1 ≤ k.1 →
        k.1 ≤ m - d - extendedRowLen lam (i.1 + 1) + i.1 →
        Module.finrank K ↥(x ⊓ (osculatingBasis K m a).flag k) = i.1 := by
  rw [mem_osculatingSchubertCell_iff_flagPivots,
    show Finset.univ.map (lamPivotEmb hdm lam).toEmbedding =
      Finset.univ.image (lamPivotEmb hdm lam) by rw [Finset.map_eq_image]; rfl,
    Basis.flagPivots_eq_image_iff (lamPivotEmb hdm lam).strictMono]
  have hcount : ∀ (i : Fin (d + 1)) (k : Fin (m + 1)),
      m - d - extendedRowLen lam i.1 + i.1 ≤ k.1 →
      k.1 ≤ m - d - extendedRowLen lam (i.1 + 1) + i.1 →
      (Finset.univ.filter fun r : Fin d ↦ (lamPivotEmb hdm lam r).castSucc < k).card = i.1 := by
    intro i k hlo hhi
    rw [show (Finset.univ.filter fun r : Fin d ↦ (lamPivotEmb hdm lam r).castSucc < k) =
        Finset.univ.filter fun r : Fin d ↦ r.1 < i.1 by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
        coe_lamPivotEmb_apply]
      refine ⟨fun hr ↦ by_contra fun hge ↦ ?_, fun hr ↦ ?_⟩
      · have := lam.1.rowLen_anti i.1 r.1 (not_lt.mp hge)
        have := lam.rowLen_le i.1; have := lam.rowLen_le r.1
        rw [show extendedRowLen lam (i.1 + 1) = lam.1.rowLen i.1 by
          simp [extendedRowLen, show i.1 + 1 ≤ d by have := r.isLt; omega]] at hhi; omega
      · have := lam.1.rowLen_anti r.1 (i.1 - 1) (by omega)
        have := lam.rowLen_le r.1; have := lam.rowLen_le (i.1 - 1)
        rw [show extendedRowLen lam i.1 = lam.1.rowLen (i.1 - 1) by
          simp [extendedRowLen, show i.1 ≠ 0 by omega,
            show i.1 ≤ d by have := i.isLt; omega]] at hlo; omega,
      Fin.card_filter_val_lt]
    exact Nat.min_eq_right (Nat.lt_succ_iff.mp i.isLt)
  refine ⟨fun h i k hlo hhi ↦ by rw [h k, hcount i k hlo hhi], fun h k ↦ ?_⟩
  let S := Finset.univ.filter fun r : Fin d ↦ (lamPivotEmb hdm lam r).castSucc < k
  have hcle : S.card ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  refine h ⟨S.card, Nat.lt_succ_of_le hcle⟩ k ?_ ?_
  · by_cases hi0 : S.card = 0
    · simp [extendedRowLen, hi0]
    · let r₀ : Fin d := ⟨S.card - 1, by omega⟩
      have hr₀ : (lamPivotEmb hdm lam r₀).castSucc < k := by_contra fun hnot ↦ by
        have hsub : S ⊆ Finset.Iio r₀ := fun r hr ↦ Finset.mem_Iio.mpr
          ((lamPivotEmb hdm lam).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp
            (lt_of_lt_of_le (Finset.mem_filter.mp hr).2 (not_lt.mp hnot))))
        have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio r₀)
        change S.card ≤ S.card - 1 at hle; omega
      change m - d - extendedRowLen lam S.card + S.card ≤ k.1
      rw [show extendedRowLen lam S.card = lam.1.rowLen (S.card - 1) by
        simp [extendedRowLen, hi0, hcle]]
      rw [Fin.lt_def, Fin.val_castSucc, coe_lamPivotEmb_apply] at hr₀
      change m - d - lam.1.rowLen (S.card - 1) + (S.card - 1) < k.1 at hr₀; omega
  · by_cases hid : S.card = d
    · change k.1 ≤ m - d - extendedRowLen lam (S.card + 1) + S.card
      rw [show extendedRowLen lam (S.card + 1) = 0 by simp [extendedRowLen, hid]]
      have := k.isLt; omega
    · let r₀ : Fin d := ⟨S.card, lt_of_le_of_ne hcle hid⟩
      have hr₀ : ¬ (lamPivotEmb hdm lam r₀).castSucc < k := fun hlt ↦ by
        have hsub : Finset.Iic r₀ ⊆ S := fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr
            ((lamPivotEmb hdm lam).monotone (Finset.mem_Iic.mp hr))) hlt⟩
        have hle := Finset.card_le_card hsub; rw [Fin.card_Iic] at hle; dsimp [r₀] at hle; omega
      change k.1 ≤ m - d - extendedRowLen lam (S.card + 1) + S.card
      rw [show extendedRowLen lam (S.card + 1) = lam.1.rowLen S.card by
        simp [extendedRowLen, show S.card + 1 ≤ d by omega]]
      rwa [not_lt, Fin.le_def, Fin.val_castSucc, coe_lamPivotEmb_apply] at hr₀

/-- Over a field `K`, a point `N ∈ Grassmannian K (K ⊗[K] degreeLT K m) (m - d)` factors through
`osculatingSchubertIdeal K hdm a lam` iff its corresponding subspace lies in
`osculatingSchubertSet K hdm a lam`. -/
theorem osculatingSchubertIdeal_le_ker_toSchemeHom_iff {K : Type u} [Field K] {d m : ℕ}
    (hdm : d ≤ m) (a : Option K) (lam : YoungDiagram.BoxDiagram d (m - d))
    (N : Grassmannian K (K ⊗[K] Polynomial.degreeLT K m) (m - d)) :
    osculatingSchubertIdeal K hdm a lam ≤ (toSchemeHom N).ker ↔
      N.toSubmodule.map (TensorProduct.lid K (Polynomial.degreeLT K m)).toLinearMap ∈
        osculatingSchubertSet K hdm a lam := by
  let lid := TensorProduct.lid K (Polynomial.degreeLT K m)
  have hlid : ∀ F : Submodule K (Polynomial.degreeLT K m),
      (F.baseChange K).map lid.toLinearMap = F := fun F ↦
    le_antisymm (by
      rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩; simpa [lid] using hv)
      (fun v hv ↦ Submodule.mem_map.mpr ⟨1 ⊗ₜ[K] v,
        Submodule.tmul_mem_baseChange_of_mem 1 hv, by simp [lid]⟩)
  have hfin : Module.finrank K (N.toSubmodule.map lid.toLinearMap) = d := by
    have : Module.Finite K (K ⊗[K] Polynomial.degreeLT K m) :=
      Module.Finite.of_basis ((osculatingBasis K m a).map lid.symm)
    have hV : Module.finrank K (K ⊗[K] Polynomial.degreeLT K m) = m := by
      rw [lid.finrank_eq, (degreeLTEquiv K m).finrank_eq, Module.finrank_fin_fun]
    have hQ : Module.finrank K ((K ⊗[K] Polynomial.degreeLT K m) ⧸ N.toSubmodule) = m - d := by
      simpa [Module.rankAtStalk_eq_finrank_of_free] using N.rankAtStalk_eq ⟨⊥, Ideal.isPrime_bot⟩
    have := Submodule.finrank_quotient_add_finrank N.toSubmodule
    rw [lid.finrank_map_eq]; omega
  rw [osculatingSchubertIdeal_def,
    schemeSchubertLocus_le_ker_toSchemeHom_iff_of_field _ (lamPivotEmb hdm lam).strictMono,
    mem_osculatingSchubertSet_iff, and_iff_right hfin]
  refine forall_congr' fun i ↦ ?_
  rw [← lid.finrank_map_eq, Submodule.map_inf _ lid.injective, hlid, inf_comm]

end OsculatingSchubert

/-! ### 3. Real subspaces and real points of Grassmannians over `ℂ` -/

section RealPoints

/-- Embedding of `Polynomial.degreeLT ℝ m` into `Polynomial.degreeLT ℂ m` via `ℝ →+* ℂ`. -/
noncomputable def realToComplexDegreeLT (m : ℕ) :
    Polynomial.degreeLT ℝ m →ₗ[ℝ] Polynomial.degreeLT ℂ m where
  toFun p := ⟨p.1.map (algebraMap ℝ ℂ), by
    rw [mem_degreeLT, degree_map_eq_of_injective Complex.ofReal_injective]
    exact mem_degreeLT.mp p.2⟩
  map_add' _ _ := Subtype.ext (Polynomial.map_add _)
  map_smul' r p := Subtype.ext (by
    change (r • p.1).map (algebraMap ℝ ℂ) = (r : ℂ) • p.1.map (algebraMap ℝ ℂ)
    rw [smul_eq_C_mul, Polynomial.map_mul, map_C, smul_eq_C_mul]; rfl)

@[simp]
theorem coe_realToComplexDegreeLT (m : ℕ) (p : Polynomial.degreeLT ℝ m) :
    (realToComplexDegreeLT m p : ℂ[X]) = p.1.map (algebraMap ℝ ℂ) := by
  simp [realToComplexDegreeLT]

theorem realToComplexDegreeLT_injective (m : ℕ) : Function.Injective (realToComplexDegreeLT m) :=
  fun _ _ h ↦ Subtype.ext (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (congrArg Subtype.val h))

/-- Coefficientwise complex conjugation on `Polynomial.degreeLT ℂ m`. -/
noncomputable def conjDegreeLT (m : ℕ) :
    Polynomial.degreeLT ℂ m →ₛₗ[starRingEnd ℂ] Polynomial.degreeLT ℂ m where
  toFun p := ⟨p.1.map (starRingEnd ℂ), by
    rw [mem_degreeLT, degree_map_eq_of_injective (starRingEnd ℂ).injective]
    exact mem_degreeLT.mp p.2⟩
  map_add' _ _ := Subtype.ext (Polynomial.map_add _)
  map_smul' c p := Subtype.ext (by
    change (c • p.1).map (starRingEnd ℂ) = (starRingEnd ℂ c) • p.1.map (starRingEnd ℂ)
    rw [smul_eq_C_mul, Polynomial.map_mul, map_C, smul_eq_C_mul])

@[simp]
theorem coe_conjDegreeLT (m : ℕ) (p : Polynomial.degreeLT ℂ m) :
    (conjDegreeLT m p : ℂ[X]) = p.1.map (starRingEnd ℂ) := by
  simp [conjDegreeLT]

@[simp]
theorem conjDegreeLT_conjDegreeLT (m : ℕ) (p : Polynomial.degreeLT ℂ m) :
    conjDegreeLT m (conjDegreeLT m p) = p := Subtype.ext <| by
  rw [coe_conjDegreeLT, coe_conjDegreeLT, Polynomial.map_map,
    show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from RingHom.ext Complex.conj_conj,
    Polynomial.map_id]

@[simp]
theorem conjDegreeLT_realToComplexDegreeLT (m : ℕ) (p : Polynomial.degreeLT ℝ m) :
    conjDegreeLT m (realToComplexDegreeLT m p) = realToComplexDegreeLT m p := Subtype.ext <| by
  rw [coe_conjDegreeLT, coe_realToComplexDegreeLT, Polynomial.map_map]
  exact congrArg (Polynomial.map · p.1) (RingHom.ext Complex.conj_ofReal)

/-- A `ℂ`-subspace of `Polynomial.degreeLT ℂ m` is real if it is spanned over `ℂ` by real
polynomials from `Polynomial.degreeLT ℝ m`. -/
def IsRealSubspace {m : ℕ} (x : Submodule ℂ (Polynomial.degreeLT ℂ m)) : Prop :=
  ∃ S : Set (Polynomial.degreeLT ℝ m), x = Submodule.span ℂ (realToComplexDegreeLT m '' S)

theorem isRealSubspace_def {m : ℕ} (x : Submodule ℂ (Polynomial.degreeLT ℂ m)) :
    IsRealSubspace x = (∃ S : Set (Polynomial.degreeLT ℝ m),
      x = Submodule.span ℂ (realToComplexDegreeLT m '' S)) := by
  simp [IsRealSubspace]

private noncomputable def rePoly (f : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ f.support, monomial k (f.coeff k).re

private lemma coeff_rePoly (f : ℂ[X]) (k : ℕ) : (rePoly f).coeff k = (f.coeff k).re := by
  classical
  simp only [rePoly, finsetSum_coeff, coeff_monomial]
  by_cases hk : k ∈ f.support
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h)]; simp
  · rw [Polynomial.notMem_support_iff.mp hk, Complex.zero_re]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]

private lemma degree_rePoly_le (f : ℂ[X]) : (rePoly f).degree ≤ f.degree :=
  (degree_le_iff_coeff_zero _ _).mpr fun n hn ↦ by
    rw [coeff_rePoly, (degree_le_iff_coeff_zero _ _).mp le_rfl n hn, Complex.zero_re]

private lemma map_rePoly_eq_of_conj_eq {f : ℂ[X]} (hf : f.map (starRingEnd ℂ) = f) :
    (rePoly f).map (algebraMap ℝ ℂ) = f := by
  ext n; rw [coeff_map, coeff_rePoly]
  exact Complex.conj_eq_iff_re.mp (by simpa [coeff_map] using congrArg (·.coeff n) hf)

/-- Real subspaces are precisely conjugation-invariant subspaces. -/
theorem isRealSubspace_iff_conj_invariant {m : ℕ} (x : Submodule ℂ (Polynomial.degreeLT ℂ m)) :
    IsRealSubspace x ↔ ∀ f ∈ x, conjDegreeLT m f ∈ x := by
  refine ⟨?_, fun hconj ↦ ⟨{p | realToComplexDegreeLT m p ∈ x},
    le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr fun _ ⟨_, hp, h⟩ ↦ h ▸ hp)⟩⟩
  · rintro ⟨S, rfl⟩ f hf
    induction hf using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨p, hp, rfl⟩ := hy
      rw [conjDegreeLT_realToComplexDegreeLT]; exact Submodule.subset_span ⟨p, hp, rfl⟩
    | zero => simp
    | add _ _ _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul _ _ _ hu => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hu
  · let fr := ((2 : ℂ)⁻¹) • (f + conjDegreeLT m f)
    let fi := (-(Complex.I * (2 : ℂ)⁻¹)) • (f - conjDegreeLT m f)
    let u : Polynomial.degreeLT ℝ m :=
      ⟨rePoly fr.1, mem_degreeLT.mpr (lt_of_le_of_lt (degree_rePoly_le _) (mem_degreeLT.mp fr.2))⟩
    let v : Polynomial.degreeLT ℝ m :=
      ⟨rePoly fi.1, mem_degreeLT.mpr (lt_of_le_of_lt (degree_rePoly_le _) (mem_degreeLT.mp fi.2))⟩
    have hu : realToComplexDegreeLT m u = fr := Subtype.ext <| map_rePoly_eq_of_conj_eq <|
      congrArg Subtype.val (show conjDegreeLT m fr = fr by
        have hinv : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
          rw [map_inv₀, map_ofNat]
        simp only [fr, map_smulₛₗ, map_add, conjDegreeLT_conjDegreeLT, hinv, add_comm])
    have hv : realToComplexDegreeLT m v = fi := Subtype.ext <| map_rePoly_eq_of_conj_eq <| by
      have hsc : starRingEnd ℂ (-(Complex.I * (2 : ℂ)⁻¹)) = Complex.I * (2 : ℂ)⁻¹ := by
        rw [map_neg, map_mul, Complex.conj_I, map_inv₀, map_ofNat]; ring
      have hc : conjDegreeLT m fi = fi := by
        simp only [fi, map_smulₛₗ, map_sub, conjDegreeLT_conjDegreeLT, hsc]
        rw [← neg_sub f (conjDegreeLT m f), smul_neg, ← neg_smul]
      exact congrArg Subtype.val hc
    have hf_eq : f = realToComplexDegreeLT m u + Complex.I • realToComplexDegreeLT m v := by
      rw [hu, hv]; apply Subtype.ext
      simp only [fr, fi, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub,
        smul_eq_C_mul, ← mul_assoc, ← map_mul,
        show Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by
          rw [show Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = -(Complex.I * Complex.I) * (2 : ℂ)⁻¹ by
            ring, Complex.I_mul_I]; norm_num]
      have h2 : (C ((2 : ℂ)⁻¹) : ℂ[X]) + C ((2 : ℂ)⁻¹) = 1 := by
        rw [← map_add, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, map_one]
      calc f.1 = (C (2 : ℂ)⁻¹ + C (2 : ℂ)⁻¹) * f.1 := by rw [h2, one_mul]
        _ = C (2 : ℂ)⁻¹ * (f.1 + (conjDegreeLT m f).1) +
            C (2 : ℂ)⁻¹ * (f.1 - (conjDegreeLT m f).1) := by ring
    rw [hf_eq]
    exact Submodule.add_mem _
      (Submodule.subset_span
        ⟨u, Set.mem_ofPred_eq.mpr (hu ▸ x.smul_mem _ (x.add_mem hf (hconj f hf))), rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨v, Set.mem_ofPred_eq.mpr (hv ▸ x.smul_mem _ (x.sub_mem hf (hconj f hf))), rfl⟩))

/-- Real subspaces are precisely those admitting a `ℂ`-basis of real polynomials. -/
theorem isRealSubspace_iff_exists_basis_real {m : ℕ} (x : Submodule ℂ (Polynomial.degreeLT ℂ m)) :
    IsRealSubspace x ↔
      ∃ (g : Fin (Module.finrank ℂ x) → Polynomial.degreeLT ℝ m),
        LinearIndependent ℂ (fun i ↦ realToComplexDegreeLT m (g i)) ∧
        Submodule.span ℂ (Set.range fun i ↦ realToComplexDegreeLT m (g i)) = x := by
  have : Module.Finite ℝ (Polynomial.degreeLT ℝ m) :=
    Module.Finite.of_basis (osculatingBasis ℝ m none)
  refine ⟨fun hx ↦ ?_,
    fun ⟨g, _, hspan⟩ ↦ ⟨Set.range g, by rw [← Set.range_comp]; exact hspan.symm⟩⟩
  let xR := Submodule.comap (realToComplexDegreeLT m) (x.restrictScalars ℝ)
  let bR := Module.finBasis ℝ xR
  let gR : Fin (Module.finrank ℝ xR) → Polynomial.degreeLT ℝ m := fun i ↦ (bR i).1
  have hli : LinearIndependent ℂ (fun i ↦ realToComplexDegreeLT m (gR i)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hliR := Fintype.linearIndependent_iff.mp
      (bR.linearIndependent.map' (Submodule.subtype xR) (Submodule.ker_subtype xR))
    exact Complex.ext (hliR (fun j ↦ (c j).re) (Subtype.ext <| by
        ext n
        simpa [Submodule.coe_sum, Submodule.coe_smul, finsetSum_coeff,
          AddMonoidAlgebra.coeff_smul_apply, Complex.re_sum, Complex.mul_re] using
          congrArg (fun p : Polynomial.degreeLT ℂ m ↦ (p.1.coeff n).re) hc) i)
      (hliR (fun j ↦ (c j).im) (Subtype.ext <| by
        ext n
        simpa [Submodule.coe_sum, Submodule.coe_smul, finsetSum_coeff,
          AddMonoidAlgebra.coeff_smul_apply, Complex.im_sum, Complex.mul_im] using
          congrArg (fun p : Polynomial.degreeLT ℂ m ↦ (p.1.coeff n).im) hc) i)
  have hspan : Submodule.span ℂ (Set.range fun i ↦ realToComplexDegreeLT m (gR i)) = x := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (bR i).2) ?_
    obtain ⟨S, hxS⟩ := hx; rw [hxS, Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
    have hpR : p ∈ xR := by
      change realToComplexDegreeLT m p ∈ x; rw [hxS]; exact Submodule.subset_span ⟨p, hp, rfl⟩
    rw [show p = ∑ i, bR.repr ⟨p, hpR⟩ i • gR i by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, gR] using
        congrArg Subtype.val (bR.sum_repr ⟨p, hpR⟩).symm, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, show bR.repr ⟨p, hpR⟩ i • realToComplexDegreeLT m (gR i) =
      ((bR.repr ⟨p, hpR⟩ i : ℝ) : ℂ) • realToComplexDegreeLT m (gR i) from Subtype.ext rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdim : Module.finrank ℝ xR = Module.finrank ℂ x := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨gR ∘ Fin.cast hdim.symm, hli.comp _ (Fin.cast_injective _), ?_⟩
  convert hspan using 2; ext v; simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdim.symm i, hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdim i, by simpa using hi⟩⟩

@[simp]
theorem isRealSubspace_bot (m : ℕ) :
    IsRealSubspace (⊥ : Submodule ℂ (Polynomial.degreeLT ℂ m)) := ⟨∅, by simp⟩

@[simp]
theorem isRealSubspace_top (m : ℕ) :
    IsRealSubspace (⊤ : Submodule ℂ (Polynomial.degreeLT ℂ m)) :=
  (isRealSubspace_iff_conj_invariant _).mpr fun _ _ ↦ Submodule.mem_top

/-- Any osculating flag subspace `F_i(a)` at a real point `a : Option ℝ` is a real subspace. -/
theorem isRealSubspace_osculatingFlag (m : ℕ) (a : Option ℝ) (i : Fin (m + 1)) :
    IsRealSubspace ((osculatingBasis ℂ m (Option.map Complex.ofReal a)).flag i) := by
  rw [isRealSubspace_iff_conj_invariant]; intro f hf
  cases a with
  | none =>
    simp only [Option.map_none, mem_osculatingFlag_none_iff] at hf ⊢
    rwa [coe_conjDegreeLT, degree_map_eq_of_injective (starRingEnd ℂ).injective]
  | some t =>
    simp only [Option.map_some, mem_osculatingFlag_some_iff] at hf ⊢
    rcases hf with ⟨q, hq⟩; refine ⟨q.map (starRingEnd ℂ), ?_⟩
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_C] using
      congrArg (Polynomial.map (starRingEnd ℂ)) hq

/-- Positive witness: `span ℂ {X}` is a real subspace of `Polynomial.degreeLT ℂ 2`. -/
theorem isRealSubspace_span_X :
    IsRealSubspace (Submodule.span ℂ
      ({⟨(X : ℂ[X]), mem_degreeLT.mpr (by rw [degree_X]; decide)⟩} :
        Set (Polynomial.degreeLT ℂ 2))) := by
  refine ⟨{⟨(X : ℝ[X]), mem_degreeLT.mpr (by rw [degree_X]; decide)⟩}, ?_⟩
  congr 1; ext p; simp [realToComplexDegreeLT]

/-- Negative witness: `span ℂ {X + I}` is not a real subspace of `Polynomial.degreeLT ℂ 2`. -/
theorem not_isRealSubspace_span_X_add_I :
    ¬ IsRealSubspace (Submodule.span ℂ
      ({⟨(X + C Complex.I : ℂ[X]), mem_degreeLT.mpr (by rw [degree_X_add_C]; decide)⟩} :
        Set (Polynomial.degreeLT ℂ 2))) := by
  rw [isRealSubspace_iff_conj_invariant]; intro h
  let v : Polynomial.degreeLT ℂ 2 :=
    ⟨X + C Complex.I, mem_degreeLT.mpr (by rw [degree_X_add_C]; decide)⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h v (Submodule.subset_span rfl))
  have h1 : c = 1 := by
    simpa [v, coe_conjDegreeLT] using congrArg (fun p : Polynomial.degreeLT ℂ 2 ↦ p.1.coeff 1) hc
  have h0 : c * Complex.I = -Complex.I := by
    simpa [v, coe_conjDegreeLT] using congrArg (fun p : Polynomial.degreeLT ℂ 2 ↦ p.1.coeff 0) hc
  rw [h1, one_mul] at h0; have hI := congrArg Complex.im h0; norm_num at hI

/-- A `ℂ`-point `p : Spec (.of ℂ) ⟶ Gr(m - d, degreeLT ℂ m)` is a real Grassmannian point if it
lies over `Spec (.of ℂ)` and its classified subspace in `Polynomial.degreeLT ℂ m` is real. -/
def IsRealGrassmannianPoint {m : ℕ} (d : ℕ)
    (p : Spec (.of ℂ) ⟶ scheme ℂ (Polynomial.degreeLT ℂ m) (m - d)) : Prop :=
  ∃ hp : p ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - d) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)),
    IsRealSubspace
      (((schemeHomEquiv ℂ (Polynomial.degreeLT ℂ m) (m - d) ℂ).symm ⟨p, hp⟩).toSubmodule.map
        (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ m)).toLinearMap)

theorem isRealGrassmannianPoint_def {m : ℕ} (d : ℕ)
    (p : Spec (.of ℂ) ⟶ scheme ℂ (Polynomial.degreeLT ℂ m) (m - d)) :
    IsRealGrassmannianPoint d p =
      (∃ hp : p ≫ toSpec ℂ (Polynomial.degreeLT ℂ m) (m - d) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)),
        IsRealSubspace
          (((schemeHomEquiv ℂ (Polynomial.degreeLT ℂ m) (m - d) ℂ).symm ⟨p, hp⟩).toSubmodule.map
            (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ m)).toLinearMap)) := by
  simp [IsRealGrassmannianPoint]

@[simp]
theorem isRealGrassmannianPoint_toSchemeHom_iff {m : ℕ} (d : ℕ)
    (N : Grassmannian ℂ (ℂ ⊗[ℂ] Polynomial.degreeLT ℂ m) (m - d)) :
    IsRealGrassmannianPoint d (toSchemeHom N) ↔
      IsRealSubspace
        (N.toSubmodule.map (TensorProduct.lid ℂ (Polynomial.degreeLT ℂ m)).toLinearMap) := by
  have hEq : ∀ hp, (schemeHomEquiv ℂ (Polynomial.degreeLT ℂ m) (m - d) ℂ).symm
      ⟨toSchemeHom N, hp⟩ = N := fun _ ↦
    (schemeHomEquiv ℂ (Polynomial.degreeLT ℂ m) (m - d) ℂ).injective (Subtype.ext (by simp))
  exact ⟨fun ⟨hp, hr⟩ ↦ hEq hp ▸ hr, fun hr ↦ ⟨toSchemeHom_toSpec N, (hEq _).symm ▸ hr⟩⟩

end RealPoints

/-! ### 4. Wronskian–Schubert Divisibility Theorem -/

section WronskianSchubert

/-- Matrix change-of-basis formula for the Hasse Wronskian over any commutative ring. -/
theorem hasseWronskian_sum_smul {R : Type*} [CommRing R] {d : ℕ}
    (g : Fin d → R[X]) (A : Matrix (Fin d) (Fin d) R) :
    hasseWronskian (fun j ↦ ∑ i, A i j • g i) = C A.det * hasseWronskian g := by
  rw [hasseWronskian_def, hasseWronskian_def, mul_comm, RingHom.map_det C A, ← Matrix.det_mul]
  congr 1; ext1 k j
  simp only [Matrix.of_apply, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    map_sum, LinearMap.map_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_C_mul, mul_comm]

/-- Changing the basis of `x ≤ Polynomial.degreeLT K m` multiplies the Hasse Wronskian by a
nonzero scalar `C (det A)`. -/
theorem hasseWronskian_basis_change {K : Type*} [Field K] {d m : ℕ}
    {x : Submodule K (Polynomial.degreeLT K m)} (b₁ b₂ : Module.Basis (Fin d) K x) :
    ∃ c : K, c ≠ 0 ∧
      hasseWronskian (fun i ↦ (b₂ i).1.1) = C c * hasseWronskian (fun i ↦ (b₁ i).1.1) := by
  let A : Matrix (Fin d) (Fin d) K := b₁.toMatrix b₂
  refine ⟨A.det, right_ne_zero_of_mul_eq_one (by
    rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip b₂ b₁, Matrix.det_one]), ?_⟩
  rw [show (fun j ↦ (b₂ j).1.1) = (fun j ↦ ∑ i, A i j • (b₁ i).1.1) from funext fun j ↦ by
    have hb : b₂ j = ∑ i, A i j • b₁ i := by simp [A, Basis.toMatrix_apply]
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg (fun v : x ↦ v.1.1) hb]
  exact hasseWronskian_sum_smul (fun i ↦ (b₁ i).1.1) A

/-- In characteristic zero, the Hasse Wronskian of any basis of `x ≤ degreeLT K m` is nonzero. -/
theorem hasseWronskian_ne_zero_of_basis {K : Type*} [Field K] [CharZero K] {d m : ℕ}
    {x : Submodule K (Polynomial.degreeLT K m)} (b : Module.Basis (Fin d) K x) :
    hasseWronskian (fun i ↦ (b i).1.1) ≠ 0 :=
  hasseWronskian_ne_zero_of_linearIndependent <|
    (b.linearIndependent.map' (Submodule.subtype x) (Submodule.ker_subtype x)).map'
      (Submodule.subtype (Polynomial.degreeLT K m)) (Submodule.ker_subtype _)

/-- Hasse derivatives commute with Taylor shifts `p ↦ p.comp (X + C r)`. -/
theorem hasseDeriv_taylor {R : Type*} [CommRing R] (k : ℕ) (r : R) (p : R[X]) :
    hasseDeriv k (taylor r p) = taylor r (hasseDeriv k p) := by
  ext n
  have h1 : (evalRingHom r) ((hasseDeriv n).comp (hasseDeriv k) p) =
      (evalRingHom r) (((n + k).choose n • hasseDeriv (n + k)) p) := by rw [hasseDeriv_comp]
  rw [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, nsmul_eq_mul, coe_evalRingHom] at h1
  rw [hasseDeriv_coeff, taylor_coeff, taylor_coeff, h1, add_comm n k, Nat.choose_symm_add]

/-- The Hasse Wronskian commutes with Taylor shifts. -/
theorem hasseWronskian_taylor {R : Type*} [CommRing R] {d : ℕ} (r : R) (g : Fin d → R[X]) :
    hasseWronskian (fun i ↦ taylor r (g i)) = taylor r (hasseWronskian g) := by
  rw [hasseWronskian_def, hasseWronskian_def]
  change (Matrix.of fun k j ↦ hasseDeriv k.1 (taylor r (g j))).det = (taylorAlgHom r).toRingHom _
  rw [RingHom.map_det]; congr 1; ext1 k j; simp [hasseDeriv_taylor]

private lemma coeff_X_pow_mul_hasseDeriv {R : Type*} [CommRing R] (k : ℕ) (p : R[X]) (n : ℕ) :
    (X ^ k * hasseDeriv k p).coeff n = (n.choose k : R) * p.coeff n := by
  rw [coeff_X_pow_mul']; split_ifs with h
  · rw [hasseDeriv_coeff, Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero, zero_mul]

private lemma det_choose_ne_zero {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {e : Fin d → ℕ} (he : Function.Injective e) :
    (Matrix.of fun k j : Fin d ↦ ((e j).choose k.1 : K)).det ≠ 0 := fun hzero ↦
  TauCeti.det_descPochhammer_eval_ne_zero (R := K) (Nat.cast_injective.comp he) <| by
    rw [show (Matrix.of fun k j : Fin d ↦ (descPochhammer K k.1).eval ((Nat.cast ∘ e) j : K)) =
        Matrix.of fun k j : Fin d ↦
          (k.1.factorial : K) * (Matrix.of fun k' j' : Fin d ↦ ((e j').choose k'.1 : K)) k j by
      ext k j; simp only [Matrix.of_apply, Function.comp_apply]
      rw [descPochhammer_eval_eq_descFactorial]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (e j) k.1),
      Matrix.det_mul_column, hzero, mul_zero]

private noncomputable def echelonBasisOfCell {K : Type*} [Field K] {d m : ℕ} {hdm : d ≤ m}
    {a : Option K} {lam : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)} (hx : x ∈ osculatingSchubertCell K hdm a lam) :
    Module.Basis (Fin d) K x := by
  have : Module.Finite K (Polynomial.degreeLT K m) :=
    Module.Finite.of_basis (osculatingBasis K m a)
  let b₀ := osculatingBasis K m a
  have hpiv := mem_osculatingSchubertCell_iff_flagPivots.mp hx
  let equivPiv : Fin d ≃ b₀.flagPivots x := Equiv.ofBijective
    (fun j ↦ ⟨lamPivotEmb hdm lam j, hpiv ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
    ⟨fun _ _ h ↦ (lamPivotEmb hdm lam).injective (congrArg Subtype.val h), fun ⟨s, hs⟩ ↦ by
      rw [hpiv, Finset.mem_map] at hs; obtain ⟨j, -, hj⟩ := hs; exact ⟨j, Subtype.ext hj⟩⟩
  have hli_e : LinearIndependent K (fun j ↦ (⟨b₀.flagEchelon x (lamPivotEmb hdm lam j),
      b₀.flagEchelon_mem x (lamPivotEmb hdm lam j)⟩ : x)) :=
    LinearIndependent.of_comp (Submodule.subtype x)
      (b₀.linearIndependent_flagEchelon (W := x).comp equivPiv equivPiv.injective)
  refine Basis.mk hli_e (Submodule.eq_top_of_finrank_eq ?_).ge
  rw [finrank_span_eq_card hli_e, Fintype.card_fin, finrank_of_mem_osculatingSchubertCell hx]

private lemma coe_echelonBasisOfCell {K : Type*} [Field K] {d m : ℕ} {hdm : d ≤ m}
    {a : Option K} {lam : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)} (hx : x ∈ osculatingSchubertCell K hdm a lam)
    (j : Fin d) : (echelonBasisOfCell hx j : Polynomial.degreeLT K m) =
      (osculatingBasis K m a).flagEchelon x (lamPivotEmb hdm lam j) := by simp [echelonBasisOfCell]

/-- Exact degree of the Hasse Wronskian on `osculatingSchubertCell K hdm none lam`:
`natDegree (hasseWronskian f) = d * (m - d) - |λ|`. -/
theorem natDegree_hasseWronskian_eq_of_mem_osculatingSchubertCell_none {K : Type*} [Field K]
    [CharZero K] {d m : ℕ} {hdm : d ≤ m} {lam : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)} (hx : x ∈ osculatingSchubertCell K hdm none lam)
    (b : Module.Basis (Fin d) K x) :
    (hasseWronskian (fun i ↦ (b i).1.1)).natDegree = d * (m - d) - lam.1.card := by
  let b₀ := osculatingBasis K m none
  let p : Fin d → Fin m := lamPivotEmb hdm lam
  have hp_mem : ∀ j : Fin d, p j ∈ b₀.flagPivots x := fun j ↦
    mem_osculatingSchubertCell_iff_flagPivots.mp hx ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let b_ech := echelonBasisOfCell hx
  let e_poly : Fin d → K[X] := fun j ↦ (b_ech j).1.1
  obtain ⟨c, hc0, hchg⟩ := hasseWronskian_basis_change b_ech b; rw [hchg, natDegree_C_mul hc0]
  have he_deg : ∀ j : Fin d, (e_poly j).natDegree ≤ (p j).1 := fun j ↦ by
    have hdeg := (mem_osculatingFlag_none_iff K).mp (b₀.flagEchelon_mem_flag x (p j))
    rw [show e_poly j = (b₀.flagEchelon x (p j)).1 from
      congrArg Subtype.val (coe_echelonBasisOfCell hx j)]
    refine natDegree_le_iff_degree_le.mpr ?_; rw [Fin.val_succ] at hdeg
    cases hd : (b₀.flagEchelon x (p j)).1.degree with
    | bot => exact bot_le
    | coe n =>
      rw [hd, Nat.cast_add, Nat.cast_one] at hdeg
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hdeg))
  have he_coeff : ∀ j : Fin d, (e_poly j).coeff (p j).1 = 1 := fun j ↦ by
    have hrep := b₀.repr_flagEchelon (p j) (hp_mem j)
    rw [Finsupp.single_eq_same, osculatingBasis_none_repr] at hrep
    simpa [e_poly, b_ech, coe_echelonBasisOfCell] using hrep
  let M : Matrix (Fin d) (Fin d) K[X] := Matrix.of fun k j ↦ X ^ k.1 * hasseDeriv k.1 (e_poly j)
  have hMdeg : ∀ k j : Fin d, (M k j).natDegree ≤ (p j).1 := fun k j ↦
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      simp only [M, Matrix.of_apply, coeff_X_pow_mul_hasseDeriv]
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (he_deg j) hn), mul_zero]
  have hMtop : M.det.coeff (∑ j : Fin d, (p j).1) ≠ 0 := by
    rw [Matrix.coeff_det_sum_eq_of_natDegree_le M (fun j ↦ (p j).1) hMdeg,
      show (Matrix.of fun k j : Fin d ↦ (M k j).coeff (p j).1) =
        Matrix.of fun k j : Fin d ↦ (((p j).1).choose k.1 : K) by
      ext k j; simp [M, coeff_X_pow_mul_hasseDeriv, he_coeff j]]
    exact det_choose_ne_zero (Fin.val_strictMono.comp (lamPivotEmb hdm lam).strictMono).injective
  have hMdet_deg : M.det.natDegree = ∑ j : Fin d, (p j).1 :=
    le_antisymm (Matrix.natDegree_det_le_of_natDegree_le M _ hMdeg) (le_natDegree_of_ne_zero hMtop)
  have hsum_deg : M.det.natDegree = (∑ k : Fin d, k.1) + (hasseWronskian e_poly).natDegree := by
    rw [show M.det = X ^ (∑ k : Fin d, k.1) * hasseWronskian e_poly by
      rw [hasseWronskian_def, ← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column]; rfl,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (hasseWronskian_ne_zero_of_basis b_ech),
      natDegree_X_pow]
  have hp_sum : ∑ j : Fin d, (p j).1 + lam.1.card = d * (m - d) + ∑ j : Fin d, j.1 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le,
      ← Fin.sum_univ_eq_sum_range, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun j _ ↦ (show (p j).1 + lam.1.rowLen j.1 = (m - d) + j.1 by
        simp only [p, coe_lamPivotEmb_apply]; have := lam.rowLen_le j.1; omega),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  change (hasseWronskian e_poly).natDegree = d * (m - d) - lam.1.card
  have := lam.card_add_card_dual; omega

/-- Exact `(X + C a)`-divisibility of the Hasse Wronskian on `osculatingSchubertCell` at `some a`:
`(X + C a) ^ |λ| ∣ W_H(f)` and `¬ (X + C a) ^ (|λ| + 1) ∣ W_H(f)`. -/
theorem exact_pow_dvd_hasseWronskian_of_mem_osculatingSchubertCell_some {K : Type*} [Field K]
    [CharZero K] {d m : ℕ} {hdm : d ≤ m} {a : K} {lam : YoungDiagram.BoxDiagram d (m - d)}
    {x : Submodule K (Polynomial.degreeLT K m)}
    (hx : x ∈ osculatingSchubertCell K hdm (some a) lam) (b : Module.Basis (Fin d) K x) :
    (X + C a) ^ lam.1.card ∣ hasseWronskian (fun i ↦ (b i).1.1) ∧
    ¬ (X + C a) ^ (lam.1.card + 1) ∣ hasseWronskian (fun i ↦ (b i).1.1) := by
  let b₀ := osculatingBasis K m (some a)
  let p : Fin d → Fin m := lamPivotEmb hdm lam
  have hp_mem : ∀ j : Fin d, p j ∈ b₀.flagPivots x := fun j ↦
    mem_osculatingSchubertCell_iff_flagPivots.mp hx ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let b_ech := echelonBasisOfCell hx
  let e_poly : Fin d → K[X] := fun j ↦ (b_ech j).1.1
  obtain ⟨c, hc0, hchg⟩ := hasseWronskian_basis_change b_ech b
  have hunitC : IsUnit (C c : K[X]) := (isUnit_iff_ne_zero.mpr hc0).map C
  rw [hchg, hunitC.dvd_mul_left, hunitC.dvd_mul_left]
  let g : Fin d → K[X] := fun j ↦ taylor (-a) (e_poly j)
  change (X + C a) ^ lam.1.card ∣ hasseWronskian e_poly ∧
    ¬ (X + C a) ^ (lam.1.card + 1) ∣ hasseWronskian e_poly
  rw [X_add_C_pow_dvd_iff_X_pow_dvd_taylor, X_add_C_pow_dvd_iff_X_pow_dvd_taylor,
    ← hasseWronskian_taylor (-a) e_poly]
  let r : Fin d → ℕ := fun j ↦ m - 1 - (p j).1
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    have := (p i).isLt; have := (p j).isLt
    exact (lamPivotEmb hdm lam).injective (Fin.ext (by
      change (p i).1 = (p j).1; change m - 1 - (p i).1 = m - 1 - (p j).1 at hij; omega))
  have hg_low : ∀ j : Fin d, ∀ n < r j, (g j).coeff n = 0 := fun j n hn ↦ by
    have hX := (X_add_C_pow_dvd_iff_X_pow_dvd_taylor a _ _).mp
      ((mem_osculatingFlag_some_iff K).mp (b₀.flagEchelon_mem_flag x (p j)))
    rw [← show e_poly j = (b₀.flagEchelon x (p j)).1 from
      congrArg Subtype.val (coe_echelonBasisOfCell hx j)] at hX
    exact X_pow_dvd_iff.mp hX n (by rw [Fin.val_succ]; dsimp [r] at hn; omega)
  have hg_lead : ∀ j : Fin d, (g j).coeff (r j) = 1 := fun j ↦ by
    have hrep := b₀.repr_flagEchelon (p j) (hp_mem j)
    rw [Finsupp.single_eq_same, osculatingBasis_some_repr] at hrep
    simpa [g, e_poly, b_ech, coe_echelonBasisOfCell] using hrep
  let M : Matrix (Fin d) (Fin d) K[X] := Matrix.of fun k j ↦ X ^ k.1 * hasseDeriv k.1 (g j)
  choose Q hQ using fun k j : Fin d ↦ (show X ^ (r j) ∣ M k j from
    X_pow_dvd_iff.mpr fun n hn ↦ by
      simp only [M, Matrix.of_apply, coeff_X_pow_mul_hasseDeriv, hg_low j n hn, mul_zero])
  have hQ0 : ∀ k j : Fin d, (Q k j).eval 0 = ((r j).choose k.1 : K) := fun k j ↦ by
    rw [← coeff_zero_eq_eval_zero]
    have hc := congrArg (fun f : K[X] ↦ f.coeff (r j)) (hQ k j); dsimp [M] at hc
    rw [coeff_X_pow_mul_hasseDeriv, hg_lead j, mul_one, coeff_X_pow_mul'] at hc; simpa using hc.symm
  have hr_sum : ∑ j : Fin d, r j = (∑ k : Fin d, k.1) + lam.1.card := by
    rw [YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le, ← Fin.sum_univ_eq_sum_range,
      Finset.sum_congr rfl fun j _ ↦ (show r j = (d - 1 - j.1) + lam.1.rowLen j.1 by
        dsimp [r, p]; rw [coe_lamPivotEmb_apply]; have := j.isLt; have := lam.rowLen_le j.1; omega),
      Finset.sum_add_distrib]
    congr 1; rw [Fin.sum_univ_eq_sum_range (d - 1 - ·) d, Fin.sum_univ_eq_sum_range (fun j ↦ j) d]
    exact Finset.sum_range_reflect (fun j ↦ j) d
  have hW_eq : hasseWronskian g = X ^ lam.1.card * (Matrix.of Q).det :=
    mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) <| by
      calc X ^ (∑ k : Fin d, k.1) * hasseWronskian g = M.det := by
            rw [hasseWronskian_def, ← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column]; rfl
        _ = X ^ (∑ j : Fin d, r j) * (Matrix.of Q).det := by
            rw [← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_row]; congr 1; ext1 k j; exact hQ k j
        _ = X ^ (∑ k : Fin d, k.1) * (X ^ lam.1.card * (Matrix.of Q).det) := by
            rw [hr_sum, pow_add, mul_assoc]
  have hQdet_eval : (Matrix.of Q).det.eval 0 ≠ 0 := by
    change (evalRingHom (0 : K)) (Matrix.of Q).det ≠ 0
    rw [RingHom.map_det, show (evalRingHom (0 : K)).mapMatrix (Matrix.of Q) =
        Matrix.of fun k j : Fin d ↦ ((r j).choose k.1 : K) by
      ext k j; simpa [coe_evalRingHom] using hQ0 k j]
    exact det_choose_ne_zero hr_inj
  refine ⟨⟨(Matrix.of Q).det, hW_eq⟩, fun ⟨q, hq⟩ ↦ hQdet_eval ?_⟩
  rw [hW_eq, pow_succ, mul_assoc] at hq
  rw [mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hq, eval_mul, eval_X, zero_mul]

/-- **Wronskian–Schubert Divisibility Theorem (finite point, Hasse Wronskian)**. -/
theorem pow_dvd_hasseWronskian_iff_exists_osculatingSchubertSet {K : Type*} [Field K] [CharZero K]
    {d m : ℕ} (hdm : d ≤ m) (a : K) (k : ℕ)
    {x : Submodule K (Polynomial.degreeLT K m)} (b : Module.Basis (Fin d) K x) :
    (X + C a) ^ k ∣ hasseWronskian (fun i ↦ (b i).1.1) ↔
      ∃ lam : YoungDiagram.BoxDiagram d (m - d),
        lam.1.card = k ∧ x ∈ osculatingSchubertSet K hdm (some a) lam := by
  obtain ⟨mu, hmu, -⟩ := existsUnique_mem_osculatingSchubertCell hdm (some a)
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin] : Module.finrank K x = d)
  obtain ⟨hdvd, hndvd⟩ := exact_pow_dvd_hasseWronskian_of_mem_osculatingSchubertCell_some hmu b
  rw [show ((X + C a) ^ k ∣ hasseWronskian (fun i ↦ (b i).1.1) ↔ k ≤ mu.1.card) from
    ⟨fun hk ↦ by_contra fun hgt ↦
        hndvd ((pow_dvd_pow (X + C a) (by omega : mu.1.card + 1 ≤ k)).trans hk),
      fun hk ↦ (pow_dvd_pow (X + C a) hk).trans hdvd⟩]
  exact ⟨fun hk ↦ let ⟨lam, hle, hcard⟩ := mu.exists_le_and_card_eq hk
      ⟨lam, hcard, (mem_osculatingSchubertSet_iff_le_of_mem_cell hmu).mpr hle⟩,
    fun ⟨lam, hcard, hxlam⟩ ↦ hcard ▸ Finset.card_le_card
      (show lam.1.cells ⊆ mu.1.cells from
        (mem_osculatingSchubertSet_iff_le_of_mem_cell hmu).mp hxlam)⟩

/-- **Wronskian–Schubert Divisibility Theorem (point at infinity, Hasse Wronskian)**. -/
theorem natDegree_hasseWronskian_le_iff_exists_osculatingSchubertSet_none {K : Type*} [Field K]
    [CharZero K] {d m : ℕ} (hdm : d ≤ m) {k : ℕ} (hk : k ≤ d * (m - d))
    {x : Submodule K (Polynomial.degreeLT K m)} (b : Module.Basis (Fin d) K x) :
    (hasseWronskian (fun i ↦ (b i).1.1)).natDegree ≤ d * (m - d) - k ↔
      ∃ mu : YoungDiagram.BoxDiagram d (m - d),
        mu.1.card = k ∧ x ∈ osculatingSchubertSet K hdm none mu := by
  obtain ⟨nu, hnu, -⟩ := existsUnique_mem_osculatingSchubertCell hdm none
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin] : Module.finrank K x = d)
  have := nu.card_add_card_dual
  rw [natDegree_hasseWronskian_eq_of_mem_osculatingSchubertCell_none hnu b,
    show d * (m - d) - nu.1.card ≤ d * (m - d) - k ↔ k ≤ nu.1.card by omega]
  exact ⟨fun hknu ↦ let ⟨mu, hle, hcard⟩ := nu.exists_le_and_card_eq hknu
      ⟨mu, hcard, (mem_osculatingSchubertSet_iff_le_of_mem_cell hnu).mpr hle⟩,
    fun ⟨mu, hcard, hxmu⟩ ↦ hcard ▸ Finset.card_le_card
      (show mu.1.cells ⊆ nu.1.cells from
        (mem_osculatingSchubertSet_iff_le_of_mem_cell hnu).mp hxmu)⟩

/-- Existence of the Schubert partition at `∞` of size `d * (m - d) - deg W_H(f)`. -/
theorem exists_osculatingSchubertSet_none_of_hasseWronskian {K : Type*} [Field K] [CharZero K]
    {d m : ℕ} (hdm : d ≤ m) {x : Submodule K (Polynomial.degreeLT K m)}
    (b : Module.Basis (Fin d) K x) :
    ∃ mu : YoungDiagram.BoxDiagram d (m - d),
      mu.1.card = d * (m - d) - (hasseWronskian (fun i ↦ (b i).1.1)).natDegree ∧
      x ∈ osculatingSchubertSet K hdm none mu := by
  obtain ⟨nu, hnu, -⟩ := existsUnique_mem_osculatingSchubertCell hdm none
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin] : Module.finrank K x = d)
  have := natDegree_hasseWronskian_eq_of_mem_osculatingSchubertCell_none hnu b
  have := nu.card_add_card_dual
  exact ⟨nu, by omega, osculatingSchubertCell_subset_osculatingSchubertSet K hdm none nu hnu⟩

private lemma wronskian_eq_C_mul_hasseWronskian {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (g : Fin d → K[X]) :
    ∃ c : K, c ≠ 0 ∧ (derivative' : Derivation K K[X] K[X]).wronskian g = C c * hasseWronskian g :=
  ⟨∏ k : Fin d, (k.1.factorial : K),
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1),
    by rw [← prod_factorial_mul_hasseWronskian, map_prod]; simp⟩

/-- Classical Wronskian version of `pow_dvd_hasseWronskian_iff_exists_osculatingSchubertSet`. -/
theorem pow_dvd_wronskian_iff_exists_osculatingSchubertSet {K : Type*} [Field K] [CharZero K]
    {d m : ℕ} (hdm : d ≤ m) (a : K) (k : ℕ) {x : Submodule K (Polynomial.degreeLT K m)}
    (b : Module.Basis (Fin d) K x) :
    (X + C a) ^ k ∣ (derivative' : Derivation K K[X] K[X]).wronskian (fun i ↦ (b i).1.1) ↔
      ∃ lam : YoungDiagram.BoxDiagram d (m - d),
        lam.1.card = k ∧ x ∈ osculatingSchubertSet K hdm (some a) lam := by
  obtain ⟨c, hc0, heq⟩ := wronskian_eq_C_mul_hasseWronskian (fun i ↦ (b i).1.1)
  rw [heq, ((isUnit_iff_ne_zero.mpr hc0).map C).dvd_mul_left]
  exact pow_dvd_hasseWronskian_iff_exists_osculatingSchubertSet hdm a k b

/-- Classical Wronskian version of `natDegree_hasseWronskian_le` at `∞`. -/
theorem natDegree_wronskian_le_iff_exists_osculatingSchubertSet_none {K : Type*} [Field K]
    [CharZero K] {d m : ℕ} (hdm : d ≤ m) {k : ℕ} (hk : k ≤ d * (m - d))
    {x : Submodule K (Polynomial.degreeLT K m)} (b : Module.Basis (Fin d) K x) :
    ((derivative' : Derivation K K[X] K[X]).wronskian (fun i ↦ (b i).1.1)).natDegree ≤
        d * (m - d) - k ↔ ∃ mu : YoungDiagram.BoxDiagram d (m - d),
          mu.1.card = k ∧ x ∈ osculatingSchubertSet K hdm none mu := by
  obtain ⟨c, hc0, heq⟩ := wronskian_eq_C_mul_hasseWronskian (fun i ↦ (b i).1.1)
  rw [heq, natDegree_C_mul hc0]
  exact natDegree_hasseWronskian_le_iff_exists_osculatingSchubertSet_none hdm hk b

/-- Classical Wronskian version of `exists_osculatingSchubertSet_none_of_hasseWronskian`. -/
theorem exists_osculatingSchubertSet_none_of_wronskian {K : Type*} [Field K] [CharZero K]
    {d m : ℕ} (hdm : d ≤ m) {x : Submodule K (Polynomial.degreeLT K m)}
    (b : Module.Basis (Fin d) K x) : ∃ mu : YoungDiagram.BoxDiagram d (m - d),
      mu.1.card = d * (m - d) -
        ((derivative' : Derivation K K[X] K[X]).wronskian (fun i ↦ (b i).1.1)).natDegree ∧
      x ∈ osculatingSchubertSet K hdm none mu := by
  obtain ⟨c, hc0, heq⟩ := wronskian_eq_C_mul_hasseWronskian (fun i ↦ (b i).1.1)
  rw [heq, natDegree_C_mul hc0]; exact exists_osculatingSchubertSet_none_of_hasseWronskian hdm b

end WronskianSchubert

/-! ### 5. Explicit Non-Vacuity Witness -/

section NonVacuityWitness

/-- `[Nontrivial]` witness for `d = 1, m = 2`: `Polynomial.degreeLT ℂ 2` is nontrivial,
`osculatingSchubertCell ℂ (by decide : 1 ≤ 2) (some 0) (boxTop 1 1)` contains `span {X}` (real)
and excludes `span {X + I}` (non-real). -/
theorem exists_osculatingSchubert_witness_fin2 :
    Nontrivial (Polynomial.degreeLT ℂ 2) ∧
      ∃ (x₁ x₂ : Submodule ℂ (Polynomial.degreeLT ℂ 2)),
        x₁ ∈ osculatingSchubertCell ℂ (by decide : 1 ≤ 2) (some 0)
          (YoungDiagram.BoxDiagram.boxTop 1 1) ∧ IsRealSubspace x₁ ∧
        x₂ ∉ osculatingSchubertCell ℂ (by decide : 1 ≤ 2) (some 0)
          (YoungDiagram.BoxDiagram.boxTop 1 1) ∧ ¬ IsRealSubspace x₂ := by
  have : Nontrivial (Polynomial.degreeLT ℂ 2) := (degreeLTEquiv ℂ 2).symm.injective.nontrivial
  let v₁ : Polynomial.degreeLT ℂ 2 := ⟨X, mem_degreeLT.mpr (by rw [degree_X]; decide)⟩
  let v₂ : Polynomial.degreeLT ℂ 2 :=
    ⟨X + C Complex.I, mem_degreeLT.mpr (by rw [degree_X_add_C]; decide)⟩
  refine ⟨inferInstance, Submodule.span ℂ {v₁}, Submodule.span ℂ {v₂}, ?_,
    isRealSubspace_span_X, ?_, not_isRealSubspace_span_X_add_I⟩
  · rw [mem_osculatingSchubertCell_iff_flagPivots]
    have h0_piv : (⟨0, by decide⟩ : Fin 2) ∈
        (osculatingBasis ℂ 2 (some 0)).flagPivots (Submodule.span ℂ {v₁}) :=
      Basis.mem_flagPivots.mpr ⟨v₁, Submodule.subset_span rfl,
        by rw [mem_osculatingFlag_some_iff]; simp [v₁], by simp [v₁]⟩
    have hcard : ((osculatingBasis ℂ 2 (some 0)).flagPivots (Submodule.span ℂ {v₁})).card = 1 :=
      (Basis.card_flagPivots _ _).trans
        (finrank_span_singleton fun h ↦ X_ne_zero (congrArg Subtype.val h))
    rw [(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_piv)
      (by rw [hcard, Finset.card_singleton])).symm]
    ext j; simp only [Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.exists_fin_one]
    exact ⟨fun h ↦ h ▸ Fin.ext (by simp), fun h ↦ h ▸ Fin.ext (by simp)⟩
  · rw [mem_osculatingSchubertCell_iff_flagPivots]; intro h
    obtain ⟨w, hw_span, hw_flag, hw_ne⟩ := Basis.mem_flagPivots.mp
      (h ▸ Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, Fin.ext (by simp)⟩ : (⟨0, by decide⟩ : Fin 2) ∈
        (osculatingBasis ℂ 2 (some 0)).flagPivots (Submodule.span ℂ {v₂}))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
    rcases (mem_osculatingFlag_some_iff ℂ).mp hw_flag with ⟨q, hq⟩
    have hc0 := (mul_eq_zero.mp (by simpa [v₂] using congrArg (eval 0) hq)).resolve_right
      Complex.I_ne_zero
    rw [hc0, zero_smul, map_zero] at hw_ne; exact hw_ne rfl

end NonVacuityWitness
end Module.Grassmannian
