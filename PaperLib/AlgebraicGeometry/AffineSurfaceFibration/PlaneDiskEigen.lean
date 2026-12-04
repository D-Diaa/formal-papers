module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskValuation
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskMatrix
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PolynomialLuroth
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Eigenvalue Grouping and Fiber Characteristic Polynomials for a Sathaye Disk Tower

Given a `DiskTower D` over a DVR `V`, an element `z_t : κ[X]` with `ρ(Z_t) = C z_t`, a lifted
multiplication matrix `Mlift` over `V[X]` of precision `towerExp T.e T.r T.t + 1`, and a valuation
subring `A : ValuationSubring Ω` dominating `V[X]_{(π)}` over which `(Mlift.map ιV).charpoly`
splits, this module proves:
1. `sum_towerDigit_mul_towerExp_le_towerExp`: every tower monomial has `π`-exponent `≤ E_t`.
2. `exists_primitive_in_towerSubalg`: `K_t / D.K0` has a primitive element `θ ∈ C_t`.
3. `exists_eigenvalue_grouping_and_fiber_charpoly`: upper-triangularization over `A` yields
   eigenvalues `lam : Fin d → Ω` with `Z_j(lam i) ∈ A` (`j ≤ T.t`), grouped via
   `idx : Fin D_t × Fin m_t ≃ Fin d` by the `D_t` residue embeddings `τ_k : K_t →+* κ_Ω`,
   and the `θ + c z_t` slope-avoidance argument proves that on each fiber `k`,
   `∏ j : Fin m_t, (X - C (ψ(Z_t(lam (idx (k, j)))))) = ((minpoly K_t z_t).map (τ k)) ^ q`
   where `e_next * q = m_t`.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

/-! ### 1. Combinatorial Exponent Bound and Upper-Triangular Matrix Helpers -/

/-- For every `n : ℕ`, the weighted `π`-exponent of `monomProd e Z t n` is at most
`towerExp e r t`. -/
private theorem sum_towerDigit_mul_towerExp_le_towerExp {e r : ℕ → ℕ} {t : ℕ}
    (he : ∀ i < t, 0 < e i) (n : ℕ) :
    ∑ i ∈ Finset.range t, towerDigit e i n * towerExp e r i ≤ towerExp e r t := by
  cases t with
  | zero => simp [towerExp_zero]
  | succ k =>
    rw [towerExp_succ]
    exact le_trans
      (sum_towerDigit_mul_towerExp_le e r k (fun i hi ↦ he i (Nat.lt_succ_of_le hi)) n)
      (Nat.le_add_right _ _)

/-- Polynomial evaluation commutes with conjugation by a matrix unit. -/
private theorem aeval_conj_units {R : Type*} [CommRing R] {m : ℕ}
    (U : (Matrix (Fin m) (Fin m) R)ˣ) (M : Matrix (Fin m) (Fin m) R) (P : R[X]) :
    Polynomial.aeval (U.inv * M * U.val) P = U.inv * Polynomial.aeval M P * U.val := by
  have hpow : ∀ n : ℕ, (U.inv * M * U.val) ^ n = U.inv * M ^ n * U.val := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc U.inv * M ^ k * U.val * (U.inv * M * U.val)
          = U.inv * M ^ k * (U.val * U.inv) * M * U.val := by simp only [Matrix.mul_assoc]
        _ = U.inv * (M ^ k * M) * U.val := by
            rw [U.val_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, hpow n, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]

/-- The characteristic polynomial of an upper-triangular matrix over a commutative ring is the
product of `X - C (T i i)` over the diagonal. -/
private theorem charpoly_eq_prod_sub_C_of_isUpperTriangular {R : Type*} [CommRing R] {m : ℕ}
    {T : Matrix (Fin m) (Fin m) R} (hT : T.IsUpperTriangular) :
    T.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (T i i)) := by
  have hchar : (Matrix.charmatrix T).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [Matrix.charmatrix_apply_ne T i j hne, hT hij, map_zero, neg_zero]
  rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular hchar]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.charmatrix_apply_eq]

/-- Roots multiset of `∏ i : Fin m, (X - C (a i))` over a field. -/
private theorem roots_prod_X_sub_C_univ {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) :
    (∏ i : Fin m, (Polynomial.X - Polynomial.C (a i))).roots =
      (Finset.univ : Finset (Fin m)).val.map a := by
  have hne : (∏ i : Fin m, (Polynomial.X - Polynomial.C (a i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (a i)
  rw [Polynomial.roots_prod _ _ hne]
  have hmap : ∀ i : Fin m, (Polynomial.X - Polynomial.C (a i)).roots = {a i} :=
    fun i ↦ Polynomial.roots_X_sub_C (a i)
  simp [hmap, Multiset.bind_singleton]

/-- Given a finite family of pairs `(a₁ p, b₁ p)` and `(a₂ p, b₂ p)` in `L` with
`a₁ p ≠ a₂ p` and an injective hom `ι : κ →+* L` from a characteristic-zero field `κ`,
there exists `c ≠ 0` in `κ` avoiding every `a₁ p + ι c * b₁ p = a₂ p + ι c * b₂ p`. -/
private theorem exists_scalar_avoiding_lines {κ L ι_idx : Type*} [Field κ] [CharZero κ]
    [Field L] (ι : κ →+* L) (s : Finset ι_idx) (a₁ a₂ b₁ b₂ : ι_idx → L)
    (ha : ∀ p ∈ s, a₁ p ≠ a₂ p) :
    ∃ c : κ, c ≠ 0 ∧ ∀ p ∈ s, a₁ p + ι c * b₁ p ≠ a₂ p + ι c * b₂ p := by
  let bad : ι_idx → Set κ := fun p ↦
    {c : κ | a₁ p + ι c * b₁ p = a₂ p + ι c * b₂ p}
  have hfin_p : ∀ p ∈ s, (bad p).Finite := by
    intro p hp
    refine Set.Subsingleton.finite ?_
    intro c₁ hc₁ c₂ hc₂
    have h1 : a₁ p + ι c₁ * b₁ p = a₂ p + ι c₁ * b₂ p := hc₁
    have h2 : a₁ p + ι c₂ * b₁ p = a₂ p + ι c₂ * b₂ p := hc₂
    have hsub : ι (c₁ - c₂) * (b₁ p - b₂ p) = 0 := by
      rw [map_sub]; linear_combination h1 - h2
    rcases mul_eq_zero.mp hsub with hι0 | hb0
    · exact sub_eq_zero.mp (ι.injective (hι0.trans (map_zero ι).symm))
    · exfalso; apply ha p hp
      have hbeq : b₁ p = b₂ p := sub_eq_zero.mp hb0
      rw [hbeq] at h1; exact add_right_cancel h1
  let B : Set κ := {0} ∪ ⋃ p ∈ s, bad p
  have hB_fin : B.Finite := (Set.finite_singleton 0).union (s.finite_toSet.biUnion hfin_p)
  have hinf : (Set.range (Nat.cast : ℕ → κ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨c, _, hc⟩ := (hinf.sdiff hB_fin).nonempty
  refine ⟨c, fun h0 ↦ hc (Or.inl h0), fun p hp heq ↦ hc (Or.inr (Set.mem_biUnion hp heq))⟩

/-! ### 2. Primitive Element in `C_t` and Denominator-Controlled Tower Lifts -/

section DvrTower

variable {V K κ : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]
  [Field κ] [CharZero κ]

/-- Every tower field `K_t = D.towerField T.z T.t` has a primitive element over `D.K0` coming
from `D.towerSubalg T.z T.t`. -/
private theorem exists_primitive_in_towerSubalg (D : DvrPlaneRing V K κ) (T : DiskTower D) :
    ∃ (θ : κ[X]) (hθ : θ ∈ D.towerSubalg T.z T.t),
      let θ₁ : D.towerField T.z T.t :=
        ⟨algebraMap κ[X] (RatFunc κ) θ, D.towerSubalg_mem_towerField T.z T.t hθ⟩
      IntermediateField.adjoin D.K0 ({θ₁} : Set (D.towerField T.z T.t)) = ⊤ := by
  classical
  let Dt := towerDeg T.e T.t
  let Kt := D.towerField T.z T.t
  obtain ⟨bt, hbt⟩ := T.towerField_basis T.t le_rfl
  have hfd : FiniteDimensional D.K0 Kt := Module.Finite.of_basis bt
  have hcz_K0 : CharZero D.K0 :=
    charZero_of_injective_algebraMap (algebraMap κ D.K0).injective
  have hint_Kt : Algebra.IsIntegral D.K0 Kt :=
    @Algebra.IsIntegral.of_finite D.K0 Kt _ _ _ hfd
  have hsep : Algebra.IsSeparable D.K0 Kt :=
    ⟨fun x ↦ @Irreducible.separable D.K0 _ hcz_K0 _
      (minpoly.irreducible (hint_Kt.isIntegral x))⟩
  obtain ⟨θ₀, hθ₀⟩ := @Field.exists_primitive_element D.K0 Kt _ _ _ hfd hsep
  let num : Fin Dt → κ[X] := fun n ↦
    Classical.choose (exists_div_eq_of_mem_K0 D (bt.repr θ₀ n))
  let den : Fin Dt → κ[X] := fun n ↦
    Classical.choose (Classical.choose_spec (exists_div_eq_of_mem_K0 D (bt.repr θ₀ n)))
  have hden_ne : ∀ n : Fin Dt, den n ≠ 0 := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (exists_div_eq_of_mem_K0 D (bt.repr θ₀ n)))).1
  have hfrac : ∀ n : Fin Dt, bt.repr θ₀ n * D.ι (den n) = D.ι (num n) := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (exists_div_eq_of_mem_K0 D (bt.repr θ₀ n)))).2
  let B : κ[X] := ∏ n : Fin Dt, den n
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ ↦ hden_ne n
  have hιB_ne : D.ι B ≠ 0 := fun h0 ↦ hB_ne (D.ι_injective (h0.trans (map_zero D.ι).symm))
  let θ : κ[X] := ∑ n : Fin Dt,
    (num n * ∏ m ∈ Finset.univ.erase n, den m).comp D.f * monomProd T.e T.z T.t n.1
  have hθ_mem : θ ∈ D.towerSubalg T.z T.t :=
    Subalgebra.sum_mem _ fun n _ ↦ mul_mem (D.mem_towerSubalg_of_comp_f T.z T.t _)
      (by rw [monomProd_eq]; exact Subalgebra.prod_mem _ fun _ hi ↦
        pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)
  let θ₁ : Kt :=
    ⟨algebraMap κ[X] (RatFunc κ) θ, D.towerSubalg_mem_towerField T.z T.t hθ_mem⟩
  have hθ₁_eq : θ₁ = algebraMap D.K0 Kt (D.ι B) * θ₀ := by
    apply Subtype.ext
    have hrepr := (bt.sum_repr θ₀).symm
    conv_rhs => rw [hrepr]
    rw [Finset.mul_sum, AddSubmonoidClass.coe_finsetSum]
    change algebraMap κ[X] (RatFunc κ) θ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hprod_eq : den n * (∏ m ∈ Finset.univ.erase n, den m) = B :=
      Finset.mul_prod_erase Finset.univ den (Finset.mem_univ n)
    have hmul_c :
        D.ι B * bt.repr θ₀ n = D.ι (num n * ∏ m ∈ Finset.univ.erase n, den m) := by
      rw [← hprod_eq, map_mul, map_mul]
      linear_combination (D.ι (∏ m ∈ Finset.univ.erase n, den m)) * hfrac n
    have hsub : (algebraMap D.K0 Kt (D.ι B) * (bt.repr θ₀ n • bt n) : Kt) =
        algebraMap D.K0 Kt (D.ι (num n * ∏ m ∈ Finset.univ.erase n, den m)) * bt n := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hmul_c]
    rw [hsub, IntermediateField.coe_mul, hbt n, map_mul]
    rfl
  refine ⟨θ, hθ_mem, ?_⟩
  rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_le_iff]
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  have hθ₀_eq : θ₀ = algebraMap D.K0 Kt (D.ι B)⁻¹ * θ₁ := by
    rw [hθ₁_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hιB_ne, map_one, one_mul]
  rw [hy, hθ₀_eq]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ rfl)

/-- Any two field homomorphisms out of `K_t` that agree on `D.K0` and on a primitive element `θ₁`
are equal. -/
private theorem eq_of_primitive_eq {L : Type*} [Field L]
    {D : DvrPlaneRing V K κ} {T : DiskTower D} {θ₁ : D.towerField T.z T.t}
    (hprim : IntermediateField.adjoin D.K0 ({θ₁} : Set (D.towerField T.z T.t)) = ⊤)
    {σ₁ σ₂ : D.towerField T.z T.t →+* L}
    (hK0 : ∀ c : D.K0, σ₁ (algebraMap D.K0 _ c) = σ₂ (algebraMap D.K0 _ c))
    (hθ : σ₁ θ₁ = σ₂ θ₁) : σ₁ = σ₂ := by
  let Kt := D.towerField T.z T.t
  obtain ⟨bt, _⟩ := T.towerField_basis T.t le_rfl
  have hfd : FiniteDimensional D.K0 Kt := Module.Finite.of_basis bt
  have hint : IsIntegral D.K0 θ₁ :=
    @Algebra.IsIntegral.isIntegral D.K0 Kt _ _ _ (@Algebra.IsIntegral.of_finite D.K0 Kt _ _ _ hfd)
      θ₁
  ext y
  have hy : y ∈ (IntermediateField.adjoin D.K0 ({θ₁} : Set Kt)).toSubalgebra := by
    rw [hprim]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, rfl⟩ := hy
  change σ₁ (Polynomial.aeval θ₁ p) = σ₂ (Polynomial.aeval θ₁ p)
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hθ]
  have hcomp : σ₁.comp (algebraMap D.K0 Kt) = σ₂.comp (algebraMap D.K0 Kt) :=
    RingHom.ext hK0
  rw [hcomp]

/-- Helper: `eval x` distributes over finite sums. -/
private theorem eval_finset_sum_eigen {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Lifts `h + C c * z_t` (`h ∈ C_t`, `c ∈ κ`) to `Z_{h, c} ∈ D.A` and `Q_{h, c} ∈ V[X][X]`
with `π^{E_t} * Z_{h, c} = D.embedV Q_{h, c}`, where `E_t = towerExp T.e T.r T.t`. -/
private theorem exists_tower_combo_lift (D : DvrPlaneRing V K κ) (T : DiskTower D)
    {z_t : κ[X]} (hρZt : D.ρ ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩ = Polynomial.C z_t)
    {h : κ[X]} (hh : h ∈ D.towerSubalg T.z T.t) (c : κ) :
    let Et := towerExp T.e T.r T.t
    ∃ (Zhc : D.A) (Qhc : V[X][X]),
      D.ρ Zhc = Polynomial.C (h + Polynomial.C c * z_t) ∧
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ Et))) * (Zhc : K[X][X]) = D.embedV Qhc ∧
      ∀ {Ω : Type*} [Field Ω] (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
        (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
        (φ : D.K0 →+* IsLocalRing.ResidueField A)
        (_ : ∀ p : V[X], φ (D.ι (p.map D.res)) =
          IsLocalRing.residue A ⟨ιK (p.map (algebraMap V K)), hA_V p⟩)
        {x : Ω} (hx : ∀ i ≤ T.t, ((T.Z i).map ιK).eval x ∈ A)
        (σ : D.towerField T.z T.t →+* IsLocalRing.ResidueField A)
        (_ : ∀ a : D.K0, σ (algebraMap D.K0 _ a) = φ a)
        (_ : ∀ i (hi : i < T.t),
          σ ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
            IsLocalRing.residue A ⟨((T.Z i).map ιK).eval x, hx i (le_of_lt hi)⟩)
        (hZhc_A : ((Zhc : K[X][X]).map ιK).eval x ∈ A),
        IsLocalRing.residue A ⟨((Zhc : K[X][X]).map ιK).eval x, hZhc_A⟩ =
          σ ⟨algebraMap κ[X] (RatFunc κ) h, D.towerSubalg_mem_towerField T.z T.t hh⟩ +
            φ (D.ι (Polynomial.C c)) *
              IsLocalRing.residue A ⟨((T.Z T.t).map ιK).eval x, hx T.t le_rfl⟩ := by
  classical
  intro Et
  let Dt := towerDeg T.e T.t
  have het : ∀ i < T.t, 0 < T.e i := fun i hi ↦ T.he_pos hi
  obtain ⟨a, ha⟩ := T.towerSubalg_span T.t le_rfl h hh
  have hsurjP : Function.Surjective (Polynomial.mapRingHom D.res) :=
    Polynomial.map_surjective D.res D.hres_surj
  let aV : ℕ → V[X] := fun n ↦ Classical.choose (hsurjP (a n))
  have haV : ∀ n, (aV n).map D.res = a n := fun n ↦ Classical.choose_spec (hsurjP (a n))
  obtain ⟨cV, hcV⟩ := D.hres_surj c
  let Z0 : K[X][X] :=
    ∑ n ∈ Finset.range Dt, D.embedVX (aV n) * monomProd T.e T.Z T.t n
  have hZ0_mem : Z0 ∈ D.A :=
    Subalgebra.sum_mem _ fun n _ ↦ mul_mem (D.embedVX_mem (aV n))
      (by rw [monomProd_eq]; exact Subalgebra.prod_mem _ fun _ hi ↦
        pow_mem (T.hZ_mem _ (le_of_lt (Finset.mem_range.mp hi))) _)
  let Zhc_val : K[X][X] := Z0 + D.embedVX (Polynomial.C cV) * T.Z T.t
  have hZhc_mem : Zhc_val ∈ D.A :=
    add_mem hZ0_mem (mul_mem (D.embedVX_mem (Polynomial.C cV)) (T.hZ_mem T.t le_rfl))
  let Zhc : D.A := ⟨Zhc_val, hZhc_mem⟩
  have hρ_Zhc : D.ρ Zhc = Polynomial.C (h + Polynomial.C c * z_t) := by
    let ZA : ℕ → D.A := fun i ↦ if hi : i ≤ T.t then ⟨T.Z i, T.hZ_mem i hi⟩ else 0
    have hsplitA : Zhc = (∑ n ∈ Finset.range Dt,
        ⟨D.embedVX (aV n), D.embedVX_mem (aV n)⟩ * monomProd T.e ZA T.t n) +
        ⟨D.embedVX (Polynomial.C cV), D.embedVX_mem (Polynomial.C cV)⟩ *
          ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩ := by
      apply Subtype.ext; dsimp only [Zhc, Zhc_val, Z0]
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Subalgebra.coe_mul]; congr 1
      rw [monomProd_eq, monomProd_eq, SubmonoidClass.coe_finsetProd]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ T.t := le_of_lt (Finset.mem_range.mp hi)
      simp [ZA, hi_le]
    rw [hsplitA, map_add, map_mul, D.ρ_embedVX, Polynomial.map_C, hcV, Polynomial.C_comp, hρZt,
      map_sum, map_add Polynomial.C, map_mul Polynomial.C, ha]
    congr 1
    rw [map_sum Polynomial.C]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, D.ρ_embedVX, haV n, map_monomProd, map_mul Polynomial.C]
    congr 1
    rw [monomProd_eq, monomProd_eq, map_prod Polynomial.C]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < T.t := Finset.mem_range.mp hi
    have hi_le : i ≤ T.t := le_of_lt hi_lt
    simp only [ZA, hi_le, ↓reduceDIte, T.hρZ i hi_lt, map_pow]
  let Q0 : V[X][X] := ∑ n ∈ Finset.range Dt,
    Polynomial.C (Polynomial.C (D.π ^ (Et - ∑ i ∈ Finset.range T.t,
      towerDigit T.e i n * towerExp T.e T.r i)) * aV n) * monomProd T.e T.Q T.t n
  let Qhc : V[X][X] := Q0 + Polynomial.C (Polynomial.C cV) * T.Q T.t
  have hQ_eq : Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ Et))) * (Zhc : K[X][X]) =
      D.embedV Qhc := by
    change Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ Et))) *
      (Z0 + D.embedVX (Polynomial.C cV) * T.Z T.t) =
        D.embedV (Q0 + Polynomial.C (Polynomial.C cV) * T.Q T.t)
    rw [mul_add, map_add, map_mul]
    congr 1
    · rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      let sn := ∑ i ∈ Finset.range T.t, towerDigit T.e i n * towerExp T.e T.r i
      have hsn_le : sn ≤ Et := sum_towerDigit_mul_towerExp_le_towerExp het n
      have hmon_Q : Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ sn))) *
          monomProd T.e T.Z T.t n = D.embedV (monomProd T.e T.Q T.t n) := by
        have hπ_prod : Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ sn))) =
            ∏ i ∈ Finset.range T.t,
              (Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp T.e T.r i)))) ^
                towerDigit T.e i n := by
          rw [← Finset.prod_pow_eq_pow_sum, map_prod, map_prod, map_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← map_pow, ← map_pow, ← map_pow, ← pow_mul, mul_comm]
        rw [hπ_prod, monomProd_eq, monomProd_eq, ← Finset.prod_mul_distrib, map_prod]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [← mul_pow, T.embedV_Q (le_of_lt (Finset.mem_range.mp hi)), map_pow]
      rw [map_mul, D.embedV_apply, Polynomial.map_C, Polynomial.coe_mapRingHom,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.C_mul, ← hmon_Q]
      have hEt_split : Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ Et))) =
          Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ (Et - sn)))) *
            Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ sn))) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← pow_add, Nat.sub_add_cancel hsn_le]
      rw [hEt_split, D.embedVX_apply]; ring
    · rw [D.embedV_apply, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C,
        D.embedVX_apply, Polynomial.map_C, ← T.embedV_Q le_rfl]
      dsimp only [Et]; ring
  refine ⟨Zhc, Qhc, hρ_Zhc, hQ_eq, ?_⟩
  intro Ω _ ιK A hA_V φ hφ x hx σ hσ_K0 hσ_z hZhc_A
  let ψ := IsLocalRing.residue A
  let uA : ℕ → A :=
    fun i ↦ if hi : i ≤ T.t then ⟨((T.Z i).map ιK).eval x, hx i hi⟩ else 0
  have hZhc_split : (⟨((Zhc : K[X][X]).map ιK).eval x, hZhc_A⟩ : A) =
      (∑ n ∈ Finset.range Dt,
        ⟨ιK ((aV n).map (algebraMap V K)), hA_V (aV n)⟩ * monomProd T.e uA T.t n) +
      ⟨ιK ((Polynomial.C cV).map (algebraMap V K)), hA_V (Polynomial.C cV)⟩ *
        ⟨((T.Z T.t).map ιK).eval x, hx T.t le_rfl⟩ := by
    apply Subtype.ext; dsimp only [Zhc, Zhc_val, Z0]
    rw [Subring.coe_add, Subring.coe_mul, AddSubmonoidClass.coe_finsetSum,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum, Polynomial.eval_add,
      Polynomial.eval_mul, eval_finset_sum_eigen]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Subring.coe_mul, Polynomial.map_mul, D.embedVX_apply, Polynomial.map_C]
      change (Polynomial.C (ιK ((aV n).map (algebraMap V K))) *
          (monomProd T.e T.Z T.t n).map ιK).eval x = _
      rw [Polynomial.eval_mul, Polynomial.eval_C]; congr 1
      rw [monomProd_eq, monomProd_eq, Polynomial.map_prod, Polynomial.eval_prod,
        SubmonoidClass.coe_finsetProd]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ T.t := le_of_lt (Finset.mem_range.mp hi)
      simp [uA, hi_le, Polynomial.map_pow, Polynomial.eval_pow]
    · rw [D.embedVX_apply, Polynomial.map_C, Polynomial.eval_C]
  rw [hZhc_split, map_add, map_mul, ← hφ (Polynomial.C cV), Polynomial.map_C, hcV]
  congr 1
  have hmon_mem : ∀ n : ℕ, monomProd T.e T.z T.t n ∈ D.towerSubalg T.z T.t := fun n ↦ by
    rw [monomProd_eq]
    exact Subalgebra.prod_mem _ fun _ hi ↦
      pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _
  have hh_split : (⟨algebraMap κ[X] (RatFunc κ) h,
        D.towerSubalg_mem_towerField T.z T.t hh⟩ : D.towerField T.z T.t) =
      ∑ n ∈ Finset.range Dt, algebraMap D.K0 (D.towerField T.z T.t) (D.ι ((aV n).map D.res)) *
        ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z T.t n),
          D.towerSubalg_mem_towerField T.z T.t (hmon_mem n)⟩ := by
    apply Subtype.ext; dsimp only
    rw [ha, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun n _ ↦ by rw [haV n, map_mul]; rfl
  rw [hh_split, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_mul, hσ_K0, hφ (aV n), map_monomProd,
    residueTowerHom_monomProd T σ (fun i ↦ ψ (uA i)) (fun i hi ↦ by
      have hi_le : i ≤ T.t := le_of_lt hi
      simp only [uA, hi_le, ↓reduceDIte]; exact hσ_z i hi)]

/-! ### 3. Fiber Characteristic Polynomial via Slope Avoidance -/

/-- If `r ∈ Lbar` is a root of `(minpoly Kt ztRat).map (jA.comp τk)`, then for any
`θ₁ ∈ Kt` and `c ∈ κ`, `jA (τk θ₁) + jA (φ (D.ι (C c))) * r` is a root of
`(minpoly D.K0 (θ₁ + c * ztRat)).map (jA.comp φ)`. -/
private theorem eval_minpoly_combo_eq_zero {Lbar : Type*} [Field Lbar]
    (D : DvrPlaneRing V K κ)
    {Kt : IntermediateField D.K0 (RatFunc κ)} (ztRat : RatFunc κ)
    (hz_int : IsIntegral Kt ztRat) (θ₁ : Kt) (c : κ)
    (φ : D.K0 →+* Lbar) (τk : Kt →+* Lbar)
    (hτ_K0 : ∀ x : D.K0, τk (algebraMap D.K0 Kt x) = φ x)
    {r : Lbar} (hr_eval : (minpoly Kt ztRat).eval₂ τk r = 0) :
    ((minpoly D.K0
        ((θ₁ : RatFunc κ) + (D.ι (Polynomial.C c) : RatFunc κ) * ztRat)).map φ).eval
      (τk θ₁ + φ (D.ι (Polynomial.C c)) * r) = 0 := by
  let Mt := minpoly Kt ztRat
  let Enext : IntermediateField Kt (RatFunc κ) :=
    IntermediateField.adjoin Kt ({ztRat} : Set (RatFunc κ))
  let ztElt : Enext := ⟨ztRat, IntermediateField.subset_adjoin Kt _ rfl⟩
  have hzt_root : Mt.eval₂ (algebraMap Kt Enext) ztElt = 0 := by
    apply Subtype.ext
    have hval : ((Mt.eval₂ (algebraMap Kt Enext) ztElt : Enext) : RatFunc κ) =
        Polynomial.aeval ztRat Mt := by
      rw [Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ Mt (algebraMap Kt Enext) Enext.val.toRingHom ztElt
    rw [hval]; exact minpoly.aeval Kt ztRat
  let eAd : AdjoinRoot Mt →+* Enext := AdjoinRoot.lift (algebraMap Kt Enext) ztElt hzt_root
  have heAd_inj : Function.Injective eAd := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    have hp0 : Polynomial.aeval ztRat p = 0 := by
      have hmk : eAd (AdjoinRoot.mk Mt p) = p.eval₂ (algebraMap Kt Enext) ztElt :=
        AdjoinRoot.lift_mk hzt_root p
      have hcomp : Enext.val.toRingHom.comp (algebraMap Kt Enext) = algebraMap Kt (RatFunc κ) :=
        rfl
      have hval : Enext.val.toRingHom ztElt = ztRat := rfl
      rw [Polynomial.aeval_def, ← hcomp, ← hval,
        ← Polynomial.hom_eval₂ p (algebraMap Kt Enext) Enext.val.toRingHom ztElt, ← hmk, hx]
      rfl
    exact AdjoinRoot.mk_eq_zero.mpr (minpoly.dvd Kt ztRat hp0)
  have heAd_surj : Function.Surjective eAd := by
    intro y
    have hy : y.1 ∈
        (IntermediateField.adjoin Kt ({ztRat} : Set (RatFunc κ))).toSubalgebra := y.2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz_int.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, hp⟩ := hy
    change Polynomial.aeval ztRat p = y.1 at hp
    refine ⟨AdjoinRoot.mk Mt p, Subtype.ext ?_⟩
    have hmk : eAd (AdjoinRoot.mk Mt p) = p.eval₂ (algebraMap Kt Enext) ztElt :=
      AdjoinRoot.lift_mk hzt_root p
    rw [← hp, hmk, Polynomial.aeval_def]
    exact Polynomial.hom_eval₂ p (algebraMap Kt Enext) Enext.val.toRingHom ztElt
  let eEquiv : AdjoinRoot Mt ≃+* Enext := RingEquiv.ofBijective eAd ⟨heAd_inj, heAd_surj⟩
  let ρkr : Enext →+* Lbar := (AdjoinRoot.lift τk r hr_eval).comp eEquiv.symm.toRingHom
  have hρ_Kt : ∀ y : Kt, ρkr (algebraMap Kt Enext y) = τk y := fun y ↦ by
    have hof : eEquiv (AdjoinRoot.of Mt y) = algebraMap Kt Enext y := AdjoinRoot.lift_of hzt_root
    change AdjoinRoot.lift τk r hr_eval (eEquiv.symm (algebraMap Kt Enext y)) = _
    rw [← hof, eEquiv.symm_apply_apply, AdjoinRoot.lift_of]
  have hρ_zt : ρkr ztElt = r := by
    have hrt : eEquiv (AdjoinRoot.root Mt) = ztElt := AdjoinRoot.lift_root hzt_root
    change AdjoinRoot.lift τk r hr_eval (eEquiv.symm ztElt) = r
    rw [← hrt, eEquiv.symm_apply_apply, AdjoinRoot.lift_root]
  let γElt : Enext := algebraMap Kt Enext θ₁ +
    algebraMap Kt Enext (algebraMap D.K0 Kt (D.ι (Polynomial.C c))) * ztElt
  have hγ_val : (γElt : RatFunc κ) =
      (θ₁ : RatFunc κ) + (D.ι (Polynomial.C c) : RatFunc κ) * ztRat := rfl
  have hρ_γ : ρkr γElt = τk θ₁ + φ (D.ι (Polynomial.C c)) * r := by
    rw [map_add, map_mul, hρ_Kt, hρ_Kt, hρ_zt, hτ_K0]
  let Mc := minpoly D.K0 ((θ₁ : RatFunc κ) + (D.ι (Polynomial.C c) : RatFunc κ) * ztRat)
  have hMc0 : Mc.eval₂ ((algebraMap Kt Enext).comp (algebraMap D.K0 Kt)) γElt = 0 := by
    apply Subtype.ext
    have hval : ((Mc.eval₂ ((algebraMap Kt Enext).comp (algebraMap D.K0 Kt)) γElt :
          Enext) : RatFunc κ) = Polynomial.aeval (γElt : RatFunc κ) Mc := by
      rw [Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ Mc ((algebraMap Kt Enext).comp (algebraMap D.K0 Kt))
        Enext.val.toRingHom γElt
    rw [hval, hγ_val]; exact minpoly.aeval D.K0 _
  have hcomp_φ : ρkr.comp ((algebraMap Kt Enext).comp (algebraMap D.K0 Kt)) = φ := by
    ext x; simp only [RingHom.comp_apply, hρ_Kt, hτ_K0]
  rw [Polynomial.eval_map, ← hρ_γ, ← hcomp_φ,
    ← Polynomial.hom_eval₂ Mc ((algebraMap Kt Enext).comp (algebraMap D.K0 Kt)) ρkr γElt,
    hMc0, map_zero]

/-- **Slope-avoidance fiber characteristic polynomial lemma**: given `D_t` distinct embeddings
`τ k : K_t →+* L` separated by `θ ∈ C_t` (`rθ k = τ k θ₁`) and a grid `ν_grid k j ∈ L`
whose combined characteristic polynomial with `θ + c z_t` matches
`((minpoly K_0 (θ + c z_t)).map φ) ^ …` for every `c ∈ κ`, each fiber polynomial
`∏ j, (X - C (ν_grid k j))` equals `((minpoly K_t z_t).map (τ k)) ^ q` with
`(minpoly K_t z_t).natDegree * q = m_t`. -/
private theorem fiber_charpoly_eq_minpoly_pow {L : Type*} [Field L]
    (D : DvrPlaneRing V K κ) (T : DiskTower D) (z_t : κ[X])
    {θ : κ[X]} (hθ_mem : θ ∈ D.towerSubalg T.z T.t)
    (φ : D.K0 →+* L)
    (τ : Fin (towerDeg T.e T.t) → (D.towerField T.z T.t →+* L))
    (rθ : Fin (towerDeg T.e T.t) → L)
    (hrθ_inj : Function.Injective rθ)
    (hτ_K0 : ∀ k (c : D.K0), τ k (algebraMap D.K0 _ c) = φ c)
    (hτ_θ : ∀ k, τ k ⟨algebraMap κ[X] (RatFunc κ) θ,
      D.towerSubalg_mem_towerField T.z T.t hθ_mem⟩ = rθ k)
    (ν_grid : Fin (towerDeg T.e T.t) → Fin (D.f.natDegree / towerDeg T.e T.t) → L)
    (hfd_K0 : FiniteDimensional D.K0 (RatFunc κ))
    (hfin_K0 : Module.finrank D.K0 (RatFunc κ) = D.f.natDegree)
    (hfin_Kt : Module.finrank D.K0 (D.towerField T.z T.t) = towerDeg T.e T.t)
    (hfin_Kt_top : Module.finrank (D.towerField T.z T.t) (RatFunc κ) =
      D.f.natDegree / towerDeg T.e T.t)
    (hcombo_θ : ∀ c : κ,
      let a : RatFunc κ := algebraMap κ[X] (RatFunc κ) (θ + Polynomial.C c * z_t)
      let E : IntermediateField D.K0 (RatFunc κ) :=
        IntermediateField.adjoin D.K0 ({a} : Set (RatFunc κ))
      ∏ p : Fin (towerDeg T.e T.t) × Fin (D.f.natDegree / towerDeg T.e T.t),
          (Polynomial.X - Polynomial.C (rθ p.1 + φ (D.ι (Polynomial.C c)) * ν_grid p.1 p.2)) =
        ((minpoly D.K0 a).map φ) ^ (Module.finrank E (RatFunc κ))) :
    let Dt := towerDeg T.e T.t
    let mt := D.f.natDegree / Dt
    let Kt := D.towerField T.z T.t
    let ztRat : RatFunc κ := algebraMap κ[X] (RatFunc κ) z_t
    ∃ q : ℕ,
      0 < q ∧
      IsIntegral Kt ztRat ∧
      (minpoly Kt ztRat).natDegree * q = mt ∧
      ∀ k : Fin Dt,
        ∏ j : Fin mt, (Polynomial.X - Polynomial.C (ν_grid k j)) =
          ((minpoly Kt ztRat).map (τ k)) ^ q := by
  classical
  intro Dt mt Kt ztRat
  have hDt_pos : 0 < Dt := towerDeg_pos fun i hi ↦ T.he_pos hi
  have hDt_dvd : Dt ∣ D.f.natDegree := T.towerDeg_dvd_natDegree_f le_rfl
  have hDt_mul_mt : Dt * mt = D.f.natDegree := Nat.mul_div_cancel' hDt_dvd
  have hmt_pos : 0 < mt := by
    by_contra h0
    have hm0 : mt = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hDt_mul_mt
    exact Nat.ne_of_gt D.hf hDt_mul_mt.symm
  let θ₁ : Kt :=
    ⟨algebraMap κ[X] (RatFunc κ) θ, D.towerSubalg_mem_towerField T.z T.t hθ_mem⟩
  let Enext : IntermediateField Kt (RatFunc κ) :=
    IntermediateField.adjoin Kt ({ztRat} : Set (RatFunc κ))
  have hfd_Kt_top : FiniteDimensional Kt (RatFunc κ) :=
    @Module.Finite.of_restrictScalars_finite D.K0 Kt (RatFunc κ) _ _ _ _ _ _ _ hfd_K0
  have hz_int : IsIntegral Kt ztRat :=
    @Algebra.IsIntegral.isIntegral Kt (RatFunc κ) _ _ _
      (@Algebra.IsIntegral.of_finite Kt (RatFunc κ) _ _ _ hfd_Kt_top) ztRat
  let Mt : Kt[X] := minpoly Kt ztRat
  let enext : ℕ := Mt.natDegree
  let q : ℕ := Module.finrank Enext (RatFunc κ)
  have henext_pos : 0 < enext := minpoly.natDegree_pos hz_int
  have hfin_Enext : Module.finrank Kt Enext = enext := IntermediateField.adjoin.finrank hz_int
  have hmul_mt : enext * q = mt := by
    have h1 := Module.finrank_mul_finrank Kt Enext (RatFunc κ)
    rw [hfin_Enext] at h1; exact h1.trans hfin_Kt_top
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hmul_mt
    exact Nat.ne_of_gt hmt_pos hmul_mt.symm
  let Lbar := AlgebraicClosure L
  let jA : L →+* Lbar := algebraMap L Lbar
  have hcz_Kt : CharZero Kt := charZero_of_injective_algebraMap (algebraMap κ Kt).injective
  have hMt_sep : Mt.Separable :=
    @Irreducible.separable Kt _ hcz_Kt Mt (minpoly.irreducible hz_int)
  let Sk : Fin Dt → Finset Lbar := fun k ↦ (Mt.map (jA.comp (τ k))).roots.toFinset
  have hMt_k_nodup : ∀ k : Fin Dt, (Mt.map (jA.comp (τ k))).roots.Nodup :=
    fun k ↦ Polynomial.nodup_roots hMt_sep.map
  have hMt_k_monic : ∀ k : Fin Dt, (Mt.map (jA.comp (τ k))).Monic :=
    fun k ↦ (minpoly.monic hz_int).map _
  have hMt_k_splits : ∀ k : Fin Dt, (Mt.map (jA.comp (τ k))).Splits :=
    fun k ↦ IsAlgClosed.splits _
  have hSk_card : ∀ k : Fin Dt, (Sk k).card = enext := fun k ↦ by
    rw [Multiset.toFinset_card_of_nodup (hMt_k_nodup k),
      Polynomial.splits_iff_card_roots.mp (hMt_k_splits k), (minpoly.monic hz_int).natDegree_map]
  have hMt_k_prod : ∀ k : Fin Dt,
      Mt.map (jA.comp (τ k)) = ∏ r ∈ Sk k, (Polynomial.X - Polynomial.C r) := fun k ↦ by
    rw [(hMt_k_splits k).eq_prod_roots_of_monic (hMt_k_monic k)]
    have hval : (Sk k).val = (Mt.map (jA.comp (τ k))).roots :=
      Multiset.toFinset_val (Mt.map (jA.comp (τ k))).roots |>.trans
        (Multiset.dedup_eq_self.mpr (hMt_k_nodup k))
    rw [Finset.prod, hval]
  -- Choose `c : κ` avoiding all cross-fiber collisions
  let pairIdx := Fin Dt × Fin Dt × Lbar × Lbar
  let P1 : Finset pairIdx :=
    Finset.univ.biUnion fun k₁ : Fin Dt ↦
      (Finset.univ.erase k₁).biUnion fun k₂ : Fin Dt ↦
        (Sk k₁).biUnion fun r₁ ↦ (Sk k₂).image fun r₂ ↦ (k₁, k₂, r₁, r₂)
  let P2 : Finset pairIdx :=
    Finset.univ.biUnion fun k₁ : Fin Dt ↦
      (Finset.univ.erase k₁).biUnion fun k₂ : Fin Dt ↦
        Finset.univ.biUnion fun j₁ : Fin mt ↦
          (Sk k₂).image fun r₂ ↦ (k₁, k₂, jA (ν_grid k₁ j₁), r₂)
  let ι_κ : κ →+* Lbar := (jA.comp φ).comp (D.ι.comp Polynomial.C)
  have hP_ne : ∀ p ∈ P1 ∪ P2, jA (rθ p.1) ≠ jA (rθ p.2.1) := by
    intro p hp
    have hne : p.1 ≠ p.2.1 := by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · simp only [P1, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase, Finset.mem_image,
          true_and] at hp1
        rcases hp1 with ⟨k₁, k₂, hk, r₁, _, r₂, _, rfl⟩; exact hk.1.symm
      · simp only [P2, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase, Finset.mem_image,
          true_and] at hp2
        rcases hp2 with ⟨k₁, k₂, hk, j₁, r₂, _, rfl⟩; exact hk.1.symm
    exact fun h ↦ hne (hrθ_inj (jA.injective h))
  obtain ⟨c, hc_ne, hc_avoid⟩ := exists_scalar_avoiding_lines ι_κ (P1 ∪ P2)
    (fun p ↦ jA (rθ p.1)) (fun p ↦ jA (rθ p.2.1)) (fun p ↦ p.2.2.1)
    (fun p ↦ p.2.2.2) hP_ne
  have hcbar_ne : ι_κ c ≠ 0 :=
    fun h0 ↦ hc_ne (ι_κ.injective (h0.trans (map_zero ι_κ).symm))
  have havoid1 : ∀ k₁ k₂ : Fin Dt, k₁ ≠ k₂ → ∀ r₁ ∈ Sk k₁,
      ∀ r₂ ∈ Sk k₂, jA (rθ k₁) + ι_κ c * r₁ ≠ jA (rθ k₂) + ι_κ c * r₂ := by
    intro k₁ k₂ hk r₁ hr₁ r₂ hr₂
    have hmem : (k₁, k₂, r₁, r₂) ∈ P1 ∪ P2 := Finset.mem_union_left _ (by
      simp only [P1, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase, Finset.mem_image,
        true_and]
      exact ⟨k₁, k₂, ⟨hk.symm, trivial⟩, r₁, hr₁, r₂, hr₂, rfl⟩)
    exact hc_avoid _ hmem
  have havoid2 : ∀ k₁ k₂ : Fin Dt, k₁ ≠ k₂ → ∀ j₁ : Fin mt, ∀ r₂ ∈ Sk k₂,
      jA (rθ k₁) + ι_κ c * jA (ν_grid k₁ j₁) ≠ jA (rθ k₂) + ι_κ c * r₂ := by
    intro k₁ k₂ hk j₁ r₂ hr₂
    have hmem : (k₁, k₂, jA (ν_grid k₁ j₁), r₂) ∈ P1 ∪ P2 :=
      Finset.mem_union_right _ (by
        simp only [P2, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase, Finset.mem_image,
          true_and]
        exact ⟨k₁, k₂, ⟨hk.symm, trivial⟩, j₁, r₂, hr₂, rfl⟩)
    exact hc_avoid _ hmem
  -- Analyze `γ_c = θ₁ + c * z_t` and its minimal polynomial `Mc` over `D.K0`
  let γc : RatFunc κ := algebraMap κ[X] (RatFunc κ) (θ + Polynomial.C c * z_t)
  have hγc_eq : γc = (θ₁ : RatFunc κ) + (D.ι (Polynomial.C c) : RatFunc κ) * ztRat := by
    simp only [γc, θ₁, ztRat, map_add, map_mul, D.ι_val, Polynomial.C_comp]
  let Ec : IntermediateField D.K0 (RatFunc κ) :=
    IntermediateField.adjoin D.K0 ({γc} : Set (RatFunc κ))
  have hγc_int : IsIntegral D.K0 γc :=
    @Algebra.IsIntegral.isIntegral D.K0 (RatFunc κ) _ _ _
      (@Algebra.IsIntegral.of_finite D.K0 (RatFunc κ) _ _ _ hfd_K0) γc
  let Mc : (D.K0)[X] := minpoly D.K0 γc
  let Enext0 : IntermediateField D.K0 (RatFunc κ) := Enext.restrictScalars D.K0
  have hEc_le : Ec ≤ Enext0 := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
    change γc ∈ Enext
    rw [hγc_eq]
    exact add_mem (Enext.algebraMap_mem θ₁)
      (mul_mem (Enext.algebraMap_mem (algebraMap D.K0 Kt (D.ι (Polynomial.C c))))
        (IntermediateField.subset_adjoin Kt _ rfl))
  have hfin_Enext0 : Module.finrank D.K0 Enext0 = Dt * enext := by
    let eE : Enext ≃ₗ[D.K0] Enext0 :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [← eE.finrank_eq, ← Module.finrank_mul_finrank D.K0 Kt Enext, hfin_Kt, hfin_Enext]
  have : Module.Finite D.K0 Enext0 :=
    Module.finite_of_finrank_pos (by rw [hfin_Enext0]; exact Nat.mul_pos hDt_pos henext_pos)
  have hMc_deg_le : Mc.natDegree ≤ Dt * enext := by
    have h1 : Module.finrank D.K0 Ec = Mc.natDegree := IntermediateField.adjoin.finrank hγc_int
    let iE : Ec →ₗ[D.K0] Enext0 :=
      { toFun := fun x ↦ ⟨x.1, hEc_le x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h2 : Module.finrank D.K0 Ec ≤ Module.finrank D.K0 Enext0 :=
      LinearMap.finrank_le_finrank_of_injective (f := iE) fun _ _ h ↦
        Subtype.ext (congrArg (fun z : Enext0 ↦ (z : RatFunc κ)) h)
    rw [h1, hfin_Enext0] at h2
    exact h2
  -- Every `jA (rθ k) + ι_κ c * r` (`k : Fin Dt`, `r ∈ Sk k`) is a root of `Mc`
  have hMc_root : ∀ k : Fin Dt, ∀ r ∈ Sk k,
      (Mc.map (jA.comp φ)).eval (jA (rθ k) + ι_κ c * r) = 0 := by
    intro k r hr
    have hr_eval : Mt.eval₂ (jA.comp (τ k)) r = 0 := by
      have h0 : (Mt.map (jA.comp (τ k))).eval r = 0 :=
        (Polynomial.mem_roots (hMt_k_monic k).ne_zero).mp (Multiset.mem_toFinset.mp hr)
      rwa [Polynomial.eval_map] at h0
    have h0 := eval_minpoly_combo_eq_zero D ztRat hz_int θ₁ c (jA.comp φ) (jA.comp (τ k))
      (fun x ↦ congrArg jA (hτ_K0 k x)) hr_eval
    have hMc_eq : minpoly D.K0
        ((θ₁ : RatFunc κ) + (D.ι (Polynomial.C c) : RatFunc κ) * ztRat) = Mc := by
      dsimp only [Mc]; rw [hγc_eq]
    rw [hMc_eq] at h0
    have hpt : (jA.comp (τ k)) θ₁ + (jA.comp φ) (D.ι (Polynomial.C c)) * r =
        jA (rθ k) + ι_κ c * r := by
      simp only [RingHom.comp_apply, ι_κ]
      rw [hτ_θ k]
    rwa [hpt] at h0
  -- Count `Dt * enext` distinct roots of `Mc.map (jA.comp φ)` to identify it exactly
  let Scomb : Finset Lbar :=
    Finset.univ.biUnion fun k : Fin Dt ↦ (Sk k).image fun r ↦ jA (rθ k) + ι_κ c * r
  have hScomb_card : Scomb.card = Dt * enext := by
    rw [Finset.card_biUnion]
    · calc ∑ k : Fin Dt, ((Sk k).image fun r ↦ jA (rθ k) + ι_κ c * r).card
          = ∑ k : Fin Dt, (Sk k).card := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.card_image_of_injective (Sk k) ?_
            intro r₁ r₂ heq
            exact mul_left_cancel₀ hcbar_ne (add_left_cancel heq)
        _ = ∑ _ : Fin Dt, enext := Finset.sum_congr rfl fun k _ ↦ hSk_card k
        _ = Dt * enext := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨r₂, hr₂, heq⟩
      exact havoid1 k₁ k₂ hne r₁ hr₁ r₂ hr₂ heq.symm
  have hMc_monic : (Mc.map (jA.comp φ)).Monic := (minpoly.monic hγc_int).map _
  have hScomb_sub : Scomb.val ≤ (Mc.map (jA.comp φ)).roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ Scomb
    · rw [Multiset.count_eq_one_of_mem Scomb.nodup hx]
      simp only [Scomb, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and] at hx
      rcases hx with ⟨k, r, hr, rfl⟩
      exact Multiset.one_le_count_iff_mem.mpr
        ((Polynomial.mem_roots hMc_monic.ne_zero).mpr (hMc_root k r hr))
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hMc_roots_card_le : (Mc.map (jA.comp φ)).roots.card ≤ Dt * enext := by
    calc (Mc.map (jA.comp φ)).roots.card
        ≤ (Mc.map (jA.comp φ)).natDegree := Polynomial.card_roots' _
      _ = Mc.natDegree := (minpoly.monic hγc_int).natDegree_map (jA.comp φ)
      _ ≤ Dt * enext := hMc_deg_le
  have hMc_roots_eq : (Mc.map (jA.comp φ)).roots = Scomb.val :=
    (Multiset.eq_of_le_of_card_le hScomb_sub
      (by rw [← Finset.card_def, hScomb_card]; exact hMc_roots_card_le)).symm
  have hMc_deg_eq : Mc.natDegree = Dt * enext := by
    have hge : Dt * enext ≤ Mc.natDegree := by
      have h1 := Polynomial.card_roots' (Mc.map (jA.comp φ))
      rw [hMc_roots_eq, ← Finset.card_def, hScomb_card,
        (minpoly.monic hγc_int).natDegree_map (jA.comp φ)] at h1
      exact h1
    exact le_antisymm hMc_deg_le hge
  have hfin_Ec_top : Module.finrank Ec (RatFunc κ) = q := by
    have hmul := Module.finrank_mul_finrank D.K0 Ec (RatFunc κ)
    rw [IntermediateField.adjoin.finrank hγc_int, hMc_deg_eq, hfin_K0, ← hDt_mul_mt,
      ← hmul_mt, ← mul_assoc] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hDt_pos henext_pos) hmul
  -- Compare roots multisets of `hcombo_θ c` mapped to `Lbar`
  have hcombo_bar : ∏ p : Fin Dt × Fin mt,
        (Polynomial.X - Polynomial.C (jA (rθ p.1) + ι_κ c * jA (ν_grid p.1 p.2))) =
      (Mc.map (jA.comp φ)) ^ q := by
    have hc_eq := congrArg (Polynomial.map jA) (hcombo_θ c)
    rw [Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_map, hfin_Ec_top] at hc_eq
    rw [← hc_eq]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    rw [map_add, map_mul]
    simp only [ι_κ, RingHom.comp_apply]
  have hroots_bar : (Finset.univ : Finset (Fin Dt × Fin mt)).val.map
        (fun p ↦ jA (rθ p.1) + ι_κ c * jA (ν_grid p.1 p.2)) =
      q • Scomb.val := by
    have h1 := congrArg Polynomial.roots hcombo_bar
    have hne : (∏ p : Fin Dt × Fin mt,
        (Polynomial.X - Polynomial.C (jA (rθ p.1) + ι_κ c * jA (ν_grid p.1 p.2)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ _ hne, Polynomial.roots_pow, hMc_roots_eq] at h1
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h1
    exact h1
  -- Deduce fiberwise characteristic polynomial for each `k : Fin Dt`
  refine ⟨q, hq_pos, hz_int, hmul_mt, fun k ↦ ?_⟩
  apply Polynomial.map_injective jA jA.injective
  rw [Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_map, hMt_k_prod k]
  have hLHS_monic : (∏ j : Fin mt,
      ((Polynomial.X - Polynomial.C (ν_grid k j)).map jA)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Polynomial.monic_X_sub_C _
  have hRHS_monic : ((∏ r ∈ Sk k, (Polynomial.X - Polynomial.C r)) ^ q).Monic :=
    (Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r).pow q
  have hLHS_eq : ∏ j : Fin mt, ((Polynomial.X - Polynomial.C (ν_grid k j)).map jA) =
      ∏ j : Fin mt, (Polynomial.X - Polynomial.C (jA (ν_grid k j))) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hLHS_eq]
  have hLHS_roots : (∏ j : Fin mt, (Polynomial.X - Polynomial.C (jA (ν_grid k j)))).roots =
      (Finset.univ : Finset (Fin mt)).val.map (fun j ↦ jA (ν_grid k j)) :=
    roots_prod_X_sub_C_univ _
  have hRHS_roots : ((∏ r ∈ Sk k, (Polynomial.X - Polynomial.C r)) ^ q).roots =
      q • (Sk k).val := by
    rw [Polynomial.roots_pow, Polynomial.roots_prod_X_sub_C]
  have hroots_k : (Finset.univ : Finset (Fin mt)).val.map (fun j ↦ jA (ν_grid k j)) =
      q • (Sk k).val := by
    have hcnt_r : ∀ r ∈ Sk k, Multiset.count r
        ((Finset.univ : Finset (Fin mt)).val.map (fun j ↦ jA (ν_grid k j))) = q := by
      intro r hr
      let u : Lbar := jA (rθ k) + ι_κ c * r
      have hu_mem : u ∈ Scomb := by
        simp only [Scomb, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
        exact ⟨k, r, hr, rfl⟩
      have hcnt_u := congrArg (Multiset.count u) hroots_bar
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem Scomb.nodup hu_mem, mul_one] at hcnt_u
      rw [← hcnt_u, Multiset.count_map, Multiset.count_map]
      have hfilt : (Finset.univ : Finset (Fin Dt × Fin mt)).filter
          (fun p ↦ u = jA (rθ p.1) + ι_κ c * jA (ν_grid p.1 p.2)) =
          (Finset.univ.filter fun j : Fin mt ↦ r = jA (ν_grid k j)).map
            ⟨fun j ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨k₁, j₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro heq
          have hk₁ : k₁ = k := by
            by_contra hne
            exact havoid2 k₁ k hne j₁ r hr heq.symm
          subst hk₁
          refine ⟨j₁, ?_, rfl⟩
          exact mul_left_cancel₀ hcbar_ne (add_left_cancel heq)
        · rintro ⟨j, hj, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          dsimp only [u]; rw [hj]
      have hcard_eq : ((Finset.univ : Finset (Fin Dt × Fin mt)).val.filter
          (fun p ↦ u = jA (rθ p.1) + ι_κ c * jA (ν_grid p.1 p.2))).card =
          ((Finset.univ : Finset (Fin mt)).val.filter
            (fun j ↦ r = jA (ν_grid k j))).card := by
        change ((Finset.univ : Finset (Fin Dt × Fin mt)).filter
          (fun p ↦ u = jA (rθ p.1) + ι_κ c * jA (ν_grid p.1 p.2))).card =
          ((Finset.univ : Finset (Fin mt)).filter
            (fun j ↦ r = jA (ν_grid k j))).card
        rw [hfilt, Finset.card_map]
      exact hcard_eq.symm
    have hle : q • (Sk k).val ≤
        (Finset.univ : Finset (Fin mt)).val.map (fun j ↦ jA (ν_grid k j)) := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r ∈ Sk k
      · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem (Sk k).nodup hr, mul_one,
          hcnt_r r hr]
      · rw [Multiset.count_nsmul, Multiset.count_eq_zero.mpr hr, mul_zero]; exact Nat.zero_le _
    exact (Multiset.eq_of_le_of_card_le hle (by
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
        Multiset.card_nsmul, ← Finset.card_def, hSk_card k, mul_comm]
      exact le_of_eq hmul_mt.symm)).symm
  have hL_sp : (∏ j : Fin mt, (Polynomial.X - Polynomial.C (jA (ν_grid k j)))).Splits :=
    IsAlgClosed.splits _
  have hR_sp : ((∏ r ∈ Sk k, (Polynomial.X - Polynomial.C r)) ^ q).Splits :=
    IsAlgClosed.splits _
  rw [hL_sp.eq_prod_roots_of_monic (hLHS_eq ▸ hLHS_monic),
    hR_sp.eq_prod_roots_of_monic hRHS_monic, hLHS_roots, hRHS_roots, hroots_k]

/-! ### 4. Main Spectral Theorem: Eigenvalue Grouping & Fiber Characteristic Polynomial -/

/-- **Eigenvalue Grouping and Fiber Characteristic Polynomial Theorem**:
upper-triangularizing `Mlift` over `A` yields `d = D.f.natDegree` eigenvalues `lam : Fin d → Ω`
with `Z_j(lam i) ∈ A` (`j ≤ T.t`), grouped via `idx : Fin D_t × Fin m_t ≃ Fin d` according to
the `D_t` distinct residue embeddings `τ_k : K_t →+* ResidueField A`, such that on every fiber
`k : Fin D_t`,
`∏ j : Fin m_t, (X - C (ψ(Z_t(lam (idx (k, j)))))) = ((minpoly K_t z_t).map (τ k)) ^ q`
where `(minpoly K_t z_t).natDegree * q = m_t` and `0 < q`. -/
public theorem exists_eigenvalue_grouping_and_fiber_charpoly {Ω : Type*} [Field Ω]
    (D : DvrPlaneRing V K κ) (T : DiskTower D)
    {z_t : κ[X]} (hρZt : D.ρ ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩ = Polynomial.C z_t)
    (Mlift : Matrix (Fin D.f.natDegree) (Fin D.f.natDegree) V[X])
    (hMlift : ∀ (Z : D.A) (Q : V[X][X]) (R : ℕ), R < towerExp T.e T.r T.t + 1 →
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ R))) * (Z : K[X][X]) = D.embedV Q →
      ∃ N : Matrix (Fin D.f.natDegree) (Fin D.f.natDegree) V[X],
        Polynomial.aeval Mlift Q = Polynomial.C (D.π ^ R) • N ∧
        ∀ j : Fin D.f.natDegree,
          (D.ρ Z).eval 0 * Polynomial.X ^ j.1 =
            polyBasisEval D.f (fun i ↦ (N i j).map D.res))
    (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hA_lt : ∀ p : V[X],
      A.valuation (ιK (p.map (algebraMap V K))) < 1 ↔ Polynomial.C D.π ∣ p)
    (hπ_ne : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ≠ 0)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    (hM_split : (Mlift.map (ιK.comp (Polynomial.mapRingHom (algebraMap V K)))).charpoly.Splits) :
    let ιV : V[X] →+* Ω := ιK.comp (Polynomial.mapRingHom (algebraMap V K))
    let d := D.f.natDegree
    let Dt := towerDeg T.e T.t
    let mt := d / Dt
    let Kt := D.towerField T.z T.t
    let ztRat : RatFunc κ := algebraMap κ[X] (RatFunc κ) z_t
    ∃ (φ : D.K0 →+* IsLocalRing.ResidueField A)
      (lam : Fin d → Ω)
      (hlam_mem : ∀ i : Fin d, ∀ j ≤ T.t, ((T.Z j).map ιK).eval (lam i) ∈ A)
      (idx : Fin Dt × Fin mt ≃ Fin d)
      (τ : Fin Dt → (Kt →+* IsLocalRing.ResidueField A))
      (q : ℕ),
      (∀ p : V[X], φ (D.ι (p.map D.res)) =
        IsLocalRing.residue A ⟨ιV p, hA_V p⟩) ∧
      (Mlift.map ιV).charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i)) ∧
      Function.Injective τ ∧
      (∀ k (c : D.K0), τ k (algebraMap D.K0 Kt c) = φ c) ∧
      (∀ σ : Kt →+* IsLocalRing.ResidueField A,
        (∀ c : D.K0, σ (algebraMap D.K0 Kt c) = φ c) → ∃ k : Fin Dt, σ = τ k) ∧
      (∀ k j i (hi : i < T.t),
        τ k ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
          IsLocalRing.residue A
            ⟨((T.Z i).map ιK).eval (lam (idx (k, j))),
              hlam_mem (idx (k, j)) i (le_of_lt hi)⟩) ∧
      0 < q ∧
      IsIntegral Kt ztRat ∧
      (minpoly Kt ztRat).natDegree * q = mt ∧
      ∀ k : Fin Dt,
        ∏ j : Fin mt,
            (Polynomial.X - Polynomial.C (IsLocalRing.residue A
              ⟨((T.Z T.t).map ιK).eval (lam (idx (k, j))),
                hlam_mem (idx (k, j)) T.t le_rfl⟩)) =
          ((minpoly Kt ztRat).map (τ k)) ^ q := by
  classical
  intro ιV d Dt mt Kt ztRat
  let ψ := IsLocalRing.residue A
  let Et := towerExp T.e T.r T.t
  have hDt_pos : 0 < Dt := towerDeg_pos fun i hi ↦ T.he_pos hi
  have hDt_dvd : Dt ∣ d := T.towerDeg_dvd_natDegree_f le_rfl
  have hDt_mul_mt : Dt * mt = d := Nat.mul_div_cancel' hDt_dvd
  have hd_pos : 0 < d := D.hf
  have hmt_pos : 0 < mt := by
    by_contra h0
    have hm0 : mt = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hDt_mul_mt
    exact Nat.ne_of_gt hd_pos hDt_mul_mt.symm
  obtain ⟨φ, hφ⟩ := exists_baseResidueHom D ιK A hA_V hA_lt
  obtain ⟨hfd_K0_raw, hfin_K0_raw, hchar_K0⟩ := charpoly_multMatrix_field D.f hd_pos
  have hfd_K0 : FiniteDimensional D.K0 (RatFunc κ) := hfd_K0_raw
  have hfin_K0 : Module.finrank D.K0 (RatFunc κ) = d := hfin_K0_raw
  -- Step 1: Upper-triangularize `Mlift` over `A`
  let ιVA : V[X] →+* A :=
    { toFun := fun p ↦ ⟨ιV p, hA_V p⟩
      map_one' := Subtype.ext (map_one ιV)
      map_mul' := fun p q ↦ Subtype.ext (map_mul ιV p q)
      map_zero' := Subtype.ext (map_zero ιV)
      map_add' := fun p q ↦ Subtype.ext (map_add ιV p q) }
  let MA : Matrix (Fin d) (Fin d) A := Mlift.map ιVA
  have hMA_map : MA.map A.subtype = Mlift.map ιV := by
    ext i j; rfl
  obtain ⟨U, hTM⟩ :=
    exists_units_conj_isUpperTriangular_of_splits A MA (hMA_map.symm ▸ hM_split)
  let TM : Matrix (Fin d) (Fin d) A := U.inv * MA * U.val
  let lamA : Fin d → A := fun i ↦ TM i i
  let lam : Fin d → Ω := fun i ↦ (lamA i : Ω)
  have hM_char : (Mlift.map ιV).charpoly =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i)) := by
    have hTM_char : TM.charpoly = MA.charpoly := by
      dsimp only [TM]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, U.val_inv, Matrix.one_mul]
    rw [← hMA_map, Matrix.charpoly_map MA A.subtype, ← hTM_char,
      charpoly_eq_prod_sub_C_of_isUpperTriangular hTM, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  -- Step 2: Master characteristic polynomial identity for `Z ∈ D.A` with `π^R Z = Q`
  have hπ_eq : ιV (Polynomial.C D.π) = ιK (Polynomial.C (algebraMap V K D.π)) := by
    simp [ιV]
  have hπ_ne0 : ιV (Polynomial.C D.π) ≠ 0 := fun h0 ↦
    hπ_ne (by rw [← hπ_eq, h0, map_zero])
  have hmaster : ∀ (Z : D.A) (Q : V[X][X]) (R : ℕ) (h : κ[X]), R ≤ Et →
      D.ρ Z = Polynomial.C h →
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ R))) * (Z : K[X][X]) = D.embedV Q →
      ∃ (hZ_mem : ∀ i : Fin d, ((Z : K[X][X]).map ιK).eval (lam i) ∈ A),
        let a : RatFunc κ := algebraMap κ[X] (RatFunc κ) h
        let E : IntermediateField D.K0 (RatFunc κ) :=
          IntermediateField.adjoin D.K0 ({a} : Set (RatFunc κ))
        ∏ i : Fin d, (Polynomial.X - Polynomial.C
            (ψ ⟨((Z : K[X][X]).map ιK).eval (lam i), hZ_mem i⟩)) =
          ((minpoly D.K0 a).map φ) ^ (Module.finrank E (RatFunc κ)) := by
    intro Z Q R h hR hρZ hZQ
    obtain ⟨N, hN_aeval, hN_mult⟩ := hMlift Z Q R (Nat.lt_succ_of_le hR) hZQ
    let NA : Matrix (Fin d) (Fin d) A := N.map ιVA
    let TN : Matrix (Fin d) (Fin d) A := U.inv * NA * U.val
    have haeval_MA : Polynomial.aeval MA (Q.map ιVA) = ιVA (Polynomial.C (D.π ^ R)) • NA := by
      have hmap := map_aeval_matrix ιVA Mlift Q
      rw [hN_aeval] at hmap
      rw [← hmap]; ext i j; simp [NA, Matrix.map_apply]
    have haeval_TM : Polynomial.aeval TM (Q.map ιVA) = ιVA (Polynomial.C (D.π ^ R)) • TN := by
      dsimp only [TM, TN]
      rw [aeval_conj_units U MA (Q.map ιVA), haeval_MA, Matrix.mul_smul, Matrix.smul_mul]
    have hπR_A_ne : ιVA (Polynomial.C (D.π ^ R)) ≠ 0 := fun h0 ↦ by
      have h1 : (ιVA (Polynomial.C (D.π ^ R)) : Ω) = 0 := congrArg Subtype.val h0
      have h2 : ιV (Polynomial.C D.π) ^ R = 0 := by
        simpa [ιVA, map_pow] using h1
      exact pow_ne_zero R hπ_ne0 h2
    obtain ⟨hQT_ut, hQT_diag⟩ := isUpperTriangular_aeval_and_diag hTM (Q.map ιVA)
    have hTN_ut : TN.IsUpperTriangular := by
      intro i j hij
      have h0 : (ιVA (Polynomial.C (D.π ^ R)) • TN) i j = 0 := by
        rw [← haeval_TM]; exact hQT_ut hij
      rw [Matrix.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hπR_A_ne
    have hdiag_eq : ∀ i : Fin d, ((Z : K[X][X]).map ιK).eval (lam i) = (TN i i : Ω) := by
      intro i
      have h1 : ((ιVA (Polynomial.C (D.π ^ R)) • TN) i i : Ω) =
          (((Q.map ιVA).eval (lamA i) : A) : Ω) := by
        rw [← haeval_TM, hQT_diag i]
      have h2 : (((Q.map ιVA).eval (lamA i) : A) : Ω) = (Q.map ιV).eval (lam i) := by
        change A.subtype ((Q.map ιVA).eval (lamA i)) = (Q.map ιV).eval (A.subtype (lamA i))
        rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.eval_map]
        rfl
      have h3 : (Q.map ιV).eval (lam i) =
          ιV (Polynomial.C D.π) ^ R * ((Z : K[X][X]).map ιK).eval (lam i) := by
        have hm := congrArg (fun P : K[X][X] ↦ (P.map ιK).eval (lam i)) hZQ
        simp only [D.embedV_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
          Polynomial.eval_mul, Polynomial.eval_C] at hm
        rw [← hm]; congr 1
        rw [hπ_eq, map_pow, map_pow, map_pow]
      have h4 : ((ιVA (Polynomial.C (D.π ^ R)) • TN) i i : Ω) =
          ιV (Polynomial.C D.π) ^ R * (TN i i : Ω) := by
        rw [Matrix.smul_apply, smul_eq_mul, Subring.coe_mul]
        congr 1
        change ιV (Polynomial.C (D.π ^ R)) = ιV (Polynomial.C D.π) ^ R
        rw [map_pow, map_pow]
      rw [h4, h2, h3] at h1
      exact (mul_left_cancel₀ (pow_ne_zero R hπ_ne0) h1).symm
    have hZ_mem : ∀ i : Fin d, ((Z : K[X][X]).map ιK).eval (lam i) ∈ A := fun i ↦ by
      rw [hdiag_eq i]; exact (TN i i).2
    refine ⟨hZ_mem, ?_⟩
    have hTN_char : TN.charpoly = NA.charpoly := by
      dsimp only [TN]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, U.val_inv, Matrix.one_mul]
    have hchar_A : NA.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (TN i i)) := by
      rw [← hTN_char, charpoly_eq_prod_sub_C_of_isUpperTriangular hTN_ut]
    have hchar_ψ := congrArg (Polynomial.map ψ) hchar_A
    rw [Polynomial.map_prod] at hchar_ψ
    have hRHS : ∏ i : Fin d, (Polynomial.X - Polynomial.C
          (ψ ⟨((Z : K[X][X]).map ιK).eval (lam i), hZ_mem i⟩)) =
        (NA.charpoly).map ψ := by
      rw [hchar_ψ]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        show (⟨((Z : K[X][X]).map ιK).eval (lam i), hZ_mem i⟩ : A) = TN i i from
          Subtype.ext (hdiag_eq i)]
    rw [hRHS, ← Matrix.charpoly_map NA ψ]
    let N₀ : Matrix (Fin d) (Fin d) κ[X] := N.map (Polynomial.mapRingHom D.res)
    have hNA_ψ : NA.map ψ = N₀.map (φ.comp D.ι) := by
      ext i j
      simp only [NA, N₀, Matrix.map_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom]
      exact (hφ (N i j)).symm
    have hN₀_mult : ∀ j : Fin d,
        h * Polynomial.X ^ j.1 = polyBasisEval D.f (fun i ↦ N₀ i j) := by
      intro j
      have hj := hN_mult j
      rwa [hρZ, Polynomial.eval_C] at hj
    have hchar_f : (N₀.charpoly).map D.ι =
        (minpoly D.K0 (algebraMap κ[X] (RatFunc κ) h)) ^
          (Module.finrank (IntermediateField.adjoin D.K0
            ({algebraMap κ[X] (RatFunc κ) h} : Set (RatFunc κ))) (RatFunc κ)) := by
      have hraw := hchar_K0 h N₀ hN₀_mult
      have hhom_eq : (D.ι : κ[X] →+* D.K0) =
          { toFun := fun p ↦ ⟨algebraMap κ[X] (RatFunc κ) (p.comp D.f), (D.ι p).2⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun p q ↦ Subtype.ext (by simp [Polynomial.mul_comp])
            map_zero' := Subtype.ext (by simp)
            map_add' := fun p q ↦ Subtype.ext (by simp [Polynomial.add_comp]) } :=
        RingHom.ext fun _ ↦ Subtype.ext rfl
      rw [hhom_eq]; exact hraw
    rw [hNA_ψ, Matrix.charpoly_map N₀ (φ.comp D.ι), ← Polynomial.map_map]
    change ((N₀.charpoly).map D.ι).map φ = _
    rw [hchar_f, Polynomial.map_pow]
  -- Step 3: All `Z_j(lam i) ∈ A` (`j ≤ T.t`) and tower embeddings `σ_i : Kt →+* κ_Ω`
  obtain ⟨hZt_mem, _⟩ := hmaster ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩ (T.Q T.t) Et z_t le_rfl
    hρZt (T.embedV_Q le_rfl)
  have hlam_mem : ∀ i : Fin d, ∀ j ≤ T.t, ((T.Z j).map ιK).eval (lam i) ∈ A := fun i ↦
    evalZ_mem_of_evalZt_mem T ιK A hA_V hπ_lt (hZt_mem i)
  let σ : Fin d → (Kt →+* IsLocalRing.ResidueField A) := fun i ↦
    Classical.choose (exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ (hlam_mem i) T.t le_rfl)
  have hσ_K0 : ∀ i (c : D.K0), σ i (algebraMap D.K0 Kt c) = φ c := fun i ↦
    (Classical.choose_spec
      (exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ (hlam_mem i) T.t le_rfl)).1
  have hσ_z : ∀ i j (hj : j < T.t),
      σ i ⟨algebraMap κ[X] (RatFunc κ) (T.z j), D.mem_towerField_of_lt T.z hj⟩ =
        ψ ⟨((T.Z j).map ιK).eval (lam i), hlam_mem i j (le_of_lt hj)⟩ := fun i ↦
    (Classical.choose_spec
      (exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ (hlam_mem i) T.t le_rfl)).2
  let ν : Fin d → IsLocalRing.ResidueField A := fun i ↦
    ψ ⟨((T.Z T.t).map ιK).eval (lam i), hlam_mem i T.t le_rfl⟩
  -- Combo charpoly corollary: for any `h ∈ C_t` and `c ∈ κ`
  have hcombo : ∀ (h : κ[X]) (hh : h ∈ D.towerSubalg T.z T.t) (c : κ),
      let a : RatFunc κ := algebraMap κ[X] (RatFunc κ) (h + Polynomial.C c * z_t)
      let E : IntermediateField D.K0 (RatFunc κ) :=
        IntermediateField.adjoin D.K0 ({a} : Set (RatFunc κ))
      ∏ i : Fin d, (Polynomial.X - Polynomial.C
          (σ i ⟨algebraMap κ[X] (RatFunc κ) h, D.towerSubalg_mem_towerField T.z T.t hh⟩ +
            φ (D.ι (Polynomial.C c)) * ν i)) =
        ((minpoly D.K0 a).map φ) ^ (Module.finrank E (RatFunc κ)) := by
    intro h hh c a E
    obtain ⟨Zhc, Qhc, hρhc, hQhc, heval_hc⟩ := exists_tower_combo_lift D T hρZt hh c
    obtain ⟨hZhc_mem, hchar_hc⟩ :=
      hmaster Zhc Qhc Et (h + Polynomial.C c * z_t) le_rfl hρhc hQhc
    dsimp only at hchar_hc
    rw [← hchar_hc]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [heval_hc ιK A hA_V φ hφ (hlam_mem i) (σ i) (hσ_K0 i) (hσ_z i) (hZhc_mem i)]
  -- Step 4: Primitive element `θ ∈ C_t` ⇒ grouping `idx : Fin Dt × Fin mt ≃ Fin d`
  obtain ⟨θ, hθ_mem, hθ_prim⟩ := exists_primitive_in_towerSubalg D T
  let θ₁ : Kt :=
    ⟨algebraMap κ[X] (RatFunc κ) θ, D.towerSubalg_mem_towerField T.z T.t hθ_mem⟩
  let Mθ : (D.K0)[X] := minpoly D.K0 (θ₁ : RatFunc κ)
  obtain ⟨bt, _⟩ := T.towerField_basis T.t le_rfl
  have hfd_Kt : FiniteDimensional D.K0 Kt := Module.Finite.of_basis bt
  have hfin_Kt : Module.finrank D.K0 Kt = Dt := by
    rw [Module.finrank_eq_card_basis bt, Fintype.card_fin]
  have hfin_Kt_top : Module.finrank Kt (RatFunc κ) = mt := by
    have hmul := Module.finrank_mul_finrank D.K0 Kt (RatFunc κ)
    rw [hfin_Kt, hfin_K0, ← hDt_mul_mt] at hmul
    exact Nat.eq_of_mul_eq_mul_left hDt_pos hmul
  have hθ_int_Kt : IsIntegral D.K0 θ₁ :=
    @Algebra.IsIntegral.isIntegral D.K0 Kt _ _ _
      (@Algebra.IsIntegral.of_finite D.K0 Kt _ _ _ hfd_Kt) θ₁
  have hθ_int : IsIntegral D.K0 (θ₁ : RatFunc κ) :=
    @Algebra.IsIntegral.isIntegral D.K0 (RatFunc κ) _ _ _
      (@Algebra.IsIntegral.of_finite D.K0 (RatFunc κ) _ _ _ hfd_K0) (θ₁ : RatFunc κ)
  have hEθ_eq :
      IntermediateField.adjoin D.K0 ({(θ₁ : RatFunc κ)} : Set (RatFunc κ)) = Kt := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact θ₁.2
    · intro y hy
      have hy' : (⟨y, hy⟩ : Kt) ∈
          (IntermediateField.adjoin D.K0 ({θ₁} : Set Kt)).toSubalgebra := by
        rw [hθ_prim]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_int_Kt.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at hy'
      obtain ⟨p, hp⟩ := hy'
      have hy_eq : y = Polynomial.aeval (θ₁ : RatFunc κ) p := by
        change Polynomial.aeval θ₁ p = ⟨y, hy⟩ at hp
        have h1 : ((Polynomial.aeval θ₁ p : Kt) : RatFunc κ) = y := congrArg Subtype.val hp
        rw [← h1, Polynomial.aeval_def, Polynomial.aeval_def]
        exact Polynomial.hom_eval₂ p (algebraMap D.K0 Kt) Kt.val.toRingHom θ₁
      rw [hy_eq]
      change Polynomial.aeval (θ₁ : RatFunc κ) p ∈
        (IntermediateField.adjoin D.K0 ({(θ₁ : RatFunc κ)} : Set (RatFunc κ))).toSubalgebra
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_int.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p, rfl⟩
  have hMθ_deg : Mθ.natDegree = Dt := by
    have h1 := IntermediateField.adjoin.finrank hθ_int
    rw [hEθ_eq, hfin_Kt] at h1; exact h1.symm
  have hMθ_char :
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (σ i θ₁)) = (Mθ.map φ) ^ mt := by
    have hc0 := hcombo θ hθ_mem 0
    dsimp only at hc0
    have h0 : θ + Polynomial.C (0 : κ) * z_t = θ := by simp
    rw [h0] at hc0
    simp only [map_zero, zero_mul, add_zero] at hc0
    have hfin_E : Module.finrank
        (IntermediateField.adjoin D.K0 ({(θ₁ : RatFunc κ)} : Set (RatFunc κ)))
        (RatFunc κ) = mt := by
      rw [hEθ_eq]; exact hfin_Kt_top
    change ∏ i : Fin d, (Polynomial.X - Polynomial.C (σ i θ₁)) =
      (Mθ.map φ) ^ Module.finrank
        (IntermediateField.adjoin D.K0 ({(θ₁ : RatFunc κ)} : Set (RatFunc κ)))
        (RatFunc κ) at hc0
    rwa [hfin_E] at hc0
  have hMθ_monic : (Mθ.map φ).Monic := (minpoly.monic hθ_int).map φ
  have hMθ_pow_splits : ((Mθ.map φ) ^ mt).Splits := by
    rw [← hMθ_char]
    exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (σ i θ₁)
  have hMθ_splits : (Mθ.map φ).Splits :=
    hMθ_pow_splits.of_dvd (pow_ne_zero mt hMθ_monic.ne_zero)
      (dvd_pow_self _ (Nat.ne_of_gt hmt_pos))
  have hcz_K0 : CharZero D.K0 := charZero_of_injective_algebraMap (algebraMap κ D.K0).injective
  have hMθ_sep : (Mθ.map φ).Separable :=
    (@Irreducible.separable D.K0 _ hcz_K0 Mθ (minpoly.irreducible hθ_int)).map
  have hMθ_nodup : (Mθ.map φ).roots.Nodup := Polynomial.nodup_roots hMθ_sep
  have hMθ_card : (Mθ.map φ).roots.card = Dt := by
    rw [Polynomial.splits_iff_card_roots.mp hMθ_splits, (minpoly.monic hθ_int).natDegree_map,
      hMθ_deg]
  let Sθ : Finset (IsLocalRing.ResidueField A) := (Mθ.map φ).roots.toFinset
  have hSθ_card : Sθ.card = Dt := by
    rw [Multiset.toFinset_card_of_nodup hMθ_nodup, hMθ_card]
  let eθ : Fin Dt ≃ Sθ := (Fintype.equivFinOfCardEq (by simp [hSθ_card])).symm
  let rθ : Fin Dt → IsLocalRing.ResidueField A := fun k ↦ (eθ k).1
  have hrθ_inj : Function.Injective rθ := fun k₁ k₂ h ↦ eθ.injective (Subtype.ext h)
  have hrθ_mem : ∀ k : Fin Dt, rθ k ∈ (Mθ.map φ).roots :=
    fun k ↦ Multiset.mem_toFinset.mp (eθ k).2
  have hroots_eq : (Finset.univ : Finset (Fin d)).val.map (fun i ↦ σ i θ₁) =
      mt • (Mθ.map φ).roots := by
    have h1 := congrArg Polynomial.roots hMθ_char
    rw [roots_prod_X_sub_C_univ, Polynomial.roots_pow] at h1
    exact h1
  have hfib_card : ∀ k : Fin Dt,
      (Finset.univ.filter fun i : Fin d ↦ σ i θ₁ = rθ k).card = mt := by
    intro k
    have hcnt := congrArg (Multiset.count (rθ k)) hroots_eq
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem hMθ_nodup (hrθ_mem k), mul_one] at hcnt
    rw [← hcnt, Multiset.count_map]
    have hfilt_eq : (Finset.univ.filter fun i : Fin d ↦ σ i θ₁ = rθ k) =
        (Finset.univ.filter fun i : Fin d ↦ rθ k = σ i θ₁) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    rw [hfilt_eq, ← Finset.card_val]; rfl
  have hmem_Sθ : ∀ i : Fin d, ∃ k : Fin Dt, σ i θ₁ = rθ k := by
    intro i
    have hi_mem : σ i θ₁ ∈ mt • (Mθ.map φ).roots := by
      rw [← hroots_eq]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hi_root : σ i θ₁ ∈ (Mθ.map φ).roots := (Multiset.mem_nsmul.mp hi_mem).2
    refine ⟨eθ.symm ⟨σ i θ₁, Multiset.mem_toFinset.mpr hi_root⟩, ?_⟩
    simp [rθ]
  let fibEquiv : ∀ k : Fin Dt, Fin mt ≃ {i : Fin d // σ i θ₁ = rθ k} := fun k ↦
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype, hfib_card k])).symm
  let idxFn : Fin Dt × Fin mt → Fin d := fun p ↦ (fibEquiv p.1 p.2).1
  have hidx_val : ∀ k j, σ (idxFn (k, j)) θ₁ = rθ k := fun k j ↦ (fibEquiv k j).2
  have hidx_inj : Function.Injective idxFn := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
    have hk : k₁ = k₂ := hrθ_inj (by rw [← hidx_val k₁ j₁, h, hidx_val k₂ j₂])
    subst hk
    have hj : j₁ = j₂ := (fibEquiv k₁).injective (Subtype.ext h)
    subst hj; rfl
  let idx : Fin Dt × Fin mt ≃ Fin d := Equiv.ofBijective idxFn
    ((Fintype.bijective_iff_injective_and_card idxFn).mpr
      ⟨hidx_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        hDt_mul_mt]⟩)
  let τ : Fin Dt → (Kt →+* IsLocalRing.ResidueField A) :=
    fun k ↦ σ (idx (k, ⟨0, hmt_pos⟩))
  have hτ_K0 : ∀ k (c : D.K0), τ k (algebraMap D.K0 Kt c) = φ c := fun k ↦ hσ_K0 _
  have hτ_θ : ∀ k : Fin Dt, τ k θ₁ = rθ k := fun k ↦ hidx_val k ⟨0, hmt_pos⟩
  have hτ_inj : Function.Injective τ := fun k₁ k₂ h ↦
    hrθ_inj (by rw [← hτ_θ k₁, ← hτ_θ k₂, h])
  have hσ_eq_τ : ∀ k j, σ (idx (k, j)) = τ k := fun k j ↦
    eq_of_primitive_eq hθ_prim (fun c ↦ (hσ_K0 _ c).trans (hτ_K0 k c).symm)
      ((hidx_val k j).trans (hτ_θ k).symm)
  have hτ_surj : ∀ σ' : Kt →+* IsLocalRing.ResidueField A,
      (∀ c : D.K0, σ' (algebraMap D.K0 Kt c) = φ c) → ∃ k : Fin Dt, σ' = τ k := by
    intro σ' hσ'K0
    have hroot : (Mθ.map φ).eval (σ' θ₁) = 0 := by
      rw [Polynomial.eval_map]
      have hcomp : σ'.comp (algebraMap D.K0 Kt) = φ := RingHom.ext hσ'K0
      rw [← hcomp, ← Polynomial.hom_eval₂ Mθ (algebraMap D.K0 Kt) σ' θ₁]
      have hM0 : Mθ.eval₂ (algebraMap D.K0 Kt) θ₁ = 0 := by
        apply Subtype.ext
        have hval : ((Mθ.eval₂ (algebraMap D.K0 Kt) θ₁ : Kt) : RatFunc κ) =
            Polynomial.aeval (θ₁ : RatFunc κ) Mθ := by
          rw [Polynomial.aeval_def]
          exact Polynomial.hom_eval₂ Mθ (algebraMap D.K0 Kt) Kt.val.toRingHom θ₁
        rw [hval]; exact minpoly.aeval D.K0 (θ₁ : RatFunc κ)
      rw [hM0, map_zero]
    have hmem : σ' θ₁ ∈ (Mθ.map φ).roots :=
      (Polynomial.mem_roots hMθ_monic.ne_zero).mpr hroot
    let k := eθ.symm ⟨σ' θ₁, Multiset.mem_toFinset.mpr hmem⟩
    refine ⟨k, eq_of_primitive_eq hθ_prim (fun c ↦ (hσ'K0 c).trans (hτ_K0 k c).symm) ?_⟩
    rw [hτ_θ k]
    change σ' θ₁ = (eθ (eθ.symm ⟨σ' θ₁, Multiset.mem_toFinset.mpr hmem⟩)).1
    simp
  -- Step 5: Apply `fiber_charpoly_eq_minpoly_pow`
  obtain ⟨q, hq_pos, hz_int, hmul_mt, hfiber⟩ :=
    fiber_charpoly_eq_minpoly_pow D T z_t hθ_mem φ τ rθ hrθ_inj hτ_K0 hτ_θ
      (fun k j ↦ ν (idx (k, j))) hfd_K0 hfin_K0 hfin_Kt hfin_Kt_top (fun c ↦ by
        have hc := hcombo θ hθ_mem c
        dsimp only at hc ⊢
        rw [← hc, ← Equiv.prod_comp idx]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [hσ_eq_τ p.1 p.2, hτ_θ p.1])
  refine ⟨φ, lam, hlam_mem, idx, τ, q, hφ, hM_char, hτ_inj, hτ_K0, hτ_surj,
    fun k j i hi ↦ ?_, hq_pos, hz_int, hmul_mt, hfiber⟩
  rw [← hσ_eq_τ k j, hσ_z (idx (k, j)) i hi]

end DvrTower

end Polynomial.PlaneFibration
