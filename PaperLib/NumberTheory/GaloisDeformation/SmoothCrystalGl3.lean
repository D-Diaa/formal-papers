module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases

/-!
# Smoothness and Power-Series Structure of Framed Short-Weight Crystalline Lifting Rings

Following L. Clozel, M. Harris, and R. Taylor (2008), Section 2.4.1 (Lemmas 2.4.1--2.4.3), and
J.-M. Fontaine and G. Laffaille (1982), Theorem 6.1, this module establishes the deformation
complex (`upperBorel3`, `strictLower3`, `flDifferential`, `flExtTwo_vanishing`,
`eulerChar_flComplex`, `exists_sqZero_fl_frob_lift`), the universal framed tangent rank `9 + 3*f_v`
(`framedFlCoboundary_injective`, `framedFlTangentEquiv`, `framedFlTangentCoordEquiv`,
`finrank_framedFlTangent`, `exact_fourTerm_left`, `exact_fourTerm_right`,
`framedFlTangent_fourTerm_dim`), the formal power-series lifting ring (`flVarIndexEquiv`,
`flLinearJetEquiv`, `flArtinianEval_surjective_lift`, `eq_of_ker_sq_flAugIdeal`,
`isDomain_flPowerSeries`, `nilradical_flPowerSeries_eq_bot`, `minimalPrimes_flPowerSeries`,
`flVar_regular_mod_prior`, `local_taylorWiles_dim`, `global_taylorWiles_sum_dim`), and ground
realizations with sharpness counterexamples (`sharpness_unframed_dim_jumps`,
`sharpness_colliding_weights_drop`, `sharpness_ext2_obstruction`,
`sharpness_nonreduced_nilpotent`, `sharpness_nodal_zero_divisors`).
-/

@[expose] public section
noncomputable section
namespace NumberTheory.GaloisDeformation.SmoothCrystalGl3
section PartI_FontaineLaffailleComplex
/-- Upper-triangular `3 × 3` Borel submodule preserving the standard complete Hodge flag. -/
def upperBorel3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | ∀ r s : Fin 3, s < r → M r s = 0}
  add_mem' {A B} hA hB r s hrs := by simp [hA r s hrs, hB r s hrs]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {A} hA r s hrs := by simp [hA r s hrs]
@[scoped simp] theorem mem_upperBorel3_iff {R : Type*} [CommRing R] {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ upperBorel3 R ↔ ∀ r s : Fin 3, s < r → M r s = 0 := Iff.rfl
theorem one_mem_upperBorel3 (R : Type*) [CommRing R] :
    (1 : Matrix (Fin 3) (Fin 3) R) ∈ upperBorel3 R :=
  fun _ _ hrs ↦ Matrix.one_apply_ne (ne_of_gt hrs)
theorem mul_mem_upperBorel3 {R : Type*} [CommRing R] {A B : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ upperBorel3 R) (hB : B ∈ upperBorel3 R) : A * B ∈ upperBorel3 R := by
  intro r s hrs
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  if hrm : m < r then rw [hA r m hrm, zero_mul]
  else rw [hB m s (lt_of_lt_of_le hrs (not_lt.mp hrm)), mul_zero]
/-- Strictly lower-triangular `3 × 3` submodule complementary to `upperBorel3 R`. -/
def strictLower3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | ∀ r s : Fin 3, r ≤ s → M r s = 0}
  add_mem' {A B} hA hB r s hrs := by simp [hA r s hrs, hB r s hrs]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {A} hA r s hrs := by simp [hA r s hrs]
@[scoped simp] theorem mem_strictLower3_iff {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ strictLower3 R ↔ ∀ r s : Fin 3, r ≤ s → M r s = 0 := Iff.rfl
/-- Linear entrywise truncation projection onto the upper-triangular Borel part. -/
def upperProj3 (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 3) R →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun M := Matrix.of fun r s ↦ if r ≤ s then M r s else 0
  map_add' _ _ := Matrix.ext fun r s ↦ if h : r ≤ s then by simp [h] else by simp [h]
  map_smul' _ _ := Matrix.ext fun r s ↦ if h : r ≤ s then by simp [h] else by simp [h]
/-- Linear entrywise truncation projection onto the strictly lower-triangular part. -/
def strictLowerProj3 (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 3) R →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun M := Matrix.of fun r s ↦ if s < r then M r s else 0
  map_add' _ _ := Matrix.ext fun r s ↦ if h : s < r then by simp [h] else by simp [h]
  map_smul' _ _ := Matrix.ext fun r s ↦ if h : s < r then by simp [h] else by simp [h]
theorem proj3_mem_borel_and_strictLower (R : Type*) [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    upperProj3 R M ∈ upperBorel3 R ∧ strictLowerProj3 R M ∈ strictLower3 R :=
  ⟨fun _ _ hrs ↦ by simp [upperProj3, not_le.mpr hrs],
    fun _ _ hrs ↦ by simp [strictLowerProj3, not_lt.mpr hrs]⟩
@[scoped simp] theorem upperProj3_add_strictLowerProj3 {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) : upperProj3 R M + strictLowerProj3 R M = M :=
  Matrix.ext fun r s ↦
    if hrs : r ≤ s then by simp [upperProj3, strictLowerProj3, hrs, not_lt.mpr hrs]
    else by simp [upperProj3, strictLowerProj3, hrs, not_le.mp hrs]
private theorem strictLowerProj3_eq_self_of_mem {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} (hM : M ∈ strictLower3 R) : strictLowerProj3 R M = M := by
  have h0 : upperProj3 R M = 0 := Matrix.ext fun r s ↦
    if hrs : r ≤ s then by simpa [upperProj3, hrs] using hM r s hrs else by simp [upperProj3, hrs]
  have h := upperProj3_add_strictLowerProj3 M
  rwa [h0, zero_add] at h
theorem inf_upperBorel3_strictLower3_eq_bot (R : Type*) [CommRing R] :
    upperBorel3 R ⊓ strictLower3 R = ⊥ := by
  rw [eq_bot_iff]
  intro M hM
  rw [Submodule.mem_bot]
  exact Matrix.ext fun r s ↦ if hrs : r ≤ s then hM.2 r s hrs else hM.1 r s (not_le.mp hrs)
theorem isCompl_upperBorel3_strictLower3 (R : Type*) [CommRing R] :
    IsCompl (upperBorel3 R) (strictLower3 R) :=
  ⟨disjoint_iff.mpr (inf_upperBorel3_strictLower3_eq_bot R), codisjoint_iff.mpr <|
    eq_top_iff.mpr fun M _ ↦ upperProj3_add_strictLowerProj3 M ▸
      Submodule.add_mem_sup (proj3_mem_borel_and_strictLower R M).1
        (proj3_mem_borel_and_strictLower R M).2⟩
/-- Explicit `6`-coordinate `R`-linear equivalence `upperBorel3 R ≃ₗ[R] (Fin 6 → R)`. -/
def upperBorel3CoordEquiv (R : Type*) [CommRing R] : upperBorel3 R ≃ₗ[R] (Fin 6 → R) where
  toFun B := ![B.1 0 0, B.1 0 1, B.1 0 2, B.1 1 1, B.1 1 2, B.1 2 2]
  map_add' _ _ := funext fun k ↦ by
    fin_cases k
    all_goals rfl
  map_smul' _ _ := funext fun k ↦ by
    fin_cases k
    all_goals rfl
  invFun v := ⟨![![v 0, v 1, v 2], ![0, v 3, v 4], ![0, 0, v 5]], fun r s hrs ↦ by
    fin_cases r
    all_goals fin_cases s
    all_goals first | exact absurd hrs (by decide) | rfl⟩
  left_inv B := Subtype.ext <| Matrix.ext fun r s ↦ by
    fin_cases r
    all_goals fin_cases s
    all_goals first | rfl | exact (B.2 _ _ (by decide)).symm
  right_inv _ := funext fun k ↦ by
    fin_cases k
    all_goals rfl
@[scoped simp] theorem upperBorel3CoordEquiv_zero {R : Type*} [CommRing R] (B : upperBorel3 R) :
    upperBorel3CoordEquiv R B 0 = B.1 0 0 := rfl
/-- Explicit `3`-coordinate `R`-linear equivalence `strictLower3 R ≃ₗ[R] (Fin 3 → R)`. -/
def strictLower3CoordEquiv (R : Type*) [CommRing R] : strictLower3 R ≃ₗ[R] (Fin 3 → R) where
  toFun L := ![L.1 1 0, L.1 2 0, L.1 2 1]
  map_add' _ _ := funext fun k ↦ by
    fin_cases k
    all_goals rfl
  map_smul' _ _ := funext fun k ↦ by
    fin_cases k
    all_goals rfl
  invFun v := ⟨![![0, 0, 0], ![v 0, 0, 0], ![v 1, v 2, 0]], fun r s hrs ↦ by
    fin_cases r
    all_goals fin_cases s
    all_goals first | exact absurd hrs (by decide) | rfl⟩
  left_inv L := Subtype.ext <| Matrix.ext fun r s ↦ by
    fin_cases r
    all_goals fin_cases s
    all_goals first | rfl | exact (L.2 _ _ (by decide)).symm
  right_inv _ := funext fun k ↦ by
    fin_cases k
    all_goals rfl
@[scoped simp] theorem strictLower3CoordEquiv_zero {R : Type*} [CommRing R] (L : strictLower3 R) :
    strictLower3CoordEquiv R L 0 = L.1 1 0 := rfl
@[scoped simp] theorem finrank_upperBorel3 (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (upperBorel3 R) = 6 := by
  rw [LinearEquiv.finrank_eq (upperBorel3CoordEquiv R), Module.finrank_fin_fun]
@[scoped simp] theorem finrank_strictLower3 (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (strictLower3 R) = 3 := by
  rw [LinearEquiv.finrank_eq (strictLower3CoordEquiv R), Module.finrank_fin_fun]
/-- Cyclic Frobenius index shift `i ↦ (i + 1) mod f_v` on `Fin f_v`. -/
def frobShift (f_v : ℕ) [NeZero f_v] (i : Fin f_v) : Fin f_v :=
  ⟨(i.val + 1) % f_v, Nat.mod_lt _ (NeZero.pos f_v)⟩
/-- Twisted Frobenius `1`-cochain differential `δ_{Φ₀} : C⁰_MF →ₗ[R] C¹_MF`. -/
def flDifferential (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    (Fin f_v → upperBorel3 R) →ₗ[R] (Fin f_v → Matrix (Fin 3) (Fin 3) R) where
  toFun B i := (B (frobShift f_v i)).1 - (Φ₀ i).val * (B i).1 * ((Φ₀ i)⁻¹).val
  map_add' _ _ := funext fun _ ↦ Matrix.ext fun _ _ ↦ by
    simp only [Pi.add_apply, Submodule.coe_add, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add,
      Matrix.add_mul]
    ring
  map_smul' _ _ := funext fun _ ↦ Matrix.ext fun _ _ ↦ by
    simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
    ring
@[scoped simp] theorem flDifferential_apply {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) (B : Fin f_v → upperBorel3 R)
    (i : Fin f_v) :
    flDifferential R Φ₀ B i = (B (frobShift f_v i)).1 - (Φ₀ i).val * (B i).1 * ((Φ₀ i)⁻¹).val :=
  rfl
/-- Filtered `φ`-endomorphism submodule `Hom_MF(M₀, M₀) = ker δ_{Φ₀}`. -/
def flHomSubmodule (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    Submodule R (Fin f_v → upperBorel3 R) := LinearMap.ker (flDifferential R Φ₀)
/-- Unframed Fontaine--Laffaille coboundary submodule `im δ_{Φ₀} ⊆ C¹_MF`. -/
def flCoboundarySubmodule (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    Submodule R (Fin f_v → Matrix (Fin 3) (Fin 3) R) := LinearMap.range (flDifferential R Φ₀)
/-- Truncated degree-`2` zero differential of the length-`1` Fontaine--Laffaille complex. -/
def flSecondDifferential (R : Type*) (f_v : ℕ) [CommRing R] :
    (Fin f_v → Matrix (Fin 3) (Fin 3) R) →ₗ[R]
      (⊥ : Submodule R (Fin f_v → Matrix (Fin 3) (Fin 3) R)) := 0
@[scoped simp] theorem flSecondDifferential_comp {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    (flSecondDifferential R f_v).comp (flDifferential R Φ₀) = 0 := rfl
theorem flExtTwo_vanishing (k : Type*) [Field k] (f_v : ℕ) :
    LinearMap.ker (flSecondDifferential k f_v) = ⊤ ∧
      Module.finrank k ((⊥ : Submodule k (Fin f_v → Matrix (Fin 3) (Fin 3) k)) ⧸
        LinearMap.range (flSecondDifferential k f_v)) = 0 :=
  ⟨LinearMap.ker_zero, Module.finrank_zero_of_subsingleton⟩
private theorem finrank_flZeroCochain (k : Type*) [Field k] (f_v : ℕ) :
    Module.finrank k (Fin f_v → upperBorel3 k) = 6 * f_v := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_upperBorel3, mul_comm]
private theorem finrank_flOneCochain (k : Type*) [Field k] (f_v : ℕ) :
    Module.finrank k (Fin f_v → Matrix (Fin 3) (Fin 3) k) = 9 * f_v := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, mul_comm]
theorem finrank_flExtOne_eq_add_flHom (k : Type*) [Field k] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) k) :
    Module.finrank k ((Fin f_v → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule k Φ₀) =
      3 * f_v + Module.finrank k (flHomSubmodule k Φ₀) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (flDifferential k Φ₀)
  have hq := Submodule.finrank_quotient_add_finrank (flCoboundarySubmodule k Φ₀)
  rw [finrank_flZeroCochain] at hrn
  rw [finrank_flOneCochain] at hq
  change Module.finrank k (flCoboundarySubmodule k Φ₀) +
    Module.finrank k (flHomSubmodule k Φ₀) = 6 * f_v at hrn
  omega
theorem eulerChar_flComplex (k : Type*) [Field k] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) k) :
    (Module.finrank k ((Fin f_v → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule k Φ₀) : ℤ) -
      (Module.finrank k (flHomSubmodule k Φ₀) : ℤ) = 3 * (f_v : ℤ) := by
  rw [finrank_flExtOne_eq_add_flHom]
  push_cast
  ring
private theorem mul_eq_zero_of_sqZero {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B}
    (hsq : RingHom.ker π ^ 2 = ⊥) {M N : Matrix (Fin 3) (Fin 3) A}
    (hM : ∀ r s, M r s ∈ RingHom.ker π) (hN : ∀ r s, N r s ∈ RingHom.ker π) : M * N = 0 :=
  Matrix.ext fun r s ↦ by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hmem : M r m * N m s ∈ RingHom.ker π ^ 2 := sq (RingHom.ker π) ▸
      Ideal.mul_mem_mul (hM r m) (hN m s)
    rwa [hsq, Submodule.mem_bot] at hmem
/-- Unipotent `GL₃(A)` element `1 + K` with inverse `1 - K` over a square-zero kernel. -/
def sqZeroGl3Elem {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B)
    (hsq : RingHom.ker π ^ 2 = ⊥) (K : Matrix (Fin 3) (Fin 3) A)
    (hK : ∀ r s, K r s ∈ RingHom.ker π) : Matrix.GeneralLinearGroup (Fin 3) A where
  val := 1 + K
  inv := 1 - K
  val_inv := by
    rw [mul_sub, mul_one, add_mul, one_mul, mul_eq_zero_of_sqZero hsq hK hK, add_zero,
      add_sub_cancel_right]
  inv_val := by
    rw [mul_add, mul_one, sub_mul, one_mul, mul_eq_zero_of_sqZero hsq hK hK, sub_zero,
      sub_add_cancel]
theorem map_sqZeroGl3Elem_eq_one {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B)
    (hsq : RingHom.ker π ^ 2 = ⊥) (K : Matrix (Fin 3) (Fin 3) A)
    (hK : ∀ r s, K r s ∈ RingHom.ker π) :
    Matrix.GeneralLinearGroup.map π (sqZeroGl3Elem π hsq K hK) = 1 := by
  ext r s
  have h0 : π (K r s) = 0 := RingHom.mem_ker.mp (hK r s)
  by_cases hrs : r = s
  · subst hrs
    simp [Matrix.GeneralLinearGroup.map_apply, sqZeroGl3Elem, h0]
  · simp [Matrix.GeneralLinearGroup.map_apply, sqZeroGl3Elem, Matrix.one_apply_ne hrs, h0]
theorem exists_upperBorel3_lift {A B : Type*} [CommRing A] [CommRing B]
    {π : A →+* B} (hsurj : Function.Surjective π) (M : upperBorel3 B) :
    ∃ M₁ : upperBorel3 A, M₁.1.map π = M.1 :=
  ⟨⟨Matrix.of fun r s ↦ if r ≤ s then Function.surjInv hsurj (M.1 r s) else 0,
    fun _ _ hrs ↦ by simp [not_le.mpr hrs]⟩, Matrix.ext fun r s ↦
    if hrs : r ≤ s then by simp [hrs, Function.surjInv_eq hsurj]
    else by simp [hrs, M.2 r s (not_le.mp hrs)]⟩
theorem exists_gl3_lift_of_sqZero {A B : Type*} [CommRing A] [CommRing B]
    {π : A →+* B} (hsurj : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥)
    (g : Matrix.GeneralLinearGroup (Fin 3) B) :
    ∃ g₁ : Matrix.GeneralLinearGroup (Fin 3) A, Matrix.GeneralLinearGroup.map π g₁ = g := by
  let M : Matrix (Fin 3) (Fin 3) A := Matrix.of fun r s ↦ Function.surjInv hsurj (g.val r s)
  let N : Matrix (Fin 3) (Fin 3) A := Matrix.of fun r s ↦ Function.surjInv hsurj ((g⁻¹).val r s)
  have hM : M.map π = g.val := Matrix.ext fun r s ↦ Function.surjInv_eq hsurj (g.val r s)
  have hN : N.map π = (g⁻¹).val := Matrix.ext fun r s ↦ Function.surjInv_eq hsurj ((g⁻¹).val r s)
  have hker : ∀ {Z : Matrix (Fin 3) (Fin 3) A}, Z.map π = 1 → ∀ r s, (Z - 1) r s ∈ RingHom.ker π :=
    fun hZ r s ↦ RingHom.mem_ker.mpr <| by
      simpa [Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.one_apply, apply_ite π] using
        sub_eq_zero.mpr (congr_fun (congr_fun hZ r) s)
  have hMN1 : (M * N).map π = 1 := by rw [Matrix.map_mul, hM, hN, Units.mul_inv]
  have hNM1 : (N * M).map π = 1 := by rw [Matrix.map_mul, hN, hM, Units.inv_mul]
  let E := M * N - 1
  let F := N * M - 1
  have hMR₁ : M * (N * (1 - E)) = 1 := by
    rw [← Matrix.mul_assoc, show M * N = 1 + E by simp [E], mul_sub, mul_one, add_mul, one_mul,
      mul_eq_zero_of_sqZero hsq (hker hMN1) (hker hMN1), add_zero, add_sub_cancel_right]
  have hL₁M : (1 - F) * N * M = 1 := by
    rw [Matrix.mul_assoc, show N * M = 1 + F by simp [F], mul_add, mul_one, sub_mul, one_mul,
      mul_eq_zero_of_sqZero hsq (hker hNM1) (hker hNM1), sub_zero, sub_add_cancel]
  have hLR : (1 - F) * N = N * (1 - E) := by
    calc (1 - F) * N = ((1 - F) * N) * (M * (N * (1 - E))) := by rw [hMR₁, Matrix.mul_one]
      _ = ((1 - F) * N * M) * (N * (1 - E)) := (Matrix.mul_assoc _ M _).symm
      _ = N * (1 - E) := by rw [hL₁M, Matrix.one_mul]
  exact ⟨⟨M, N * (1 - E), hMR₁, hLR ▸ hL₁M⟩, Units.ext hM⟩
/-- Infinitesimally deformed divided Frobenius tuple `i ↦ (1 + Y_i) Φ₁_i`. -/
def sqZeroFrobDeform {A B : Type*} [CommRing A] [CommRing B] {f_v : ℕ} (π : A →+* B)
    (hsq : RingHom.ker π ^ 2 = ⊥) (Φ₁ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) A)
    (Y : Fin f_v → Matrix (Fin 3) (Fin 3) A) (hY : ∀ i r s, Y i r s ∈ RingHom.ker π) :
    Fin f_v → Matrix.GeneralLinearGroup (Fin 3) A :=
  fun i ↦ sqZeroGl3Elem π hsq (Y i) (hY i) * Φ₁ i
theorem exists_sqZero_fl_frob_lift {A B : Type*} [CommRing A] [CommRing B] {f_v : ℕ}
    {π : A →+* B} (hsurj : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥)
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) B)
    (Y : Fin f_v → Matrix (Fin 3) (Fin 3) A) (hY : ∀ i r s, Y i r s ∈ RingHom.ker π) :
    ∃ Φ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) A,
      ∀ i : Fin f_v, Matrix.GeneralLinearGroup.map π (Φ i) = Φ₀ i := by
  choose Φ₁ hΦ₁ using fun i ↦ exists_gl3_lift_of_sqZero hsurj hsq (Φ₀ i)
  refine ⟨sqZeroFrobDeform π hsq Φ₁ Y hY, fun i ↦ ?_⟩
  rw [sqZeroFrobDeform, map_mul, map_sqZeroGl3Elem_eq_one, one_mul, hΦ₁ i]
theorem sqZero_borel_gauge_shift {A B : Type*} [CommRing A] [CommRing B] {f_v : ℕ} [NeZero f_v]
    (π : A →+* B) (hsq : RingHom.ker π ^ 2 = ⊥)
    (Φ₁ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) A)
    (Y : Fin f_v → Matrix (Fin 3) (Fin 3) A) (hY : ∀ i r s, Y i r s ∈ RingHom.ker π)
    (U : Fin f_v → upperBorel3 A) (hU : ∀ i r s, (U i).1 r s ∈ RingHom.ker π) :
    ∃ hYU : ∀ i r s, (Y + flDifferential A Φ₁ U) i r s ∈ RingHom.ker π, ∀ i : Fin f_v,
        sqZeroGl3Elem π hsq (U (frobShift f_v i)).1 (hU (frobShift f_v i)) *
          sqZeroFrobDeform π hsq Φ₁ Y hY i * (sqZeroGl3Elem π hsq (U i).1 (hU i))⁻¹ =
        sqZeroFrobDeform π hsq Φ₁ (Y + flDifferential A Φ₁ U) hYU i := by
  have hPv : ∀ i r s, ((Φ₁ i).val * (U i).1) r s ∈ RingHom.ker π := fun i r s ↦ by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun m _ ↦ Ideal.mul_mem_left _ _ (hU i m s)
  have hconj : ∀ i r s, ((Φ₁ i).val * (U i).1 * ((Φ₁ i)⁻¹).val) r s ∈ RingHom.ker π :=
    fun i r s ↦ by
      rw [Matrix.mul_apply]
      exact Submodule.sum_mem _ fun m _ ↦ Ideal.mul_mem_right _ _ (hPv i r m)
  have hYU : ∀ i r s, (Y + flDifferential A Φ₁ U) i r s ∈ RingHom.ker π := fun i r s ↦
    Ideal.add_mem _ (hY i r s) (Ideal.sub_mem _ (hU (frobShift f_v i) r s) (hconj i r s))
  refine ⟨hYU, fun i ↦ Units.ext ?_⟩
  set u := (U (frobShift f_v i)).1
  set P := (Φ₁ i).val
  change (1 + u) * ((1 + Y i) * P) * (1 - (U i).1) =
    (1 + (Y i + (u - P * (U i).1 * ((Φ₁ i)⁻¹).val))) * P
  have h1 : (1 + u) * (1 + Y i) = 1 + Y i + u := by
    rw [mul_add, mul_one, add_mul, one_mul, mul_eq_zero_of_sqZero hsq (hU _) (hY i), add_zero]
    abel
  have h2 : (1 + Y i + u) * (P * (U i).1) = P * (U i).1 := by
    rw [add_mul, add_mul, one_mul, mul_eq_zero_of_sqZero hsq (hY i) (hPv i),
      mul_eq_zero_of_sqZero hsq (hU _) (hPv i), add_zero, add_zero]
  calc (1 + u) * ((1 + Y i) * P) * (1 - (U i).1)
      = ((1 + u) * (1 + Y i)) * (P * (1 - (U i).1)) := by simp [Matrix.mul_assoc]
    _ = (1 + Y i + u) * (P - P * (U i).1) := by rw [h1, mul_sub, mul_one]
    _ = (1 + Y i + u) * P - P * (U i).1 := by rw [mul_sub, h2]
    _ = (1 + Y i + u) * P - (P * (U i).1 * ((Φ₁ i)⁻¹).val) * P := by
          rw [Matrix.mul_assoc (P * (U i).1) _ P, Units.inv_mul (Φ₁ i), mul_one]
    _ = (1 + (Y i + (u - P * (U i).1 * ((Φ₁ i)⁻¹).val))) * P := by
          simp only [add_mul, sub_mul, one_mul]
          abel
end PartI_FontaineLaffailleComplex
section PartII_FramedTangentModule
/-- Framed Fontaine--Laffaille gauge coboundary `∂_fr(B) = (B₀, δ_{Φ₀} B)`. -/
def framedFlCoboundary (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) : (Fin f_v → upperBorel3 R) →ₗ[R]
      Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R) where
  toFun B := ((B ⟨0, NeZero.pos f_v⟩).1, flDifferential R Φ₀ B)
  map_add' A B := Prod.ext rfl (map_add (flDifferential R Φ₀) A B)
  map_smul' c A := Prod.ext rfl (map_smul (flDifferential R Φ₀) c A)
@[scoped simp] theorem framedFlCoboundary_snd {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) (B : Fin f_v → upperBorel3 R) :
    (framedFlCoboundary R Φ₀ B).2 = flDifferential R Φ₀ B := rfl
/-- Canonical `R`-linear section `M₃(R) × (Fin f_v → strictLower3 R) →ₗ[R] M₃(R) × C¹_MF`. -/
def framedFlSection (R : Type*) [CommRing R] (f_v : ℕ) [NeZero f_v] :
    (Matrix (Fin 3) (Fin 3) R × (Fin f_v → strictLower3 R)) →ₗ[R]
      Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R) where
  toFun w := ((w.2 ⟨0, NeZero.pos f_v⟩).1,
    fun i ↦ if h : i.val + 1 < f_v then (w.2 ⟨i.val + 1, h⟩).1 else w.1)
  map_add' _ _ := Prod.ext rfl <| funext fun i ↦
    if h : i.val + 1 < f_v then by simp [h] else by simp [h]
  map_smul' _ _ := Prod.ext rfl <| funext fun i ↦
    if h : i.val + 1 < f_v then by simp [h] else by simp [h]
@[scoped simp] theorem framedFlSection_fst {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (w : Matrix (Fin 3) (Fin 3) R × (Fin f_v → strictLower3 R)) :
    (framedFlSection R f_v w).1 = (w.2 ⟨0, NeZero.pos f_v⟩).1 := rfl
private theorem framedFlSection_snd_lt {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (w : Matrix (Fin 3) (Fin 3) R × (Fin f_v → strictLower3 R)) {i : Fin f_v}
    (hi : i.val + 1 < f_v) : (framedFlSection R f_v w).2 i = (w.2 ⟨i.val + 1, hi⟩).1 := by
  change (if h : i.val + 1 < f_v then (w.2 ⟨i.val + 1, h⟩).1 else w.1) = _
  split_ifs
  rfl
private theorem framedFlSection_snd_ge {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (w : Matrix (Fin 3) (Fin 3) R × (Fin f_v → strictLower3 R)) {i : Fin f_v}
    (hi : ¬ i.val + 1 < f_v) : (framedFlSection R f_v w).2 i = w.1 := by
  change (if h : i.val + 1 < f_v then (w.2 ⟨i.val + 1, h⟩).1 else w.1) = _
  split_ifs
  rfl
private theorem eq_zero_of_coboundary_eq_section {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    {Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R} {B : Fin f_v → upperBorel3 R}
    {w : Matrix (Fin 3) (Fin 3) R × (Fin f_v → strictLower3 R)}
    (h : framedFlCoboundary R Φ₀ B = framedFlSection R f_v w) : B = 0 ∧ w = 0 := by
  have hind : ∀ n : ℕ, ∀ hn : n < f_v, B ⟨n, hn⟩ = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro _
      have hfst : (B ⟨0, NeZero.pos f_v⟩).1 = (w.2 ⟨0, NeZero.pos f_v⟩).1 := congr_arg Prod.fst h
      have hmem : (B ⟨0, NeZero.pos f_v⟩).1 ∈ upperBorel3 R ⊓ strictLower3 R :=
        ⟨(B ⟨0, NeZero.pos f_v⟩).2, hfst ▸ (w.2 ⟨0, NeZero.pos f_v⟩).2⟩
      rw [inf_upperBorel3_strictLower3_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    | succ m ih =>
      intro hm1
      have hm : m < f_v := Nat.lt_of_succ_lt hm1
      have hsnd := congr_fun (congr_arg Prod.snd h) ⟨m, hm⟩
      simp only [framedFlCoboundary_snd, flDifferential_apply,
        show frobShift f_v ⟨m, hm⟩ = ⟨m + 1, hm1⟩ from Fin.ext (Nat.mod_eq_of_lt hm1),
        show (B ⟨m, hm⟩).1 = 0 from congr_arg Subtype.val (ih hm),
        Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        framedFlSection_snd_lt w (i := ⟨m, hm⟩) hm1] at hsnd
      have hmem : (B ⟨m + 1, hm1⟩).1 ∈ upperBorel3 R ⊓ strictLower3 R :=
        ⟨(B ⟨m + 1, hm1⟩).2, hsnd ▸ (w.2 ⟨m + 1, hm1⟩).2⟩
      rw [inf_upperBorel3_strictLower3_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
  have hB : B = 0 := funext fun i ↦ hind i.val i.isLt
  rw [hB, map_zero] at h
  refine ⟨hB, Prod.ext ?_ (funext fun j ↦ Subtype.ext ?_)⟩
  · have hnot : ¬ (⟨f_v - 1, Nat.sub_lt (NeZero.pos f_v) Nat.one_pos⟩ : Fin f_v).val + 1 < f_v := by
      dsimp
      omega
    have hs := congr_fun (congr_arg Prod.snd h.symm)
      ⟨f_v - 1, Nat.sub_lt (NeZero.pos f_v) Nat.one_pos⟩
    rwa [framedFlSection_snd_ge w hnot] at hs
  · by_cases hj : 0 < j.val
    · let iprev : Fin f_v := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have hlt : iprev.val + 1 < f_v := by
        have := j.isLt
        dsimp [iprev]
        omega
      have hs := congr_fun (congr_arg Prod.snd h.symm) iprev
      rw [framedFlSection_snd_lt w hlt] at hs
      have hsucc : (⟨iprev.val + 1, hlt⟩ : Fin f_v) = j := Fin.ext <| by
        dsimp [iprev]
        omega
      rwa [hsucc] at hs
    · have hj0 : j = ⟨0, NeZero.pos f_v⟩ := Fin.ext <| by
        dsimp
        omega
      rw [hj0]
      exact congr_arg Prod.fst h.symm
theorem framedFlCoboundary_injective (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    Function.Injective (framedFlCoboundary R Φ₀) := fun _ _ h ↦
  sub_eq_zero.mp (eq_zero_of_coboundary_eq_section (w := 0)
    (by rw [map_sub, h, sub_self, map_zero])).1
/-- Image submodule `im ∂_fr` whose quotient is the framed tangent module `T^{□, FL}_v`. -/
def framedFlCoboundarySubmodule (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    Submodule R (Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) :=
  LinearMap.range (framedFlCoboundary R Φ₀)
theorem finrank_framedFlCoboundary (k : Type*) [Field k] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) k) :
    Module.finrank k (framedFlCoboundarySubmodule k Φ₀) = 6 * f_v := by
  rw [framedFlCoboundarySubmodule,
    LinearMap.finrank_range_of_inj (framedFlCoboundary_injective k Φ₀), finrank_flZeroCochain]
/-- Recursive `R`-linear Borel gauge normalizer along embedding indices `0, …, f_v - 1`. -/
def flGaugeMap (R : Type*) [CommRing R] {f_v : ℕ}
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    ℕ → ((Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) →ₗ[R] upperBorel3 R)
  | 0 => ((upperProj3 R).codRestrict (upperBorel3 R)
      (fun M ↦ (proj3_mem_borel_and_strictLower R M).1)).comp (LinearMap.fst R _ _) | n + 1 =>
    if h : n < f_v then let conj : upperBorel3 R →ₗ[R] Matrix (Fin 3) (Fin 3) R :=
        { toFun := fun B ↦ (Φ₀ ⟨n, h⟩).val * B.1 * ((Φ₀ ⟨n, h⟩)⁻¹).val
          map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun _ _ ↦ by simp }
      ((upperProj3 R).codRestrict (upperBorel3 R)
        (fun M ↦ (proj3_mem_borel_and_strictLower R M).1)).comp
        ((LinearMap.proj (⟨n, h⟩ : Fin f_v)).comp (LinearMap.snd R _ _) +
          conj.comp (flGaugeMap R Φ₀ n))
    else 0
/-- Bundled `R`-linear Borel gauge normalizer `M₃(R) × C¹_MF →ₗ[R] C⁰_MF`. -/
def flGaugeTuple (R : Type*) [CommRing R] {f_v : ℕ}
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    (Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) →ₗ[R]
      (Fin f_v → upperBorel3 R) := LinearMap.pi fun i ↦ flGaugeMap R Φ₀ i.val
@[scoped simp] theorem flGaugeTuple_apply {R : Type*} [CommRing R] {f_v : ℕ}
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R)
    (p : Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) (i : Fin f_v) :
    flGaugeTuple R Φ₀ p i = flGaugeMap R Φ₀ i.val p := rfl
/-- Gauge-invariant linear reduction `M₃(R) × C¹_MF →ₗ[R] M₃(R) × (Fin f_v → strictLower3 R)`. -/
def framedFlReduce (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    (Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) →ₗ[R]
      Matrix (Fin 3) (Fin 3) R × (Fin f_v → strictLower3 R) :=
  let rem := LinearMap.id - (framedFlCoboundary R Φ₀).comp (flGaugeTuple R Φ₀)
  let slCod := (strictLowerProj3 R).codRestrict (strictLower3 R)
    (fun M ↦ (proj3_mem_borel_and_strictLower R M).2)
  let fstOut := (LinearMap.proj (⟨f_v - 1, Nat.sub_lt (NeZero.pos f_v) Nat.one_pos⟩ : Fin f_v)).comp
    (LinearMap.snd R (Matrix (Fin 3) (Fin 3) R) (Fin f_v → Matrix (Fin 3) (Fin 3) R))
  let sndOut := LinearMap.pi fun j : Fin f_v ↦ slCod.comp
    (if _ : 0 < j.val then
      (LinearMap.proj (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin f_v)).comp
        (LinearMap.snd R (Matrix (Fin 3) (Fin 3) R) (Fin f_v → Matrix (Fin 3) (Fin 3) R))
    else LinearMap.fst R (Matrix (Fin 3) (Fin 3) R) (Fin f_v → Matrix (Fin 3) (Fin 3) R))
  (fstOut.prod sndOut).comp rem
private theorem section_reduce_add_coboundary {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R)
    (p : Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) :
    framedFlSection R f_v (framedFlReduce R Φ₀ p) +
      framedFlCoboundary R Φ₀ (flGaugeTuple R Φ₀ p) = p := by
  set q := p - framedFlCoboundary R Φ₀ (flGaugeTuple R Φ₀ p)
  suffices hsec : framedFlSection R f_v (framedFlReduce R Φ₀ p) = q by
    rw [hsec]
    exact sub_add_cancel p _
  have hq1 : q.1 = strictLowerProj3 R p.1 :=
    (eq_sub_of_add_eq' (upperProj3_add_strictLowerProj3 p.1)).symm
  refine Prod.ext (by
      change strictLowerProj3 R q.1 = q.1
      exact strictLowerProj3_eq_self_of_mem (hq1 ▸ (proj3_mem_borel_and_strictLower R p.1).2))
    (funext fun i ↦ ?_)
  by_cases hi : i.val + 1 < f_v
  · rw [framedFlSection_snd_lt _ hi]
    have hprev : (⟨(⟨i.val + 1, hi⟩ : Fin f_v).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi⟩ : Fin f_v) = i := Fin.ext rfl
    change (if _ : 0 < (⟨i.val + 1, hi⟩ : Fin f_v).val then
      strictLowerProj3 R (q.2 ⟨i.val + 1 - 1, _⟩) else strictLowerProj3 R q.1) = q.2 i
    have hpos : 0 < (⟨i.val + 1, hi⟩ : Fin f_v).val := Nat.succ_pos i.val
    split_ifs
    rw [hprev]
    have hshift : frobShift f_v i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    have hgt : (flGaugeTuple R Φ₀ p (frobShift f_v i)).1 =
        upperProj3 R (p.2 i + (Φ₀ i).val * (flGaugeTuple R Φ₀ p i).1 * ((Φ₀ i)⁻¹).val) := by
      rw [hshift]
      change (flGaugeMap R Φ₀ (i.val + 1) p).1 = _
      dsimp [flGaugeMap]
      split_ifs with hlt
      · rfl
      · exact absurd i.isLt hlt
    set Z := p.2 i + (Φ₀ i).val * (flGaugeTuple R Φ₀ p i).1 * ((Φ₀ i)⁻¹).val
    have hq2 : q.2 i = strictLowerProj3 R Z := by
      change p.2 i - ((flGaugeTuple R Φ₀ p (frobShift f_v i)).1 -
        (Φ₀ i).val * (flGaugeTuple R Φ₀ p i).1 * ((Φ₀ i)⁻¹).val) = strictLowerProj3 R Z
      rw [hgt, sub_sub_eq_add_sub]
      exact (eq_sub_of_add_eq' (upperProj3_add_strictLowerProj3 Z)).symm
    exact strictLowerProj3_eq_self_of_mem (hq2 ▸ (proj3_mem_borel_and_strictLower R Z).2)
  · rw [framedFlSection_snd_ge _ hi]
    have hilast : (⟨f_v - 1, Nat.sub_lt (NeZero.pos f_v) Nat.one_pos⟩ : Fin f_v) = i :=
      Fin.ext <| by
        have := i.isLt
        dsimp
        omega
    change q.2 ⟨f_v - 1, Nat.sub_lt (NeZero.pos f_v) Nat.one_pos⟩ = q.2 i
    rw [hilast]
theorem framedFlReduce_section_eq_self {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R)
    (w : Matrix (Fin 3) (Fin 3) R × (Fin f_v → strictLower3 R)) :
    framedFlReduce R Φ₀ (framedFlSection R f_v w) = w := by
  have heq : framedFlCoboundary R Φ₀ (flGaugeTuple R Φ₀ (framedFlSection R f_v w)) =
      framedFlSection R f_v (w - framedFlReduce R Φ₀ (framedFlSection R f_v w)) := by
    rw [map_sub, eq_sub_iff_add_eq', section_reduce_add_coboundary]
  exact (sub_eq_zero.mp (eq_zero_of_coboundary_eq_section heq).2).symm
theorem framedFlCoboundary_le_ker_reduce {R : Type*} [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    framedFlCoboundarySubmodule R Φ₀ ≤ LinearMap.ker (framedFlReduce R Φ₀) := by
  rintro _ ⟨C, rfl⟩
  have heq : framedFlCoboundary R Φ₀ (C - flGaugeTuple R Φ₀ (framedFlCoboundary R Φ₀ C)) =
      framedFlSection R f_v (framedFlReduce R Φ₀ (framedFlCoboundary R Φ₀ C)) := by
    rw [map_sub, sub_eq_iff_eq_add, section_reduce_add_coboundary]
  exact (eq_zero_of_coboundary_eq_section heq).2
/-- Canonical `R`-linear isomorphism `T^{□, FL}_v ≃ₗ[R] M₃(R) × (Fin f_v → strictLower3 R)`. -/
def framedFlTangentEquiv (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    ((Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) ⧸
      framedFlCoboundarySubmodule R Φ₀) ≃ₗ[R]
    Matrix (Fin 3) (Fin 3) R × (Fin f_v → strictLower3 R) :=
  { Submodule.liftQ (framedFlCoboundarySubmodule R Φ₀) (framedFlReduce R Φ₀)
      (framedFlCoboundary_le_ker_reduce Φ₀) with
    invFun := (Submodule.mkQ (framedFlCoboundarySubmodule R Φ₀)).comp (framedFlSection R f_v)
    left_inv := fun z ↦ Quotient.inductionOn' z fun p ↦ by
      change Submodule.Quotient.mk (framedFlSection R f_v (framedFlReduce R Φ₀ p)) =
        Submodule.Quotient.mk p
      refine (Submodule.Quotient.eq _).mpr ⟨-flGaugeTuple R Φ₀ p, ?_⟩
      rw [map_neg, neg_eq_iff_add_eq_zero]
      calc framedFlCoboundary R Φ₀ (flGaugeTuple R Φ₀ p) +
            (framedFlSection R f_v (framedFlReduce R Φ₀ p) - p)
          = (framedFlSection R f_v (framedFlReduce R Φ₀ p) +
              framedFlCoboundary R Φ₀ (flGaugeTuple R Φ₀ p)) - p := by abel
        _ = 0 := by rw [section_reduce_add_coboundary Φ₀ p, sub_self]
    right_inv := fun w ↦ framedFlReduce_section_eq_self Φ₀ w }
theorem framedFlTangentEquiv_surjective (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    Function.Surjective (framedFlTangentEquiv R Φ₀) := (framedFlTangentEquiv R Φ₀).surjective
/-- Flattened coordinate `R`-linear isomorphism `T^{□, FL}_v ≃ₗ[R] (Fin (9 + 3 * f_v) → R)`. -/
def framedFlTangentCoordEquiv (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    ((Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) ⧸
      framedFlCoboundarySubmodule R Φ₀) ≃ₗ[R] (Fin (9 + 3 * f_v) → R) :=
  let eMat := (LinearEquiv.curry R R (Fin 3) (Fin 3)).symm.trans
    (LinearEquiv.piCongrLeft R (fun _ ↦ R) finProdFinEquiv)
  let eFlag := (LinearEquiv.piCongrRight fun _ ↦ strictLower3CoordEquiv R).trans
    ((LinearEquiv.curry R R (Fin f_v) (Fin 3)).symm.trans
      (LinearEquiv.piCongrLeft R (fun _ ↦ R)
        ((Equiv.prodComm (Fin f_v) (Fin 3)).trans finProdFinEquiv)))
  let eSum := (LinearEquiv.sumArrowLequivProdArrow (Fin 9) (Fin (3 * f_v)) R R).symm.trans
    (LinearEquiv.piCongrLeft R (fun _ ↦ R) finSumFinEquiv)
  (framedFlTangentEquiv R Φ₀).trans ((eMat.prodCongr eFlag).trans eSum)
theorem framedFlTangentCoord_bijective (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    Function.Bijective (framedFlTangentCoordEquiv R Φ₀) :=
  (framedFlTangentCoordEquiv R Φ₀).bijective
@[scoped simp] theorem finrank_framedFlTangent (R : Type*) [CommRing R] [Nontrivial R]
    {f_v : ℕ} [NeZero f_v] (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    Module.finrank R ((Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) ⧸
      framedFlCoboundarySubmodule R Φ₀) = 9 + 3 * f_v := by
  rw [LinearEquiv.finrank_eq (framedFlTangentCoordEquiv R Φ₀), Module.finrank_fin_fun]
/-- Left map `Hom_MF(M₀, M₀) →ₗ[R] M₃(R)` of the four-term framing exact sequence. -/
def flHomToFraming (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    flHomSubmodule R Φ₀ →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun B := (B.1 ⟨0, NeZero.pos f_v⟩).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Framing inclusion `M₃(R) →ₗ[R] T^{□, FL}_v` sending `X` to `[(X, 0)]`. -/
def framingToFramedTangent (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R →ₗ[R]
      ((Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) ⧸
        framedFlCoboundarySubmodule R Φ₀) :=
  (Submodule.mkQ (framedFlCoboundarySubmodule R Φ₀)).comp
    (LinearMap.inl R (Matrix (Fin 3) (Fin 3) R) (Fin f_v → Matrix (Fin 3) (Fin 3) R))
/-- Forgetful projection `T^{□, FL}_v →ₗ[R] Ext¹_MF(M₀, M₀)` of the four-term sequence. -/
def framedTangentToUnframed (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    ((Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R)) ⧸
      framedFlCoboundarySubmodule R Φ₀) →ₗ[R]
    ((Fin f_v → Matrix (Fin 3) (Fin 3) R) ⧸ flCoboundarySubmodule R Φ₀) :=
  Submodule.liftQ (framedFlCoboundarySubmodule R Φ₀)
    ((Submodule.mkQ (flCoboundarySubmodule R Φ₀)).comp
      (LinearMap.snd R (Matrix (Fin 3) (Fin 3) R) (Fin f_v → Matrix (Fin 3) (Fin 3) R)))
    (by
      rintro _ ⟨B, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero (flCoboundarySubmodule R Φ₀)).mpr ⟨B, rfl⟩)
theorem exact_fourTerm_left (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    Function.Injective (flHomToFraming R Φ₀) ∧
      LinearMap.ker (framingToFramedTangent R Φ₀) = LinearMap.range (flHomToFraming R Φ₀) := by
  refine ⟨fun B₁ B₂ h ↦ Subtype.ext (framedFlCoboundary_injective R Φ₀
    (Prod.ext h (by rw [framedFlCoboundary_snd, framedFlCoboundary_snd, B₁.2, B₂.2]))), ?_⟩
  ext X
  change Submodule.Quotient.mk (p := framedFlCoboundarySubmodule R Φ₀)
      (X, (0 : Fin f_v → Matrix (Fin 3) (Fin 3) R)) = 0 ↔
    ∃ B : flHomSubmodule R Φ₀, flHomToFraming R Φ₀ B = X
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨⟨B, congr_arg Prod.snd hB⟩, congr_arg Prod.fst hB⟩,
    fun ⟨B, hB⟩ ↦ ⟨B.1, Prod.ext hB B.2⟩⟩
theorem exact_fourTerm_right (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) :
    LinearMap.ker (framedTangentToUnframed R Φ₀) = LinearMap.range (framingToFramedTangent R Φ₀) ∧
      Function.Surjective (framedTangentToUnframed R Φ₀) := by
  refine ⟨?_, fun y ↦ Quotient.inductionOn' y fun Y ↦ ⟨Submodule.Quotient.mk (0, Y), rfl⟩⟩
  ext z
  refine Quotient.inductionOn' z fun p ↦ ?_
  change Submodule.Quotient.mk (p := flCoboundarySubmodule R Φ₀) p.2 = 0 ↔
    ∃ X : Matrix (Fin 3) (Fin 3) R,
      Submodule.Quotient.mk (p := framedFlCoboundarySubmodule R Φ₀)
        (X, (0 : Fin f_v → Matrix (Fin 3) (Fin 3) R)) =
      Submodule.Quotient.mk (p := framedFlCoboundarySubmodule R Φ₀) p
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨p.1 - (B ⟨0, NeZero.pos f_v⟩).1, (Submodule.Quotient.eq _).mpr ⟨-B, ?_⟩⟩,
    fun ⟨_, hX⟩ ↦ ?_⟩
  · rw [map_neg]
    refine Prod.ext (by simp [framedFlCoboundary]) ?_
    change -flDifferential R Φ₀ B = 0 - p.2
    rw [hB, zero_sub]
  · rcases (Submodule.Quotient.eq _).mp hX with ⟨B, hB⟩
    have hsnd : flDifferential R Φ₀ B = 0 - p.2 := congr_arg Prod.snd hB
    exact ⟨-B, by rw [map_neg, hsnd, zero_sub, neg_neg]⟩
theorem framedFlTangent_fourTerm_dim (k : Type*) [Field k] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) k) :
    (9 : ℤ) - (Module.finrank k (flHomSubmodule k Φ₀) : ℤ) +
        (Module.finrank k ((Fin f_v → Matrix (Fin 3) (Fin 3) k) ⧸ flCoboundarySubmodule k Φ₀) : ℤ) =
      (Module.finrank k ((Matrix (Fin 3) (Fin 3) k × (Fin f_v → Matrix (Fin 3) (Fin 3) k)) ⧸
        framedFlCoboundarySubmodule k Φ₀) : ℤ) := by
  rw [finrank_flExtOne_eq_add_flHom, finrank_framedFlTangent]
  push_cast
  ring
end PartII_FramedTangentModule
section PartIII_PowerSeriesLiftingRing
/-- Index bijection `(Fin 3 × Fin 3) ⊕ (Fin f_v × Fin 3) ≃ Fin (9 + 3 * f_v)`. -/
def flVarIndexEquiv (f_v : ℕ) : (Fin 3 × Fin 3) ⊕ (Fin f_v × Fin 3) ≃ Fin (9 + 3 * f_v) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodComm (Fin f_v) (Fin 3)).trans finProdFinEquiv)).trans finSumFinEquiv
/-- Formal power-series variable `Z^{fr}_{r,s}` for the `(r, s)` matrix framing coordinate. -/
def flFrameVar (R : Type*) [CommRing R] (f_v : ℕ) (r s : Fin 3) :
    MvPowerSeries (Fin (9 + 3 * f_v)) R :=
  MvPowerSeries.X (flVarIndexEquiv f_v (Sum.inl (r, s)))
/-- Formal power-series variable `Z^{fl}_{i,t}` for the `(i, t)` Hodge flag coordinate. -/
def flFlagVar (R : Type*) [CommRing R] {f_v : ℕ} (i : Fin f_v) (t : Fin 3) :
    MvPowerSeries (Fin (9 + 3 * f_v)) R :=
  MvPowerSeries.X (flVarIndexEquiv f_v (Sum.inr (i, t)))
theorem flVar_disjoint_and_injective (R : Type*) [CommRing R] [Nontrivial R] (f_v : ℕ) :
    (∀ (r s : Fin 3) (i : Fin f_v) (t : Fin 3), flFrameVar R f_v r s ≠ flFlagVar R i t) ∧
      Function.Injective (Function.uncurry (flFrameVar R f_v)) ∧
      Function.Injective (Function.uncurry (flFlagVar R (f_v := f_v))) :=
  ⟨fun _ _ _ _ h ↦ Sum.inl_ne_inr
      ((flVarIndexEquiv f_v).injective ((MvPowerSeries.X_inj (R := R)).mp h)),
    fun _ _ h ↦ Sum.inl_injective
      ((flVarIndexEquiv f_v).injective ((MvPowerSeries.X_inj (R := R)).mp h)),
    fun _ _ h ↦ Sum.inr_injective
      ((flVarIndexEquiv f_v).injective ((MvPowerSeries.X_inj (R := R)).mp h))⟩
/-- Augmentation ideal `ker constantCoeff` of `MvPowerSeries (Fin (9 + 3 * f_v)) R`. -/
def flAugIdeal (R : Type*) [CommRing R] (f_v : ℕ) :
    Ideal (MvPowerSeries (Fin (9 + 3 * f_v)) R) := RingHom.ker MvPowerSeries.constantCoeff
@[scoped simp] theorem mem_flAugIdeal_iff {R : Type*} [CommRing R] {f_v : ℕ}
    {f : MvPowerSeries (Fin (9 + 3 * f_v)) R} :
    f ∈ flAugIdeal R f_v ↔ MvPowerSeries.constantCoeff f = 0 := Iff.rfl
private def minVarPiece {R : Type*} [CommRing R] {d : ℕ}
    (f : MvPowerSeries (Fin d) R) (j : Fin d) : MvPowerSeries (Fin d) R :=
  fun e ↦ if ∀ i : Fin d, i < j → e i = 0 then
    MvPowerSeries.coeff (e + Finsupp.single j 1) f else 0
private theorem eq_sum_X_mul_minVarPiece {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (f : MvPowerSeries (Fin d) R)
    (hf : ∀ e : Fin d →₀ ℕ, (∀ j : Fin d, j.val < k → e j = 0) → MvPowerSeries.coeff e f = 0) :
    f = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k),
      MvPowerSeries.X j * minVarPiece f j := by
  ext e
  rw [map_sum]
  by_cases hex : ∃ j : Fin d, j.val < k ∧ e j ≠ 0
  · let S : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ j.val < k ∧ e j ≠ 0)
    have hSne : S.Nonempty :=
      let ⟨j, hjk, hej⟩ := hex
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, hej⟩⟩
    let j₀ : Fin d := S.min' hSne
    have hj₀_lt : j₀.val < k := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2.1
    have hj₀_ne : e j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2.2
    rw [Finset.sum_eq_single j₀]
    · rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single j₀ 1 ≤ e := fun t ↦ by
        by_cases ht : t = j₀
        · subst ht
          simpa using Nat.one_le_iff_ne_zero.mpr hj₀_ne
        · simp [ht]
      split_ifs
      rw [one_mul]
      have hmin : ∀ i : Fin d, i < j₀ →
          ((e - Finsupp.single j₀ 1 : Fin d →₀ ℕ) i) = 0 := fun i hi ↦ by
        rw [Finsupp.tsub_apply,
          show (Finsupp.single j₀ 1) i = 0 by simp [ne_of_gt hi], Nat.sub_zero]
        by_contra hne
        exact not_le_of_gt hi (Finset.min'_le S i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_trans hi hj₀_lt, hne⟩))
      change MvPowerSeries.coeff e f =
        if ∀ i : Fin d, i < j₀ → ((e - Finsupp.single j₀ 1 : Fin d →₀ ℕ) i) = 0 then
          MvPowerSeries.coeff (e - Finsupp.single j₀ 1 + Finsupp.single j₀ 1) f else 0
      split_ifs
      rw [tsub_add_cancel_of_le hle]
    · intro j hj hne
      rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · rw [one_mul]
        change (if ∀ i : Fin d, i < j → ((e - Finsupp.single j 1 : Fin d →₀ ℕ) i) = 0 then
          _ else 0) = 0
        split_ifs with hsub
        · exfalso
          rcases lt_trichotomy j j₀ with hlt | rfl | hgt
          · have hej : 1 ≤ e j := by simpa using Finsupp.le_def.mp hle j
            exact not_le_of_gt hlt (Finset.min'_le S j
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2, by omega⟩))
          · exact hne rfl
          · have h0 := hsub j₀ hgt
            rw [Finsupp.tsub_apply, show (Finsupp.single j 1) j₀ = 0 by simp [ne_of_lt hgt],
              Nat.sub_zero] at h0
            exact hj₀_ne h0
        · rfl
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_lt⟩) hnot
  · have hall : ∀ j : Fin d, j.val < k → e j = 0 := fun j hjk ↦ by
      by_contra hne
      exact hex ⟨j, hjk, hne⟩
    rw [hf e hall, eq_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    split_ifs with hle
    · have h1 : 1 ≤ e j := by simpa using Finsupp.le_def.mp hle j
      have h0 : e j = 0 := hall j (Finset.mem_filter.mp hj).2
      omega
    · rfl
private theorem coeff_single_mul_eq {R : Type*} [CommRing R] {d : ℕ}
    (f g : MvPowerSeries (Fin d) R) (m : Fin d) :
    MvPowerSeries.coeff (Finsupp.single m 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single m 1) g +
        MvPowerSeries.coeff (Finsupp.single m 1) f * MvPowerSeries.constantCoeff g := by
  rw [MvPowerSeries.coeff_mul]
  have hpair : Finset.antidiagonal (Finsupp.single m 1) =
      {(0, Finsupp.single m 1), (Finsupp.single m 1, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
    · by_cases hum : u m = 0
      · have hu : u = 0 := Finsupp.ext fun t ↦ by
          have ht := DFunLike.congr_fun huv t
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.coe_zero,
            Pi.zero_apply] at ht ⊢
          by_cases hmt : m = t
          · subst hmt
            exact hum
          · simp only [hmt, ↓reduceIte] at ht
            omega
        exact Or.inl ⟨hu, by simpa [hu] using huv⟩
      · have hv : v = 0 := Finsupp.ext fun t ↦ by
          have ht := DFunLike.congr_fun huv t
          have hm := DFunLike.congr_fun huv m
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.coe_zero,
            Pi.zero_apply] at ht hm ⊢
          by_cases hmt : m = t
          · subst hmt
            simp only [↓reduceIte] at hm
            omega
          · simp only [hmt, ↓reduceIte] at ht
            omega
        exact Or.inr ⟨by simpa [hv] using huv, hv⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
  rw [hpair, Finset.sum_pair
    (fun h ↦ Finsupp.single_ne_zero.mpr one_ne_zero (Prod.mk.inj h).1.symm)]
  rfl
theorem flAugIdeal_eq_span_vars (R : Type*) [CommRing R] (f_v : ℕ) :
    flAugIdeal R f_v = Ideal.span (Set.range MvPowerSeries.X) := by
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · have hcond : ∀ e : Fin (9 + 3 * f_v) →₀ ℕ,
        (∀ j : Fin (9 + 3 * f_v), j.val < 9 + 3 * f_v → e j = 0) → MvPowerSeries.coeff e f = 0 :=
      fun e he ↦ by
        have he0 : e = 0 := Finsupp.ext fun j ↦ he j j.isLt
        rw [he0]
        exact hf
    rw [eq_sum_X_mul_minVarPiece (9 + 3 * f_v) f hcond]
    exact Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact MvPowerSeries.constantCoeff_X m
theorem mem_sq_flAugIdeal_iff {R : Type*} [CommRing R] {f_v : ℕ}
    {f : MvPowerSeries (Fin (9 + 3 * f_v)) R} :
    f ∈ flAugIdeal R f_v ^ 2 ↔ MvPowerSeries.constantCoeff f = 0 ∧
      ∀ m : Fin (9 + 3 * f_v), MvPowerSeries.coeff (Finsupp.single m 1) f = 0 := by
  refine ⟨fun hf ↦ ?_, fun ⟨hf0, hf1⟩ ↦ ?_⟩
  · rw [sq] at hf
    refine Submodule.mul_induction_on hf (fun g hg h hh ↦ ⟨by rw [map_mul, hg, zero_mul],
      fun m ↦ by rw [coeff_single_mul_eq, hg, hh, zero_mul, mul_zero, add_zero]⟩) ?_
    rintro p q ⟨hp0, hp1⟩ ⟨hq0, hq1⟩
    exact ⟨by rw [map_add, hp0, hq0, add_zero], fun m ↦ by rw [map_add, hp1 m, hq1 m, add_zero]⟩
  · have hcond : ∀ e : Fin (9 + 3 * f_v) →₀ ℕ,
        (∀ j : Fin (9 + 3 * f_v), j.val < 9 + 3 * f_v → e j = 0) → MvPowerSeries.coeff e f = 0 :=
      fun e he ↦ by
        have he0 : e = 0 := Finsupp.ext fun j ↦ he j j.isLt
        rw [he0]
        exact hf0
    rw [eq_sum_X_mul_minVarPiece (9 + 3 * f_v) f hcond, sq]
    refine Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_mul (MvPowerSeries.constantCoeff_X j) ?_
    change (if ∀ i : Fin (9 + 3 * f_v), i < j → (0 : Fin (9 + 3 * f_v) →₀ ℕ) i = 0 then
      MvPowerSeries.coeff (0 + Finsupp.single j 1) f else 0) = 0
    simp [hf1 j]
/-- Submodule `𝔪² ⊆ 𝔪` defining the Zariski cotangent space `𝔪 / 𝔪²`. -/
def flCotangentSubmodule (R : Type*) [CommRing R] (f_v : ℕ) :
    Submodule R ((flAugIdeal R f_v).restrictScalars R) :=
  Submodule.comap ((flAugIdeal R f_v).restrictScalars R).subtype
    ((flAugIdeal R f_v ^ 2).restrictScalars R)
/-- Degree-`1` linear coefficient extraction `𝔪 →ₗ[R] (Fin (9 + 3 * f_v) → R)`. -/
def flLinearJetMap (R : Type*) [CommRing R] (f_v : ℕ) :
    (flAugIdeal R f_v).restrictScalars R →ₗ[R] (Fin (9 + 3 * f_v) → R) where
  toFun f m := MvPowerSeries.coeff (Finsupp.single m 1) f.1
  map_add' f g := funext fun m ↦ map_add (MvPowerSeries.coeff (Finsupp.single m 1)) f.1 g.1
  map_smul' c f := funext fun m ↦ map_smul (MvPowerSeries.coeff (Finsupp.single m 1)) c f.1
@[scoped simp] theorem flLinearJetMap_apply {R : Type*} [CommRing R] {f_v : ℕ}
    (f : (flAugIdeal R f_v).restrictScalars R) (m : Fin (9 + 3 * f_v)) :
    flLinearJetMap R f_v f m = MvPowerSeries.coeff (Finsupp.single m 1) f.1 := rfl
/-- Canonical Zariski cotangent isomorphism `𝔪 / 𝔪² ≃ₗ[R] (Fin (9 + 3 * f_v) → R)`. -/
def flLinearJetEquiv (R : Type*) [CommRing R] (f_v : ℕ) :
    ((flAugIdeal R f_v).restrictScalars R ⧸ flCotangentSubmodule R f_v) ≃ₗ[R]
      (Fin (9 + 3 * f_v) → R) := by
  have hker : LinearMap.ker (flLinearJetMap R f_v) = flCotangentSubmodule R f_v := by
    ext f
    exact ⟨fun hf ↦ mem_sq_flAugIdeal_iff.mpr ⟨f.2, fun m ↦ congr_fun hf m⟩,
      fun hf ↦ funext fun m ↦ (mem_sq_flAugIdeal_iff.mp hf).2 m⟩
  have hsurj : Function.Surjective (flLinearJetMap R f_v) := fun v ↦ by
    refine ⟨⟨∑ i : Fin (9 + 3 * f_v), v i • MvPowerSeries.X i, ?_⟩, funext fun m ↦ ?_⟩
    · change MvPowerSeries.constantCoeff (∑ i : Fin (9 + 3 * f_v), v i • MvPowerSeries.X i) = 0
      simp [map_sum]
    · change MvPowerSeries.coeff (Finsupp.single m 1)
        (∑ i : Fin (9 + 3 * f_v), v i • MvPowerSeries.X i) = v m
      rw [map_sum, Finset.sum_eq_single m]
      · simp
      · intro i _ hne
        simp [MvPowerSeries.coeff_index_single_X, Ne.symm hne]
      · exact fun hm ↦ absurd (Finset.mem_univ m) hm
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective (flLinearJetMap R f_v) hsurj)
theorem flLinearJetEquiv_bijective (R : Type*) [CommRing R] (f_v : ℕ) :
    Function.Bijective (flLinearJetEquiv R f_v) := (flLinearJetEquiv R f_v).bijective
@[scoped simp] theorem finrank_flCotangent (R : Type*) [CommRing R] [Nontrivial R] (f_v : ℕ) :
    Module.finrank R ((flAugIdeal R f_v).restrictScalars R ⧸ flCotangentSubmodule R f_v) =
      9 + 3 * f_v := by
  rw [LinearEquiv.finrank_eq (flLinearJetEquiv R f_v), Module.finrank_fin_fun]
theorem eq_of_ker_sq_flAugIdeal {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {f_v : ℕ}
    {φ₁ φ₂ : MvPowerSeries (Fin (9 + 3 * f_v)) R →ₐ[R] A}
    (h₁ : ∀ g ∈ flAugIdeal R f_v ^ 2, φ₁ g = 0) (h₂ : ∀ g ∈ flAugIdeal R f_v ^ 2, φ₂ g = 0)
    (hX : ∀ m : Fin (9 + 3 * f_v), φ₁ (MvPowerSeries.X m) = φ₂ (MvPowerSeries.X m)) : φ₁ = φ₂ := by
  ext f
  let rem : MvPowerSeries (Fin (9 + 3 * f_v)) R :=
    f - algebraMap R _ (MvPowerSeries.constantCoeff f) -
      ∑ m : Fin (9 + 3 * f_v),
        algebraMap R _ (MvPowerSeries.coeff (Finsupp.single m 1) f) * MvPowerSeries.X m
  have hrem : rem ∈ flAugIdeal R f_v ^ 2 := by
    rw [mem_sq_flAugIdeal_iff]
    refine ⟨by simp [rem, Algebra.algebraMap_eq_smul_one, map_sum], fun m ↦ ?_⟩
    simp only [rem, Algebra.algebraMap_eq_smul_one, map_sub, map_sum, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_one, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero),
      mul_zero, sub_zero]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hne
      simp [MvPowerSeries.coeff_index_single_X, Ne.symm hne]
    · exact fun hm ↦ absurd (Finset.mem_univ m) hm
  have hexp : ∀ φ : MvPowerSeries (Fin (9 + 3 * f_v)) R →ₐ[R] A,
      (∀ g ∈ flAugIdeal R f_v ^ 2, φ g = 0) →
      φ f = (∑ m : Fin (9 + 3 * f_v),
          algebraMap R A (MvPowerSeries.coeff (Finsupp.single m 1) f) * φ (MvPowerSeries.X m)) +
        algebraMap R A (MvPowerSeries.constantCoeff f) := fun φ hφ ↦ by
    have h0 : φ rem = 0 := hφ rem hrem
    dsimp [rem] at h0
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, φ.commutes, map_sum] at h0
    rw [h0]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, φ.commutes]
  rw [hexp φ₁ h₁, hexp φ₂ h₂]
  simp only [hX]
/-- Universal first-order square-zero Artinian `R`-algebra evaluation on power series. -/
def flArtinianEval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {f_v : ℕ}
    (z : Fin (9 + 3 * f_v) → A) (hz : ∀ m n, z m * z n = 0) :
    MvPowerSeries (Fin (9 + 3 * f_v)) R →ₐ[R] A where
  toFun f := algebraMap R A (MvPowerSeries.constantCoeff f) +
    ∑ m : Fin (9 + 3 * f_v), algebraMap R A (MvPowerSeries.coeff (Finsupp.single m 1) f) * z m
  map_one' := by simp [MvPowerSeries.coeff_one]
  map_mul' f g := by
    set s1f := ∑ m : Fin (9 + 3 * f_v),
      algebraMap R A (MvPowerSeries.coeff (Finsupp.single m 1) f) * z m
    set s1g := ∑ n : Fin (9 + 3 * f_v),
      algebraMap R A (MvPowerSeries.coeff (Finsupp.single n 1) g) * z n
    have hquad : s1f * s1g = 0 := by
      dsimp [s1f, s1g]
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      calc (algebraMap R A (MvPowerSeries.coeff (Finsupp.single m 1) f) * z m) *
            (algebraMap R A (MvPowerSeries.coeff (Finsupp.single n 1) g) * z n)
          = algebraMap R A (MvPowerSeries.coeff (Finsupp.single m 1) f) *
              algebraMap R A (MvPowerSeries.coeff (Finsupp.single n 1) g) * (z m * z n) := by ring
        _ = 0 := by rw [hz m n, mul_zero]
    have hrhs : (algebraMap R A (MvPowerSeries.constantCoeff f) + s1f) *
        (algebraMap R A (MvPowerSeries.constantCoeff g) + s1g) =
        algebraMap R A (MvPowerSeries.constantCoeff f) *
          algebraMap R A (MvPowerSeries.constantCoeff g) +
        (algebraMap R A (MvPowerSeries.constantCoeff f) * s1g +
          s1f * algebraMap R A (MvPowerSeries.constantCoeff g)) := by
      rw [add_mul, mul_add, mul_add, hquad, add_zero]
      abel
    rw [hrhs]
    dsimp [s1f, s1g]
    rw [Finset.mul_sum, Finset.sum_mul]
    simp only [map_mul, coeff_single_mul_eq, map_add, add_mul, Finset.sum_add_distrib]
    congr 2
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_zero' := by simp
  map_add' _ _ := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    abel
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one, MvPowerSeries.coeff_one]
@[scoped simp] theorem flArtinianEval_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {f_v : ℕ} (z : Fin (9 + 3 * f_v) → A) (hz : ∀ m n, z m * z n = 0) (m : Fin (9 + 3 * f_v)) :
    flArtinianEval (R := R) z hz (MvPowerSeries.X m) = z m := by
  change algebraMap R A (MvPowerSeries.constantCoeff (MvPowerSeries.X m : MvPowerSeries _ R)) +
    ∑ i : Fin (9 + 3 * f_v),
      algebraMap R A (MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X m)) * z i = z m
  rw [MvPowerSeries.constantCoeff_X, map_zero, zero_add, Finset.sum_eq_single m]
  · simp
  · intro i _ hne
    simp [MvPowerSeries.coeff_index_single_X, hne]
  · exact fun hm ↦ absurd (Finset.mem_univ m) hm
theorem flArtinianEval_surjective_lift {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {f_v : ℕ} {IA : Ideal A} {IB : Ideal B}
    (hIA : IA ^ 2 = ⊥) (hIB : IB ^ 2 = ⊥) (π : A →ₐ[R] B) (hπI : ∀ b ∈ IB, ∃ a ∈ IA, π a = b)
    (φbar : MvPowerSeries (Fin (9 + 3 * f_v)) R →ₐ[R] B)
    (hφbar : ∀ m, φbar (MvPowerSeries.X m) ∈ IB) :
    ∃ φ : MvPowerSeries (Fin (9 + 3 * f_v)) R →ₐ[R] A,
      (∀ m, φ (MvPowerSeries.X m) ∈ IA) ∧ π.comp φ = φbar := by
  choose z hzA hπz using fun m ↦ hπI (φbar (MvPowerSeries.X m)) (hφbar m)
  have hz : ∀ m n, z m * z n = 0 := fun m n ↦ by
    have hmem : z m * z n ∈ IA ^ 2 := sq IA ▸ Ideal.mul_mem_mul (hzA m) (hzA n)
    rwa [hIA, Submodule.mem_bot] at hmem
  refine ⟨flArtinianEval (R := R) z hz, fun m ↦ by simpa using hzA m, ?_⟩
  have haug_B : ∀ f ∈ flAugIdeal R f_v, φbar f ∈ IB := fun f hf ↦ by
    rw [flAugIdeal_eq_span_vars] at hf
    refine Submodule.span_induction ?_ (by simp [IB.zero_mem])
      (fun _ _ _ _ hp hq ↦ by simpa using IB.add_mem hp hq)
      (fun p _ _ hq ↦ by simpa [smul_eq_mul] using IB.mul_mem_left (φbar p) hq) hf
    rintro _ ⟨m, rfl⟩
    exact hφbar m
  refine eq_of_ker_sq_flAugIdeal (fun g hg ↦ ?_) (fun g hg ↦ ?_) (fun m ↦ ?_)
  · rcases mem_sq_flAugIdeal_iff.mp hg with ⟨hg0, hg1⟩
    change π (algebraMap R A (MvPowerSeries.constantCoeff g) +
      ∑ m, algebraMap R A (MvPowerSeries.coeff (Finsupp.single m 1) g) * z m) = 0
    simp [hg0, hg1]
  · rw [sq] at hg
    refine Submodule.mul_induction_on hg (fun p hp q hq ↦ ?_)
      (fun p q hp hq ↦ by rw [map_add, hp, hq, add_zero])
    rw [map_mul]
    have hmem : φbar p * φbar q ∈ IB ^ 2 := sq IB ▸ Ideal.mul_mem_mul (haug_B p hp) (haug_B q hq)
    rwa [hIB, Submodule.mem_bot] at hmem
  · change π (flArtinianEval (R := R) z hz (MvPowerSeries.X m)) = φbar (MvPowerSeries.X m)
    rw [flArtinianEval_X, hπz m]
theorem isDomain_flPowerSeries (R : Type*) [CommRing R] [IsDomain R] (f_v : ℕ) :
    IsDomain (MvPowerSeries (Fin (9 + 3 * f_v)) R) :=
  NoZeroDivisors.to_isDomain (MvPowerSeries (Fin (9 + 3 * f_v)) R)
theorem nilradical_flPowerSeries_eq_bot (R : Type*) [CommRing R] [IsDomain R] (f_v : ℕ) :
    nilradical (MvPowerSeries (Fin (9 + 3 * f_v)) R) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨_, hfn⟩
  rw [Submodule.mem_bot]
  exact eq_zero_of_pow_eq_zero hfn
theorem minimalPrimes_flPowerSeries (R : Type*) [CommRing R] [IsDomain R] (f_v : ℕ) :
    minimalPrimes (MvPowerSeries (Fin (9 + 3 * f_v)) R) = {⊥} :=
  @IsDomain.minimalPrimes_eq_singleton_bot (MvPowerSeries (Fin (9 + 3 * f_v)) R) _
    (isDomain_flPowerSeries R f_v)
/-- Ideal `(X_j : j < m)` generated by prior power-series coordinates. -/
def flPriorVarIdeal (R : Type*) [CommRing R] {f_v : ℕ} (m : Fin (9 + 3 * f_v)) :
    Ideal (MvPowerSeries (Fin (9 + 3 * f_v)) R) :=
  Ideal.span {f | ∃ j : Fin (9 + 3 * f_v), j < m ∧ MvPowerSeries.X j = f}
theorem mem_flPriorVarIdeal_iff {R : Type*} [CommRing R] {f_v : ℕ} (m : Fin (9 + 3 * f_v))
    {f : MvPowerSeries (Fin (9 + 3 * f_v)) R} :
    f ∈ flPriorVarIdeal R m ↔ ∀ e : Fin (9 + 3 * f_v) →₀ ℕ,
      (∀ j : Fin (9 + 3 * f_v), j < m → e j = 0) → MvPowerSeries.coeff e f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · refine Submodule.span_induction ?_ (fun _ _ ↦ rfl)
      (fun p q _ _ hp hq e he ↦ by rw [map_add, hp e he, hq e he, add_zero]) ?_ hf
    · rintro _ ⟨j, hjm, rfl⟩ e he
      exact (MvPowerSeries.X_dvd_iff.mp dvd_rfl) e (he j hjm)
    · intro p q _ hq e he
      rw [smul_eq_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      have he2 : ∀ j : Fin (9 + 3 * f_v), j < m → uv.2 j = 0 := fun j hjm ↦ by
        have hsum := DFunLike.congr_fun huv j
        simp only [Finsupp.coe_add, Pi.add_apply, he j hjm] at hsum
        omega
      rw [hq uv.2 he2, mul_zero]
  · rw [eq_sum_X_mul_minVarPiece m.val f (fun e he ↦ hf e he)]
    exact Submodule.sum_mem _ fun j hj ↦ Ideal.mul_mem_right _ _
      (Ideal.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
theorem flVar_regular_mod_prior (R : Type*) [CommRing R] {f_v : ℕ} (m : Fin (9 + 3 * f_v)) :
    Ideal.Quotient.mk (flPriorVarIdeal R m) (MvPowerSeries.X m) ∈
      nonZeroDivisors (MvPowerSeries (Fin (9 + 3 * f_v)) R ⧸ flPriorVarIdeal R m) := by
  have hreg : ∀ g : MvPowerSeries (Fin (9 + 3 * f_v)) R,
      MvPowerSeries.X m * g ∈ flPriorVarIdeal R m → g ∈ flPriorVarIdeal R m := fun g hg ↦ by
    rw [mem_flPriorVarIdeal_iff] at hg ⊢
    intro e he
    have he' : ∀ j : Fin (9 + 3 * f_v), j < m →
        ((Finsupp.single m 1 + e : Fin (9 + 3 * f_v) →₀ ℕ) j) = 0 := fun j hjm ↦ by
      rw [Finsupp.add_apply, show (Finsupp.single m 1) j = 0 by simp [ne_of_gt hjm],
        zero_add, he j hjm]
    have h0 := hg (Finsupp.single m 1 + e) he'
    rwa [MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul] at h0
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun z hz ↦ Quotient.inductionOn' z (fun g hg ↦ ?_) hz,
    fun z hz ↦ Quotient.inductionOn' z (fun g hg ↦ ?_) hz⟩
  · change Ideal.Quotient.mk (flPriorVarIdeal R m) (MvPowerSeries.X m * g) = 0 at hg
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hreg g (Ideal.Quotient.eq_zero_iff_mem.mp hg))
  · change Ideal.Quotient.mk (flPriorVarIdeal R m) (g * MvPowerSeries.X m) = 0 at hg
    rw [mul_comm g (MvPowerSeries.X m)] at hg
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hreg g (Ideal.Quotient.eq_zero_iff_mem.mp hg))
theorem uniformizer_regular_mod_aug {R : Type*} [CommRing R] {f_v : ℕ} {ϖ : R}
    (hϖ : ϖ ∈ nonZeroDivisors R) :
    MvPowerSeries.C ϖ ∈ nonZeroDivisors (MvPowerSeries (Fin (9 + 3 * f_v)) R) ∧
      ∀ g : MvPowerSeries (Fin (9 + 3 * f_v)) R,
        MvPowerSeries.C ϖ * g ∈ flAugIdeal R f_v → g ∈ flAugIdeal R f_v :=
  ⟨MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff (by simpa using hϖ), fun g hg ↦ by
    rw [mem_flAugIdeal_iff, map_mul, MvPowerSeries.constantCoeff_C] at hg
    exact hϖ.1 (MvPowerSeries.constantCoeff g) hg⟩
theorem local_taylorWiles_dim (f_v : ℕ) : ((9 + 3 * f_v : ℕ) : ℤ) - 9 = 3 * (f_v : ℤ) := by
  push_cast
  ring
theorem global_taylorWiles_sum_dim {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    Fintype.card (Σ v : ι, Fin (9 + 3 * f v)) = 9 * Fintype.card ι + 3 * ∑ v : ι, f v ∧
      (∑ v : ι, ((9 + 3 * f v : ℕ) : ℤ)) - 9 * (Fintype.card ι : ℤ) = 3 * ∑ v : ι, (f v : ℤ) := by
  refine ⟨?_, ?_⟩
  · simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
    ring
  · push_cast
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul, ← Finset.mul_sum]
    ring
end PartIII_PowerSeriesLiftingRing
section PartIV_GroundRealizationsAndSharpness
/-- Regular diagonal divided Frobenius `diag(1, 2, 3)` over `ℚ` at inertial degree `2`. -/
def frobRatDeg2 : Fin 2 → Matrix.GeneralLinearGroup (Fin 3) ℚ := fun _ ↦
  { val := Matrix.diagonal ![1, 2, 3]
    inv := Matrix.diagonal ![1, 1 / 2, 1 / 3]
    val_inv := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
      fin_cases i
      all_goals norm_num
    inv_val := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
      fin_cases i
      all_goals norm_num }
/-- Trivial scalar divided Frobenius `I₃` over `ℚ` at inertial degree `2`. -/
def trivialFrobRatDeg2 : Fin 2 → Matrix.GeneralLinearGroup (Fin 3) ℚ := fun _ ↦ 1
/-- Non-scalar upper-triangular divided Frobenius over `ZMod 5` at inertial degree `2`. -/
def frobZMod5Deg2 : Fin 2 → Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) := fun _ ↦
  ⟨![![1, 1, 0], ![0, 2, 0], ![0, 0, 3]], ![![1, 2, 0], ![0, 3, 0], ![0, 0, 2]],
    by decide, by decide⟩
/-- Regular diagonal divided Frobenius `diag(1, 2, 4)` over `ZMod 7` at degree `3`. -/
def frobZMod7Deg3 : Fin 3 → Matrix.GeneralLinearGroup (Fin 3) (ZMod 7) := fun _ ↦
  ⟨Matrix.diagonal ![1, 2, 4], Matrix.diagonal ![1, 4, 2], by decide, by decide⟩
/-- Unimodular unipotent divided Frobenius in `GL₃(ℤ)` at inertial degree `2`. -/
def frobIntDeg2 : Fin 2 → Matrix.GeneralLinearGroup (Fin 3) ℤ := fun _ ↦
  ⟨![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]], ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]],
    by decide, by decide⟩
/-- Concrete integral series `1 + Z^{fr}_{0,1} + 3 Z^{fl}_{1,2}` in `15` variables over `ℤ`. -/
def intLiftSeriesDeg2 : MvPowerSeries (Fin (9 + 3 * 2)) ℤ :=
  MvPowerSeries.C 1 + flFrameVar ℤ 2 0 1 + MvPowerSeries.C 3 * flFlagVar ℤ (f_v := 2) 1 2
/-- Concrete rational series `2 + Z^{fr}_{2,0} - 5 Z^{fl}_{2,1}` in `18` variables over `ℚ`. -/
def ratLiftSeriesDeg3 : MvPowerSeries (Fin (9 + 3 * 3)) ℚ :=
  MvPowerSeries.C 2 + flFrameVar ℚ 3 2 0 - MvPowerSeries.C 5 * flFlagVar ℚ (f_v := 3) 2 1
theorem eval_rat_deg2 :
    Module.finrank ℚ ((Matrix (Fin 3) (Fin 3) ℚ × (Fin 2 → Matrix (Fin 3) (Fin 3) ℚ)) ⧸
        framedFlCoboundarySubmodule ℚ frobRatDeg2) = 15 ∧
      Module.finrank ℚ ((flAugIdeal ℚ 2).restrictScalars ℚ ⧸ flCotangentSubmodule ℚ 2) = 15 :=
  ⟨finrank_framedFlTangent ℚ frobRatDeg2, finrank_flCotangent ℚ 2⟩
theorem eval_zmod5_deg2 : Module.finrank (ZMod 5)
        ((Matrix (Fin 3) (Fin 3) (ZMod 5) × (Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 5))) ⧸
          framedFlCoboundarySubmodule (ZMod 5) frobZMod5Deg2) = 15 ∧
      IsDomain (MvPowerSeries (Fin (9 + 3 * 2)) (ZMod 5)) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨finrank_framedFlTangent (ZMod 5) frobZMod5Deg2, isDomain_flPowerSeries (ZMod 5) 2⟩
theorem eval_zmod7_deg3 : Module.finrank (ZMod 7)
        ((Matrix (Fin 3) (Fin 3) (ZMod 7) × (Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 7))) ⧸
          framedFlCoboundarySubmodule (ZMod 7) frobZMod7Deg3) = 18 ∧
      Module.finrank (ZMod 7) ((flAugIdeal (ZMod 7) 3).restrictScalars (ZMod 7) ⧸
        flCotangentSubmodule (ZMod 7) 3) = 18 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨finrank_framedFlTangent (ZMod 7) frobZMod7Deg3, finrank_flCotangent (ZMod 7) 3⟩
theorem eval_int_deg2 : Function.Injective (framedFlCoboundary ℤ frobIntDeg2) ∧
      IsDomain (MvPowerSeries (Fin (9 + 3 * 2)) ℤ) :=
  ⟨framedFlCoboundary_injective ℤ frobIntDeg2, isDomain_flPowerSeries ℤ 2⟩
theorem coeff_intLiftSeriesDeg2 : MvPowerSeries.constantCoeff intLiftSeriesDeg2 = 1 ∧
      MvPowerSeries.coeff (Finsupp.single (flVarIndexEquiv 2 (Sum.inr (1, 2))) 1)
        intLiftSeriesDeg2 = 3 ∧
      intLiftSeriesDeg2 ∈ nonZeroDivisors (MvPowerSeries (Fin (9 + 3 * 2)) ℤ) := by
  have hconst : MvPowerSeries.constantCoeff intLiftSeriesDeg2 = 1 := by
    simp [intLiftSeriesDeg2, flFrameVar, flFlagVar]
  refine ⟨hconst, ?_, MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff ?_⟩
  · have hne : flVarIndexEquiv 2 (Sum.inr (1, 2)) ≠ flVarIndexEquiv 2 (Sum.inl (0, 1)) :=
      fun h ↦ Sum.inr_ne_inl ((flVarIndexEquiv 2).injective h)
    have h1 : MvPowerSeries.coeff (Finsupp.single (flVarIndexEquiv 2 (Sum.inr (1, 2))) 1)
        (MvPowerSeries.C 1 : MvPowerSeries (Fin (9 + 3 * 2)) ℤ) = 0 :=
      MvPowerSeries.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero) 1
    have h2 : MvPowerSeries.coeff (Finsupp.single (flVarIndexEquiv 2 (Sum.inr (1, 2))) 1)
        (flFrameVar ℤ 2 0 1) = 0 := by
      rw [flFrameVar, MvPowerSeries.coeff_index_single_X, ite_eq_right hne]
    rw [intLiftSeriesDeg2, map_add, map_add, h1, h2, zero_add, zero_add, MvPowerSeries.coeff_C_mul,
      flFlagVar, MvPowerSeries.coeff_index_single_self_X, mul_one]
  · rw [hconst]
    exact Submonoid.one_mem _
theorem coeff_ratLiftSeriesDeg3 : MvPowerSeries.constantCoeff ratLiftSeriesDeg3 = 2 ∧
      MvPowerSeries.coeff (Finsupp.single (flVarIndexEquiv 3 (Sum.inl (2, 0))) 1)
        ratLiftSeriesDeg3 = 1 ∧
      ratLiftSeriesDeg3 ∈ nonZeroDivisors (MvPowerSeries (Fin (9 + 3 * 3)) ℚ) := by
  have hconst : MvPowerSeries.constantCoeff ratLiftSeriesDeg3 = 2 := by
    simp [ratLiftSeriesDeg3, flFrameVar, flFlagVar]
  refine ⟨hconst, ?_, MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff ?_⟩
  · have hne : flVarIndexEquiv 3 (Sum.inl (2, 0)) ≠ flVarIndexEquiv 3 (Sum.inr (2, 1)) :=
      fun h ↦ Sum.inl_ne_inr ((flVarIndexEquiv 3).injective h)
    have h1 : MvPowerSeries.coeff (Finsupp.single (flVarIndexEquiv 3 (Sum.inl (2, 0))) 1)
        (MvPowerSeries.C 2 : MvPowerSeries (Fin (9 + 3 * 3)) ℚ) = 0 :=
      MvPowerSeries.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero) 2
    have h2 : MvPowerSeries.coeff (Finsupp.single (flVarIndexEquiv 3 (Sum.inl (2, 0))) 1)
        (flFlagVar ℚ (f_v := 3) 2 1) = 0 := by
      rw [flFlagVar, MvPowerSeries.coeff_index_single_X, ite_eq_right hne]
    rw [ratLiftSeriesDeg3, map_sub, map_add, h1, MvPowerSeries.coeff_C_mul, h2]
    simp [flFrameVar]
  · rw [hconst, mem_nonZeroDivisors_iff_ne_zero]
    norm_num
theorem sharpness_unframed_dim_jumps : Module.finrank ℚ
        ((Fin 2 → Matrix (Fin 3) (Fin 3) ℚ) ⧸ flCoboundarySubmodule ℚ trivialFrobRatDeg2) = 12 ∧
      Module.finrank ℚ
        ((Fin 2 → Matrix (Fin 3) (Fin 3) ℚ) ⧸ flCoboundarySubmodule ℚ frobRatDeg2) = 9 ∧
      Module.finrank ℚ ((Matrix (Fin 3) (Fin 3) ℚ × (Fin 2 → Matrix (Fin 3) (Fin 3) ℚ)) ⧸
          framedFlCoboundarySubmodule ℚ trivialFrobRatDeg2) =
      Module.finrank ℚ ((Matrix (Fin 3) (Fin 3) ℚ × (Fin 2 → Matrix (Fin 3) (Fin 3) ℚ)) ⧸
          framedFlCoboundarySubmodule ℚ frobRatDeg2) := by
  have htriv : Module.finrank ℚ (flHomSubmodule ℚ trivialFrobRatDeg2) = 6 := by
    let eTriv : flHomSubmodule ℚ trivialFrobRatDeg2 ≃ₗ[ℚ] upperBorel3 ℚ :=
      { toFun := fun B ↦ B.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun M ↦ ⟨fun _ ↦ M, funext fun _ ↦ by simp [flDifferential, trivialFrobRatDeg2]⟩
        left_inv := fun B ↦ Subtype.ext <| funext fun i ↦ by
          fin_cases i
          · rfl
          · apply Subtype.ext
            have h0 := congr_fun B.2 0
            change (B.1 1).1 - 1 * (B.1 0).1 * 1 = 0 at h0
            rw [Matrix.one_mul, Matrix.mul_one, sub_eq_zero] at h0
            exact h0.symm
        right_inv := fun _ ↦ rfl }
    rw [LinearEquiv.finrank_eq eTriv, finrank_upperBorel3]
  have hreg : Module.finrank ℚ (flHomSubmodule ℚ frobRatDeg2) = 3 := by
    let eReg : flHomSubmodule ℚ frobRatDeg2 ≃ₗ[ℚ] (Fin 3 → ℚ) :=
      { toFun := fun B i ↦ (B.1 0).1 i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun d ↦
          ⟨fun _ ↦ ⟨Matrix.diagonal d, fun _ _ hrs ↦ Matrix.diagonal_apply_ne' d (ne_of_lt hrs)⟩,
            funext fun _ ↦ by
              change Matrix.diagonal d - Matrix.diagonal ![1, 2, 3] * Matrix.diagonal d *
                Matrix.diagonal ![1, 1 / 2, 1 / 3] = 0
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
              refine congr_arg Matrix.diagonal (funext fun j ↦ ?_)
              fin_cases j
              all_goals simp
              all_goals linarith⟩
        left_inv := fun B ↦ by
          have h0 := congr_fun B.2 0
          have h1 := congr_fun B.2 1
          change (B.1 1).1 - Matrix.diagonal ![1, 2, 3] * (B.1 0).1 *
            Matrix.diagonal ![1, 1 / 2, 1 / 3] = 0 at h0
          change (B.1 0).1 - Matrix.diagonal ![1, 2, 3] * (B.1 1).1 *
            Matrix.diagonal ![1, 1 / 2, 1 / 3] = 0 at h1
          rw [sub_eq_zero] at h0 h1
          apply Subtype.ext
          ext i r s
          have e0 := congr_fun (congr_fun h0 r) s
          have e1 := congr_fun (congr_fun h1 r) s
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at e0 e1
          fin_cases i
          all_goals fin_cases r
          all_goals fin_cases s
          all_goals simp [Matrix.diagonal] at e0 e1 ⊢
          all_goals dsimp at *
          all_goals linarith
        right_inv := fun _ ↦ funext fun _ ↦ by simp [Matrix.diagonal] }
    rw [LinearEquiv.finrank_eq eReg, Module.finrank_fin_fun]
  exact ⟨by rw [finrank_flExtOne_eq_add_flHom, htriv],
    by rw [finrank_flExtOne_eq_add_flHom, hreg],
    by rw [finrank_framedFlTangent, finrank_framedFlTangent]⟩
/-- Block `(2, 1)` upper-parabolic `3 × 3` submodule for colliding Hodge weights `(0, 0, 1)`. -/
def parabolicTwoOne3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | M 2 0 = 0 ∧ M 2 1 = 0}
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' _ {_} hA := ⟨by simp [hA.1], by simp [hA.2]⟩
@[scoped simp] theorem mem_parabolicTwoOne3_iff {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} : M ∈ parabolicTwoOne3 R ↔ M 2 0 = 0 ∧ M 2 1 = 0 := Iff.rfl
/-- Framed gauge coboundary on `parabolicTwoOne3` for colliding Hodge weights `(0, 0, 1)`. -/
def collidingCoboundary (R : Type*) [CommRing R] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) R) : (Fin f_v → parabolicTwoOne3 R) →ₗ[R]
      Matrix (Fin 3) (Fin 3) R × (Fin f_v → Matrix (Fin 3) (Fin 3) R) where
  toFun P := ((P ⟨0, NeZero.pos f_v⟩).1,
    fun i ↦ (P (frobShift f_v i)).1 - (Φ₀ i).val * (P i).1 * ((Φ₀ i)⁻¹).val)
  map_add' _ _ := Prod.ext rfl <| funext fun _ ↦ Matrix.ext fun _ _ ↦ by
    simp only [Prod.snd_add, Pi.add_apply, Submodule.coe_add, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_add, Matrix.add_mul]
    ring
  map_smul' _ _ := Prod.ext rfl <| funext fun _ ↦ Matrix.ext fun _ _ ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
    ring
theorem sharpness_colliding_weights_drop (k : Type*) [Field k] {f_v : ℕ} [NeZero f_v]
    (Φ₀ : Fin f_v → Matrix.GeneralLinearGroup (Fin 3) k) :
    Module.finrank k ((Matrix (Fin 3) (Fin 3) k × (Fin f_v → Matrix (Fin 3) (Fin 3) k)) ⧸
        LinearMap.range (collidingCoboundary k Φ₀)) = 9 + 2 * f_v ∧
      Module.finrank k ((Matrix (Fin 3) (Fin 3) k × (Fin f_v → Matrix (Fin 3) (Fin 3) k)) ⧸
        LinearMap.range (collidingCoboundary k Φ₀)) <
      Module.finrank k ((Matrix (Fin 3) (Fin 3) k × (Fin f_v → Matrix (Fin 3) (Fin 3) k)) ⧸
        framedFlCoboundarySubmodule k Φ₀) := by
  let ePar : parabolicTwoOne3 k ≃ₗ[k] (Fin 7 → k) :=
    { toFun := fun P ↦ ![P.1 0 0, P.1 0 1, P.1 0 2, P.1 1 0, P.1 1 1, P.1 1 2, P.1 2 2]
      map_add' := fun _ _ ↦ funext fun j ↦ by
        fin_cases j
        all_goals rfl
      map_smul' := fun _ _ ↦ funext fun j ↦ by
        fin_cases j
        all_goals rfl
      invFun := fun v ↦ ⟨![![v 0, v 1, v 2], ![v 3, v 4, v 5], ![0, 0, v 6]], ⟨rfl, rfl⟩⟩
      left_inv := fun P ↦ Subtype.ext <| Matrix.ext fun r s ↦ by
        fin_cases r
        all_goals fin_cases s
        all_goals first | rfl | exact P.2.1.symm | exact P.2.2.symm
      right_inv := fun _ ↦ funext fun j ↦ by
        fin_cases j
        all_goals rfl }
  have hpar : Module.finrank k (Fin f_v → parabolicTwoOne3 k) = 7 * f_v := by
    rw [Module.finrank_pi_fintype, LinearEquiv.finrank_eq ePar]
    simp [mul_comm]
  have hinj : Function.Injective (collidingCoboundary k Φ₀) := fun P₁ P₂ h ↦ by
    suffices hzero : P₁ - P₂ = 0 from sub_eq_zero.mp hzero
    have hP : collidingCoboundary k Φ₀ (P₁ - P₂) = 0 := by rw [map_sub, h, sub_self]
    have hind : ∀ n : ℕ, ∀ hn : n < f_v, ((P₁ - P₂) ⟨n, hn⟩).1 = 0 := fun n ↦ by
      induction n with
      | zero => exact fun _ ↦ congr_arg Prod.fst hP
      | succ m ih =>
        intro hm1
        have hm : m < f_v := Nat.lt_of_succ_lt hm1
        have hstep := congr_fun (congr_arg Prod.snd hP) ⟨m, hm⟩
        change ((P₁ - P₂) (frobShift f_v ⟨m, hm⟩)).1 -
          (Φ₀ ⟨m, hm⟩).val * ((P₁ - P₂) ⟨m, hm⟩).1 * ((Φ₀ ⟨m, hm⟩)⁻¹).val = 0 at hstep
        rwa [show frobShift f_v ⟨m, hm⟩ = ⟨m + 1, hm1⟩ from Fin.ext (Nat.mod_eq_of_lt hm1),
          ih hm, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hstep
    exact funext fun i ↦ Subtype.ext (hind i.val i.isLt)
  have htot : Module.finrank k
      (Matrix (Fin 3) (Fin 3) k × (Fin f_v → Matrix (Fin 3) (Fin 3) k)) = 9 + 9 * f_v := by
    rw [Module.finrank_prod, finrank_flOneCochain]
    simp [Module.finrank_matrix]
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (collidingCoboundary k Φ₀))
  rw [htot, LinearMap.finrank_range_of_inj hinj, hpar] at hq
  have hdim : Module.finrank k ((Matrix (Fin 3) (Fin 3) k × (Fin f_v → Matrix (Fin 3) (Fin 3) k)) ⧸
      LinearMap.range (collidingCoboundary k Φ₀)) = 9 + 2 * f_v := by omega
  refine ⟨hdim, ?_⟩
  rw [hdim, finrank_framedFlTangent]
  have := NeZero.pos f_v
  omega
theorem sharpness_ext2_obstruction :
    RingHom.ker (ZMod.castHom (⟨3, rfl⟩ : 9 ∣ 27) (ZMod 9)) ^ 2 = ⊥ ∧
      ∃ Φbar Ψbar : Matrix.GeneralLinearGroup (Fin 3) (ZMod 9), Φbar * Ψbar = Ψbar * Φbar ∧
        ¬ ∃ Φ₁ Ψ₁ : Matrix.GeneralLinearGroup (Fin 3) (ZMod 27), Φ₁ * Ψ₁ = Ψ₁ * Φ₁ ∧
          (Matrix.GeneralLinearGroup.map (ZMod.castHom (⟨3, rfl⟩ : 9 ∣ 27) (ZMod 9)) Φ₁,
            Matrix.GeneralLinearGroup.map (ZMod.castHom (⟨3, rfl⟩ : 9 ∣ 27) (ZMod 9)) Ψ₁) =
            (Φbar, Ψbar) := by
  let π : ZMod 27 →+* ZMod 9 := ZMod.castHom (⟨3, rfl⟩ : 9 ∣ 27) (ZMod 9)
  have h9 : ∀ x : ZMod 27, π x = 0 → ∃ k : ZMod 27, x = 9 * k := fun x hx ↦ by
    have h0 : ((x.val : ℕ) : ZMod 9) = 0 := by
      rw [← map_natCast π, ZMod.natCast_zmod_val]
      exact hx
    rcases (ZMod.natCast_eq_zero_iff x.val 9).mp h0 with ⟨k, hk⟩
    exact ⟨(k : ZMod 27), by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul, Nat.cast_ofNat]⟩
  have hsq : RingHom.ker π ^ 2 = ⊥ := by
    rw [eq_bot_iff, sq]
    refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
    rcases h9 a ha with ⟨ka, rfl⟩
    rcases h9 b hb with ⟨kb, rfl⟩
    rw [Submodule.mem_bot, show (9 * ka) * (9 * kb) = (81 : ZMod 27) * (ka * kb) by ring,
      show (81 : ZMod 27) = 0 by decide, zero_mul]
  let Φbar : Matrix.GeneralLinearGroup (Fin 3) (ZMod 9) :=
    ⟨![![1, 3, 0], ![0, 1, 0], ![0, 0, 1]], ![![1, 6, 0], ![0, 1, 0], ![0, 0, 1]],
      by decide, by decide⟩
  let Ψbar : Matrix.GeneralLinearGroup (Fin 3) (ZMod 9) :=
    ⟨![![1, 0, 0], ![0, 1, 3], ![0, 0, 1]], ![![1, 0, 0], ![0, 1, 6], ![0, 0, 1]],
      by decide, by decide⟩
  refine ⟨hsq, Φbar, Ψbar, Units.ext (by decide), ?_⟩
  rintro ⟨Φ₁, Ψ₁, hcomm₁, hpair⟩
  let P₀ : Matrix (Fin 3) (Fin 3) (ZMod 27) := ![![1, 3, 0], ![0, 1, 0], ![0, 0, 1]]
  let Q₀ : Matrix (Fin 3) (Fin 3) (ZMod 27) := ![![1, 0, 0], ![0, 1, 3], ![0, 0, 1]]
  have hmod : ∀ (U : Matrix.GeneralLinearGroup (Fin 3) (ZMod 27))
      (Ubar : Matrix.GeneralLinearGroup (Fin 3) (ZMod 9)) (M₀ : Matrix (Fin 3) (Fin 3) (ZMod 27)),
      Matrix.GeneralLinearGroup.map π U = Ubar → M₀.map π = Ubar.val →
      ∀ r s, ∃ k : ZMod 27, U.val r s = M₀ r s + 9 * k := fun U Ubar M₀ hU hM₀ r s ↦ by
    have hm := congr_fun (congr_fun
      (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 3) _ ↦ u.val) hU) r) s
    change π (U.val r s) = Ubar.val r s at hm
    have hzero : π (U.val r s - M₀ r s) = 0 := by
      rw [map_sub, hm, ← congr_fun (congr_fun hM₀ r) s, Matrix.map_apply, sub_self]
    rcases h9 (U.val r s - M₀ r s) hzero with ⟨k, hk⟩
    exact ⟨k, eq_add_of_sub_eq' hk⟩
  choose A hA' using hmod Φ₁ Φbar P₀ (congr_arg Prod.fst hpair) (by decide)
  choose B hB' using hmod Ψ₁ Ψbar Q₀ (congr_arg Prod.snd hpair) (by decide)
  have heq : (Φ₁.val * Ψ₁.val - Ψ₁.val * Φ₁.val) 0 2 = 0 := by
    have hc := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 3) _ ↦ u.val) hcomm₁
    change Φ₁.val * Ψ₁.val = Ψ₁.val * Φ₁.val at hc
    rw [hc, sub_self, Matrix.zero_apply]
  have hid : (Φ₁.val * Ψ₁.val - Ψ₁.val * Φ₁.val) 0 2 =
      9 + (27 : ZMod 27) * (B 1 2 + A 0 1 + 3 * A 0 0 * B 0 2 + 3 * A 0 1 * B 1 2 +
        3 * A 0 2 * B 2 2 - 3 * B 0 0 * A 0 2 - 3 * B 0 1 * A 1 2 - 3 * B 0 2 * A 2 2) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, hA', hB', P₀, Q₀,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [show (27 : ZMod 27) = 0 by decide, zero_mul, add_zero] at hid
  exact absurd (hid.symm.trans heq) (by decide)
theorem sharpness_nonreduced_nilpotent {f_v : ℕ} [NeZero f_v] :
    nilradical (MvPowerSeries (Fin (9 + 3 * f_v)) ℚ ⧸
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (9 + 3 * f_v)) ℚ) ^ 2}) ≠ ⊥ := by
  set I := Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (9 + 3 * f_v)) ℚ) ^ 2}
  intro hbot
  have hz_nil : Ideal.Quotient.mk I (MvPowerSeries.X 0) ∈
      nilradical (MvPowerSeries (Fin (9 + 3 * f_v)) ℚ ⧸ I) :=
    ⟨2, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)⟩
  rw [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    MvPowerSeries.X_pow_dvd_iff] at hz_nil
  have h1 := hz_nil (Finsupp.single 0 1) (by simp)
  simp at h1
theorem sharpness_nodal_zero_divisors {f_v : ℕ} [NeZero f_v] :
    ∃ z₀ z₁ : MvPowerSeries (Fin (9 + 3 * f_v)) ℚ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin (9 + 3 * f_v)) ℚ)},
      z₀ ≠ 0 ∧ z₁ ≠ 0 ∧ z₀ * z₁ = 0 := by
  have hne01 : (0 : Fin (9 + 3 * f_v)) ≠ 1 := fun h ↦ by
    have hv := congr_arg Fin.val h
    change 0 = 1 % (9 + 3 * f_v) at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  set I :=
    Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin (9 + 3 * f_v)) ℚ)}
  have hnot : ∀ (i j : Fin (9 + 3 * f_v)), i ≠ j →
      (∀ g : MvPowerSeries (Fin (9 + 3 * f_v)) ℚ,
        MvPowerSeries.X j ∣ MvPowerSeries.X 0 * MvPowerSeries.X 1 * g) →
      Ideal.Quotient.mk I (MvPowerSeries.X i) ≠ 0 := fun i j hij hdvd hz ↦ by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz) with ⟨g, hg⟩
    have hc := congr_arg (MvPowerSeries.coeff (Finsupp.single i 1)) hg
    rw [(MvPowerSeries.X_dvd_iff.mp (hdvd g)) (Finsupp.single i 1)
      (Finsupp.single_eq_of_ne hij.symm), MvPowerSeries.coeff_index_single_self_X] at hc
    exact one_ne_zero hc
  exact ⟨Ideal.Quotient.mk I (MvPowerSeries.X 0), Ideal.Quotient.mk I (MvPowerSeries.X 1),
    hnot 0 1 hne01 (fun g ↦ ⟨MvPowerSeries.X 0 * g, by ring⟩),
    hnot 1 0 hne01.symm (fun g ↦ ⟨MvPowerSeries.X 1 * g, by ring⟩),
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)⟩
end PartIV_GroundRealizationsAndSharpness
end NumberTheory.GaloisDeformation.SmoothCrystalGl3
end
