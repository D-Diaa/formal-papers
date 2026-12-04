module

public import PaperLib.AlgebraicGeometry.Scheme.HolonomicDModule.BernsteinSatoMilnor

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative Ring `V`-Filtration, Indicial `b`-Functions, Uniqueness, and Malgrange Graph

Kashiwara–Malgrange `V`-filtrations and Malgrange's graph embedding over `WeylAlgebra` under
standard Lean axioms.

## Main definitions
- `PaperLib.WeylAlgebra.vRingFiltrationZero`, `PaperLib.WeylAlgebra.vIndicialIdeal`,
  `PaperLib.WeylAlgebra.vBFunction`, `PaperLib.WeylAlgebra.IsGoodVFiltration`,
  `PaperLib.WeylAlgebra.MalgrangeGraph`, `PaperLib.WeylAlgebra.MalgrangeCyclicModule`.
## Main results
- `PaperLib.WeylAlgebra.vRingFiltration_mul_le`,
  `PaperLib.WeylAlgebra.existsUnique_kashiwaraMalgrange_of_good`,
  `PaperLib.WeylAlgebra.vBFunction_cyclicMalgrange_dvd`,
  `PaperLib.WeylAlgebra.vBFunction_cyclicMalgrange_X_zero`.
## References
* M. Kashiwara, *Vanishing cycle sheaves*, LNM **1016**, 1983.
* B. Malgrange, *Polynômes de Bernstein–Sato et cohomologie évanescente*, Astérisque **101**, 1983.
-/

public section
open WeylAlgebra
open scoped Polynomial
namespace PaperLib.WeylAlgebra
/-! ### 1. Multiplicative Ring `V`-Filtration, Euler Commutation, and `V_0(D)` -/
private def vXWeight {α : Type*} : α ⊕ Unit → ℤ | Sum.inl _ => 0 | Sum.inr () => -1
private def vDWeight {α : Type*} : α ⊕ Unit → ℤ | Sum.inl _ => 0 | Sum.inr () => 1
private lemma vOrderWeight_eq {α : Type*} (γ δ : α ⊕ Unit →₀ ℕ) :
    vOrderWeight γ δ = (δ (Sum.inr ()) : ℤ) - (γ (Sum.inr ()) : ℤ) := rfl
private lemma vRing_map_mem {R α N : Type*} [CommRing R] [AddCommMonoid N] [Module R N] {l : ℤ}
    (f : WeylAlgebra R (α ⊕ Unit) →ₗ[R] N) {S : Submodule R N}
    (hb : ∀ γ δ, vOrderWeight γ δ ≤ l → f (XMonomial R γ * DMonomial R δ) ∈ S)
    {w : WeylAlgebra R (α ⊕ Unit)} (hw : w ∈ vRingFiltration R α l) : f w ∈ S :=
  (Submodule.map_le_iff_le_comap.mpr <| by
    rw [vRingFiltration_def, Submodule.span_le]; rintro _ ⟨γ, δ, h, rfl⟩; exact hb γ δ h)
    (Submodule.mem_map_of_mem hw)
private lemma finsupp_act_mem {R α N : Type*} [CommRing R] [AddCommMonoid N] [Module R N]
    [Module (WeylAlgebra R (α ⊕ Unit)) N] {V : ℤ → Submodule R N}
    (hm : ∀ {a b : ℤ}, a ≤ b → V a ≤ V b) (gen : α ⊕ Unit → WeylAlgebra R (α ⊕ Unit))
    (mon : (α ⊕ Unit →₀ ℕ) → WeylAlgebra R (α ⊕ Unit)) (h0 : mon 0 = 1)
    (hadd : ∀ μ ν, mon (μ + ν) = mon μ * mon ν)
    (hsing : ∀ j d, mon (Finsupp.single j d) = gen j ^ d) (w : α ⊕ Unit → ℤ)
    (hw0 : ∀ i, w (Sum.inl i) = 0) (c : ℤ) (hw1 : w (Sum.inr ()) = c)
    (hgen : ∀ j {l y}, y ∈ V l → gen j • y ∈ V (l + w j)) (μ : α ⊕ Unit →₀ ℕ) {l : ℤ} {x : N}
    (hx : x ∈ V l) : mon μ • x ∈ V (l + (μ (Sum.inr ()) : ℤ) * c) := by classical
  have hpow (j) (d : ℕ) {l y} (hy : y ∈ V l) : gen j ^ d • y ∈ V (l + d * w j) := by
    induction d with | zero => simpa using hy | succ d ih =>
      rw [pow_succ', mul_smul]; exact hm (by push_cast; ring_nf; rfl) (hgen j ih)
  induction μ using Finsupp.induction generalizing l x with
  | zero => simpa [h0] using hx
  | single_add j d μ' _ _ ih =>
    rw [hadd, hsing, mul_smul]; refine hm (le_of_eq ?_) (hpow j d (ih hx))
    rcases j with i | ⟨⟨⟩⟩ <;> [simp [hw0 i, Finsupp.add_apply];
      (simp only [hw1, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add]; ring)]
private lemma vRing_smul_mem {R α N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Module (WeylAlgebra R (α ⊕ Unit)) N] [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) N]
    {V : ℤ → Submodule R N} (hm : ∀ {a b : ℤ}, a ≤ b → V a ≤ V b)
    (hX : ∀ (j : α ⊕ Unit) {l y}, y ∈ V l → X R j • y ∈ V (l + vXWeight j))
    (hD : ∀ (j : α ⊕ Unit) {l y}, y ∈ V l → D R j • y ∈ V (l + vDWeight j)) {m k : ℤ}
    {p : WeylAlgebra R (α ⊕ Unit)} {x : N} (hp : p ∈ vRingFiltration R α m) (hx : x ∈ V k) :
    p • x ∈ V (k + m) := by
  refine vRing_map_mem (R := R) (α := α) ((LinearMap.toSpanSingleton
    (WeylAlgebra R (α ⊕ Unit)) N x).restrictScalars R) (fun γ δ hle ↦ ?_) hp
  have hD' := finsupp_act_mem hm (D R) (DMonomial R) (DMonomial_zero R) (DMonomial_add R)
    (DMonomial_single R) vDWeight (fun _ ↦ rfl) 1 rfl hD δ hx
  have hX' := finsupp_act_mem hm (X R) (XMonomial R) (XMonomial_zero R) (XMonomial_add R)
    (XMonomial_single R) vXWeight (fun _ ↦ rfl) (-1) rfl hX γ hD'
  change (XMonomial R γ * DMonomial R δ) • x ∈ V (k + m); rw [mul_smul, vOrderWeight_eq] at *
  exact hm (by omega) hX'
private lemma X_mul_mem_vRingFiltration {R α : Type*} [CommRing R] (j : α ⊕ Unit) {l : ℤ}
    {v : WeylAlgebra R (α ⊕ Unit)} (hv : v ∈ vRingFiltration R α l) :
    X R j * v ∈ vRingFiltration R α (l + vXWeight j) := by
  refine vRing_map_mem (R := R) (α := α) (LinearMap.mulLeft R (X R j)) (fun γ δ hle ↦ ?_) hv
  change X R j * (XMonomial R γ * DMonomial R δ) ∈ vRingFiltration R α (l + vXWeight j)
  rw [← mul_assoc, ← XMonomial_single_one, ← XMonomial_add, add_comm (Finsupp.single j 1) γ]
  refine XMonomial_mul_DMonomial_mem_vRingFiltration ?_
  rcases j with _ | ⟨⟨⟩⟩ <;> simp [vOrderWeight_eq, vXWeight] at hle ⊢ <;> omega
private lemma D_mul_mem_vRingFiltration {R α : Type*} [CommRing R] (j : α ⊕ Unit) {l : ℤ}
    {v : WeylAlgebra R (α ⊕ Unit)} (hv : v ∈ vRingFiltration R α l) :
    D R j * v ∈ vRingFiltration R α (l + vDWeight j) := by
  refine vRing_map_mem (R := R) (α := α) (LinearMap.mulLeft R (D R j)) (fun γ δ hle ↦ ?_) hv
  have hDX : D R j * XMonomial R γ = XMonomial R γ * D R j +
      (γ j : R) • XMonomial R (γ - Finsupp.single j 1) := by
    rw [← one_smul R (XMonomial R γ), ← ofMvPolynomialX_monomial, D_mul_ofMvPolynomialX,
      MvPolynomial.pderiv_monomial, ofMvPolynomialX_monomial, one_smul, ofMvPolynomialX_monomial,
      one_mul]
  change D R j * (XMonomial R γ * DMonomial R δ) ∈ vRingFiltration R α (l + vDWeight j)
  rw [← mul_assoc, hDX, add_mul, mul_assoc, show D R j * DMonomial R δ = DMonomial R
      (δ + Finsupp.single j 1) by rw [add_comm, DMonomial_add, DMonomial_single_one],
    smul_mul_assoc]
  refine Submodule.add_mem _ (XMonomial_mul_DMonomial_mem_vRingFiltration (by
    rcases j with _ | ⟨⟨⟩⟩ <;> simp [vOrderWeight_eq, vDWeight] at hle ⊢ <;> omega)) ?_
  by_cases hγ : γ j = 0; · simp [hγ]
  refine Submodule.smul_mem _ _ (XMonomial_mul_DMonomial_mem_vRingFiltration ?_)
  have hγ_pos := Nat.pos_of_ne_zero hγ
  rcases j with _ | ⟨⟨⟩⟩ <;> simp [vOrderWeight_eq, vDWeight, Finsupp.tsub_apply] at hle ⊢ <;> omega
/-- Multiplicativity of the ring `V`-filtration: `V_k(D) * V_l(D) ≤ V_{k + l}(D)`. -/
theorem vRingFiltration_mul_le (R α : Type*) [CommRing R] (k l : ℤ) :
    vRingFiltration R α k * vRingFiltration R α l ≤ vRingFiltration R α (k + l) := by
  rw [Submodule.mul_le]; intro u hu v hv; exact add_comm l k ▸ vRing_smul_mem
    vRingFiltration_mono (fun j {_ _} hw ↦ X_mul_mem_vRingFiltration j hw)
    (fun j {_ _} hw ↦ D_mul_mem_vRingFiltration j hw) hu hv
theorem mul_mem_vRingFiltration {R α : Type*} [CommRing R] {k l : ℤ}
    {p q : WeylAlgebra R (α ⊕ Unit)} (hp : p ∈ vRingFiltration R α k)
    (hq : q ∈ vRingFiltration R α l) : p * q ∈ vRingFiltration R α (k + l) :=
  vRingFiltration_mul_le R α k l (Submodule.mul_mem_mul hp hq)
theorem exists_mem_vRingFiltration (R α : Type*) [CommRing R] (w : WeylAlgebra R (α ⊕ Unit)) :
    ∃ k : ℤ, w ∈ vRingFiltration R α k :=
  induction_on w (fun r ↦ ⟨0, Algebra.algebraMap_eq_smul_one (A := WeylAlgebra R (α ⊕ Unit)) r ▸
      Submodule.smul_mem _ r (one_mem_vRingFiltration_zero R α)⟩)
    (fun | Sum.inl i => ⟨0, X_inl_mem_vRingFiltration_zero R α i⟩
         | Sum.inr () => ⟨-1, X_inr_mem_vRingFiltration_neg_one R α⟩)
    (fun | Sum.inl i => ⟨0, D_inl_mem_vRingFiltration_zero R α i⟩
         | Sum.inr () => ⟨1, D_inr_mem_vRingFiltration_one R α⟩)
    (fun _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨max k₁ k₂, Submodule.add_mem _ (vRingFiltration_mono
      (le_max_left _ _) hk₁) (vRingFiltration_mono (le_max_right _ _) hk₂)⟩)
    fun _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, mul_mem_vRingFiltration hk₁ hk₂⟩
/-- Level `-1` of `vRingFiltration` equals left multiples `t * V_0(D)`. -/
theorem vRingFiltration_neg_one_eq_X_inr_mul (R α : Type*) [CommRing R] :
    vRingFiltration R α (-1) =
      (vRingFiltration R α 0).map (LinearMap.mulLeft R (X R (Sum.inr () : α ⊕ Unit))) := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr fun p hp ↦ by
    simpa using mul_mem_vRingFiltration (X_inr_mem_vRingFiltration_neg_one R α) hp)
  rw [vRingFiltration_def, Submodule.span_le]; rintro _ ⟨γ, δ, hle, rfl⟩
  rw [vOrderWeight_eq] at hle; let γ' : α ⊕ Unit →₀ ℕ := γ - Finsupp.single (Sum.inr ()) 1
  have hγ : γ = Finsupp.single (Sum.inr ()) 1 + γ' := by
    ext j; rw [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hj : j = Sum.inr () <;> [ (subst hj; simp; omega); simp [hj] ]
  refine ⟨XMonomial R γ' * DMonomial R δ, XMonomial_mul_DMonomial_mem_vRingFiltration (by
    simp [γ', vOrderWeight_eq]; omega), ?_⟩
  change X R (Sum.inr ()) * (XMonomial R γ' * DMonomial R δ) = XMonomial R γ * DMonomial R δ
  rw [← mul_assoc, ← XMonomial_single_one, ← XMonomial_add, ← hγ]
private lemma monomial_mul_eulerOp_inr {R α : Type*} [CommRing R]
    (gen : α ⊕ Unit → WeylAlgebra R (α ⊕ Unit)) (mon : (α ⊕ Unit →₀ ℕ) → WeylAlgebra R (α ⊕ Unit))
    (h0 : mon 0 = 1) (hadd : ∀ μ ν, mon (μ + ν) = mon μ * mon ν)
    (hsing : ∀ j d, mon (Finsupp.single j d) = gen j ^ d) (c : ℤ)
    (hinl : ∀ (i : α) (d : ℕ), Commute (gen (Sum.inl i) ^ d) (eulerOp R (Sum.inr () : α ⊕ Unit)))
    (hinr : ∀ d : ℕ, gen (Sum.inr ()) ^ d * eulerOp R (Sum.inr () : α ⊕ Unit) = (eulerOp R
      (Sum.inr () : α ⊕ Unit) + algebraMap R _ ((c * (d : ℤ) : ℤ) : R)) * gen (Sum.inr ()) ^ d)
    (μ : α ⊕ Unit →₀ ℕ) : mon μ * eulerOp R (Sum.inr () : α ⊕ Unit) = (eulerOp R (Sum.inr () :
      α ⊕ Unit) + algebraMap R _ ((c * (μ (Sum.inr ()) : ℤ) : ℤ) : R)) * mon μ := by classical
  induction μ using Finsupp.induction with
  | zero => simp [h0]
  | single_add j d μ' _ _ ih =>
    rw [hadd, hsing, mul_assoc, ih]; rcases j with i | ⟨⟨⟩⟩
    · rw [← mul_assoc, ((hinl i d).add_right (Algebra.commute_algebraMap_left
        ((c * (μ' (Sum.inr ()) : ℤ) : ℤ) : R) _).symm).eq, mul_assoc, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (by simp), zero_add]
    · rw [← mul_assoc, mul_add, hinr d, ← mul_assoc, ← (Algebra.commute_algebraMap_left
        ((c * (μ' (Sum.inr ()) : ℤ) : ℤ) : R) _).eq, mul_assoc, Finsupp.add_apply,
        Finsupp.single_eq_same]
      simp only [add_mul, Nat.cast_add, mul_add, Int.cast_add, map_add, mul_assoc]; abel
/-- Exact commutation of `XMonomial R γ` with the normal Euler operator `θ_t`. -/
theorem XMonomial_mul_eulerOp_inr {R α : Type*} [CommRing R] (γ : α ⊕ Unit →₀ ℕ) :
    XMonomial R γ * eulerOp R (Sum.inr () : α ⊕ Unit) =
      (eulerOp R (Sum.inr () : α ⊕ Unit) - (γ (Sum.inr ()) : WeylAlgebra R (α ⊕ Unit))) *
        XMonomial R γ := by
  simpa [neg_one_mul, sub_eq_add_neg] using monomial_mul_eulerOp_inr (X R) (XMonomial R)
    (XMonomial_zero R) (XMonomial_add R) (XMonomial_single R) (-1) (fun i d ↦
      (commute_eulerOp_X_of_ne (i := Sum.inr ()) (j := Sum.inl i) (by simp)).symm.pow_left d)
    (fun d ↦ by have he := eulerOp_mul_X_pow (k := R) (Sum.inr () : α ⊕ Unit) d; rw [mul_add,
      ← (Nat.cast_commute d _).eq] at he; simpa [← sub_eq_add_neg, sub_mul] using
        eq_sub_of_add_eq he.symm) γ
/-- Exact commutation of `DMonomial R δ` with the normal Euler operator `θ_t`. -/
theorem DMonomial_mul_eulerOp_inr {R α : Type*} [CommRing R] (δ : α ⊕ Unit →₀ ℕ) :
    DMonomial R δ * eulerOp R (Sum.inr () : α ⊕ Unit) =
      (eulerOp R (Sum.inr () : α ⊕ Unit) + (δ (Sum.inr ()) : WeylAlgebra R (α ⊕ Unit))) *
        DMonomial R δ := by
  simpa using monomial_mul_eulerOp_inr (D R) (DMonomial R) (DMonomial_zero R) (DMonomial_add R)
    (DMonomial_single R) 1 (fun i d ↦
      (commute_eulerOp_D_of_ne (i := Sum.inr ()) (j := Sum.inl i) (by simp)).symm.pow_left d)
    (fun d ↦ by simpa using D_pow_mul_eulerOp (k := R) (Sum.inr () : α ⊕ Unit) d) δ
/-- Exact Euler-operator commutation on normal-ordered Weyl monomials. -/
theorem XMonomial_mul_DMonomial_mul_eulerOp_inr {R α : Type*} [CommRing R] (γ δ : α ⊕ Unit →₀ ℕ) :
    XMonomial R γ * DMonomial R δ * eulerOp R (Sum.inr () : α ⊕ Unit) =
      (eulerOp R (Sum.inr () : α ⊕ Unit) + algebraMap R (WeylAlgebra R (α ⊕ Unit))
        ((vOrderWeight γ δ : ℤ) : R)) * (XMonomial R γ * DMonomial R δ) := by
  rw [mul_assoc, DMonomial_mul_eulerOp_inr, ← mul_assoc, mul_add, XMonomial_mul_eulerOp_inr,
    ← mul_assoc, ← (Nat.cast_commute (δ (Sum.inr ())) (XMonomial R γ)).eq,
    show algebraMap R (WeylAlgebra R (α ⊕ Unit)) ((vOrderWeight γ δ : ℤ) : R) =
      (δ (Sum.inr ()) : WeylAlgebra R (α ⊕ Unit)) - (γ (Sum.inr ()) : WeylAlgebra R _) by
      simp [vOrderWeight_eq]]; simp only [add_mul, sub_mul, mul_assoc]; abel
/-- Filtered Euler-operator commutation modulo `V_{m - 1}(D)`. -/
theorem mul_eulerOp_inr_sub_mem_vRingFiltration {R α : Type*} [CommRing R] {m : ℤ}
    {P : WeylAlgebra R (α ⊕ Unit)} (hP : P ∈ vRingFiltration R α m) :
    P * eulerOp R (Sum.inr () : α ⊕ Unit) - (eulerOp R (Sum.inr () : α ⊕ Unit) +
        algebraMap R (WeylAlgebra R (α ⊕ Unit)) (m : R)) * P ∈ vRingFiltration R α (m - 1) := by
  refine vRing_map_mem (R := R) (α := α) (LinearMap.mulRight R (eulerOp R (Sum.inr () : α ⊕ Unit))
    - LinearMap.mulLeft R (eulerOp R (Sum.inr () : α ⊕ Unit) + algebraMap R _ (m : R)))
    (fun γ δ hle ↦ ?_) hP
  dsimp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  rw [XMonomial_mul_DMonomial_mul_eulerOp_inr, ← sub_mul, add_sub_add_left_eq_sub, ← map_sub,
    ← Int.cast_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rcases lt_or_eq_of_le hle with _ | heq
  · exact Submodule.smul_mem _ _ (XMonomial_mul_DMonomial_mem_vRingFiltration (by omega))
  · simp [heq]
/-- Degree-zero subalgebra `V_0(D) ⊆ WeylAlgebra R (α ⊕ Unit)` along `{t = 0}`. -/
noncomputable def vRingFiltrationZero (R α : Type*) [CommRing R] :
    Subalgebra R (WeylAlgebra R (α ⊕ Unit)) where
  carrier := vRingFiltration R α 0; zero_mem' := (vRingFiltration R α 0).zero_mem
  add_mem' := (vRingFiltration R α 0).add_mem; one_mem' := one_mem_vRingFiltration_zero R α
  mul_mem' {a b} ha hb := by simpa using mul_mem_vRingFiltration ha hb
  algebraMap_mem' r := Algebra.algebraMap_eq_smul_one (A := WeylAlgebra R (α ⊕ Unit)) r ▸
    (vRingFiltration R α 0).smul_mem r (one_mem_vRingFiltration_zero R α)
theorem vRingFiltrationZero_def (R α : Type*) [CommRing R] :
    (vRingFiltrationZero R α).toSubmodule = vRingFiltration R α 0 := by ext; rfl
@[simp, grind =] theorem mem_vRingFiltrationZero_iff {R α : Type*} [CommRing R]
    {w : WeylAlgebra R (α ⊕ Unit)} : w ∈ vRingFiltrationZero R α ↔ w ∈ vRingFiltration R α 0 :=
  Iff.rfl
theorem one_mem_vRingFiltrationZero (R α : Type*) [CommRing R] :
    (1 : WeylAlgebra R (α ⊕ Unit)) ∈ vRingFiltrationZero R α := one_mem_vRingFiltration_zero R α
theorem X_inl_mem_vRingFiltrationZero (R α : Type*) [CommRing R] (i : α) :
    X R (Sum.inl i : α ⊕ Unit) ∈ vRingFiltrationZero R α := X_inl_mem_vRingFiltration_zero R α i
theorem D_inl_mem_vRingFiltrationZero (R α : Type*) [CommRing R] (i : α) :
    D R (Sum.inl i : α ⊕ Unit) ∈ vRingFiltrationZero R α := D_inl_mem_vRingFiltration_zero R α i
theorem eulerOp_inr_mem_vRingFiltrationZero (R α : Type*) [CommRing R] : eulerOp R
    (Sum.inr () : α ⊕ Unit) ∈ vRingFiltrationZero R α := eulerOp_inr_mem_vRingFiltration_zero R α
theorem X_inr_mul_D_inr_mem_vRingFiltrationZero (R α : Type*) [CommRing R] :
    X R (Sum.inr () : α ⊕ Unit) * D R (Sum.inr () : α ⊕ Unit) ∈ vRingFiltrationZero R α :=
  eulerOp_inr_mem_vRingFiltration_zero R α
private lemma aeval_mem_vRingFiltrationZero {R α : Type*} [CommRing R]
    {w : WeylAlgebra R (α ⊕ Unit)} (hw : w ∈ vRingFiltrationZero R α) (b : R[X]) :
    Polynomial.aeval w b ∈ vRingFiltrationZero R α :=
  Polynomial.induction_on' b (fun _ _ hp hq ↦ by rw [map_add]; exact add_mem hp hq) fun n r ↦ by
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact Subalgebra.smul_mem _ (pow_mem hw n) r
theorem aeval_eulerOp_inr_add_mem_vRingFiltrationZero (R α : Type*) [CommRing R] (k : ℤ)
    (b : R[X]) : Polynomial.aeval (eulerOp R (Sum.inr () : α ⊕ Unit) +
        algebraMap R (WeylAlgebra R (α ⊕ Unit)) (k : R)) b ∈ vRingFiltrationZero R α :=
  aeval_mem_vRingFiltrationZero (add_mem (eulerOp_inr_mem_vRingFiltrationZero R α)
    (Subalgebra.algebraMap_mem _ (k : R))) b
/-- Polynomial Euler-operator commutation modulo `V_{m - 1}(D)`. -/
theorem aeval_eulerOp_inr_add_mul_sub_mem_vRingFiltration {R α : Type*} [CommRing R] {m : ℤ}
    {P : WeylAlgebra R (α ⊕ Unit)} (hP : P ∈ vRingFiltration R α m) (k : ℤ) (b : R[X]) :
    Polynomial.aeval (eulerOp R (Sum.inr () : α ⊕ Unit) +
          algebraMap R (WeylAlgebra R (α ⊕ Unit)) ((k + m : ℤ) : R)) b * P -
        P * Polynomial.aeval (eulerOp R (Sum.inr () : α ⊕ Unit) +
          algebraMap R (WeylAlgebra R (α ⊕ Unit)) (k : R)) b ∈ vRingFiltration R α (m - 1) := by
  let θ := eulerOp R (Sum.inr () : α ⊕ Unit)
  let A := θ + algebraMap R _ ((k + m : ℤ) : R); let B := θ + algebraMap R _ (k : R)
  have hθ0 (c : ℤ) : θ + algebraMap R _ (c : R) ∈ vRingFiltrationZero R α :=
    add_mem (eulerOp_inr_mem_vRingFiltrationZero R α) (Subalgebra.algebraMap_mem _ _)
  have hbase : A * P - P * B ∈ vRingFiltration R α (m - 1) := by
    have hneg := (vRingFiltration R α (m - 1)).neg_mem
      (mul_eulerOp_inr_sub_mem_vRingFiltration hP)
    rwa [show -(P * θ - (θ + algebraMap R (WeylAlgebra R (α ⊕ Unit)) (m : R)) * P) = A * P - P * B
      by dsimp only [A, B, θ]; simp only [Int.cast_add, map_add, add_mul, mul_add,
        Algebra.commutes (k : R) P]; abel] at hneg
  have hpow (n : ℕ) : A ^ n * P - P * B ^ n ∈ vRingFiltration R α (m - 1) := by
    induction n with | zero => simp | succ n ih =>
      rw [show A ^ (n + 1) * P - P * B ^ (n + 1) = A * (A ^ n * P - P * B ^ n) +
          (A * P - P * B) * B ^ n by simp only [pow_succ', mul_assoc, mul_sub, sub_mul]; abel]
      exact Submodule.add_mem _ (by simpa [A, θ] using mul_mem_vRingFiltration (hθ0 (k + m)) ih)
        (by simpa [B, θ] using mul_mem_vRingFiltration hbase (pow_mem (hθ0 k) n))
  induction b using Polynomial.induction_on' with
  | add _ _ hp hq =>
    rw [map_add, map_add, add_mul, mul_add, add_sub_add_comm]; exact Submodule.add_mem _ hp hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ r (hpow n)
section ModuleVFiltrationAction
variable {R α M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module (WeylAlgebra R (α ⊕ Unit)) M] [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M]
/-- Compatibility of any module `V`-filtration with the ring `V`-filtration. -/
theorem IsVFiltration.vRingFiltration_smul_mem {V : ℤ → Submodule R M} (hV : IsVFiltration R α V)
    {m k : ℤ} {p : WeylAlgebra R (α ⊕ Unit)} {x : M} (hp : p ∈ vRingFiltration R α m)
    (hx : x ∈ V k) : p • x ∈ V (k + m) := vRing_smul_mem (fun {_ _} h ↦ hV.mono h)
    (fun j {_ _} hy ↦ by rcases j with i | ⟨⟨⟩⟩ <;> [simpa [vXWeight] using hV.smul_X_inl i _ hy;
      simpa [vXWeight, sub_eq_add_neg] using hV.smul_X_inr _ hy])
    (fun j {_ _} hy ↦ by rcases j with i | ⟨⟨⟩⟩ <;> [simpa [vDWeight] using hV.smul_D_inl i _ hy;
      exact hV.smul_D_inr _ hy]) hp hx
theorem IsVFiltration.vRingFiltrationZero_smul_mem {V : ℤ → Submodule R M}
    (hV : IsVFiltration R α V) {k : ℤ} {p : WeylAlgebra R (α ⊕ Unit)} {x : M}
    (hp : p ∈ vRingFiltrationZero R α) (hx : x ∈ V k) : p • x ∈ V k := by
  simpa using IsVFiltration.vRingFiltration_smul_mem hV ((mem_vRingFiltrationZero_iff).mp hp) hx
/-- `V_0(D)`-module structure on the `k`-th step `V_k(M)` of a `V`-filtration. -/
@[instance_reducible]
noncomputable def IsVFiltration.stepModuleVFiltrationZero {V : ℤ → Submodule R M}
    (hV : IsVFiltration R α V) (k : ℤ) : Module (vRingFiltrationZero R α) ↥(V k) where
  smul p x := ⟨p.1 • x.1, IsVFiltration.vRingFiltrationZero_smul_mem hV p.2 x.2⟩
  one_smul _ := Subtype.ext (one_smul _ _); mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _); smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul (WeylAlgebra R (α ⊕ Unit)) _)
/-- `V_0(D)`-module structure on the `k`-th associated graded piece `gr_k^V(M)`. -/
@[instance_reducible]
noncomputable def IsVFiltration.gradedPieceModuleVFiltrationZero {V : ℤ → Submodule R M}
    (hV : IsVFiltration R α V) (k : ℤ) : Module (vRingFiltrationZero R α) (vGradedPiece V k) :=
  let _ : Module (vRingFiltrationZero R α) ↥(V k) := IsVFiltration.stepModuleVFiltrationZero hV k
  Submodule.Quotient.module
    { toAddSubmonoid := ((V (k - 1)).comap (V k).subtype).toAddSubmonoid
      smul_mem' p {_} hx := IsVFiltration.vRingFiltrationZero_smul_mem hV p.2 hx }
end ModuleVFiltrationAction
/-! ### 2. Indicial Ideals and Minimal Monic `b`-Function -/
/-- The level-`k` indicial ideal `ℐ_{V, k} ⊆ R[X]` of polynomials `b(s)` with
`b(θ_t + k) • V_k(M) ⊆ V_{k - 1}(M)`. -/
def vIndicialIdealAt (R α : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M]
    (V : ℤ → Submodule R M) (hV : IsVFiltration R α V) (k : ℤ) : Ideal R[X] where
  carrier := { b : R[X] | ∀ ⦃m : M⦄, m ∈ V k → Polynomial.aeval
    (eulerOp R (Sum.inr () : α ⊕ Unit) + algebraMap R (WeylAlgebra R (α ⊕ Unit)) (k : R)) b •
      m ∈ V (k - 1) }; zero_mem' _ _ := by simp
  add_mem' h₁ h₂ _ hm := by rw [map_add, add_smul]; exact Submodule.add_mem _ (h₁ hm) (h₂ hm)
  smul_mem' q _ hb _ hm := by
    rw [smul_eq_mul, map_mul, mul_smul]; exact IsVFiltration.vRingFiltrationZero_smul_mem hV
      (aeval_eulerOp_inr_add_mem_vRingFiltrationZero R α k q) (hb hm)
/-- Global indicial ideal `ℐ_V = ⋂_{k ∈ ℤ} ℐ_{V, k} ⊆ R[X]` of a `V`-filtration `V`. -/
noncomputable def vIndicialIdeal (R α : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module (WeylAlgebra R (α ⊕ Unit)) M]
    [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M] (V : ℤ → Submodule R M)
    (hV : IsVFiltration R α V) : Ideal R[X] := ⨅ k : ℤ, vIndicialIdealAt R α V hV k
section IndicialIdeal
variable {R α M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module (WeylAlgebra R (α ⊕ Unit)) M] [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M]
theorem vIndicialIdealAt_def (V : ℤ → Submodule R M) (hV : IsVFiltration R α V) (k : ℤ) :
    (vIndicialIdealAt R α V hV k : Set R[X]) = { b : R[X] | ∀ ⦃m : M⦄, m ∈ V k → Polynomial.aeval
      (eulerOp R (Sum.inr () : α ⊕ Unit) + algebraMap R (WeylAlgebra R (α ⊕ Unit)) (k : R)) b •
        m ∈ V (k - 1) } := by rfl
theorem mem_vIndicialIdealAt_iff {V : ℤ → Submodule R M}
    {hV : IsVFiltration R α V} {k : ℤ} {b : R[X]} : b ∈ vIndicialIdealAt R α V hV k ↔
      ∀ ⦃m : M⦄, m ∈ V k → Polynomial.aeval (eulerOp R (Sum.inr () : α ⊕ Unit) +
        algebraMap R (WeylAlgebra R (α ⊕ Unit)) (k : R)) b • m ∈ V (k - 1) := Iff.rfl
theorem vIndicialIdeal_def (V : ℤ → Submodule R M) (hV : IsVFiltration R α V) :
    vIndicialIdeal R α V hV = ⨅ k : ℤ, vIndicialIdealAt R α V hV k := by rfl
theorem mem_vIndicialIdeal_iff {V : ℤ → Submodule R M} {hV : IsVFiltration R α V}
    {b : R[X]} : b ∈ vIndicialIdeal R α V hV ↔ ∀ (k : ℤ) ⦃m : M⦄, m ∈ V k →
      Polynomial.aeval (eulerOp R (Sum.inr () : α ⊕ Unit) +
        algebraMap R (WeylAlgebra R (α ⊕ Unit)) (k : R)) b • m ∈ V (k - 1) := by
  simp [vIndicialIdeal, mem_vIndicialIdealAt_iff]
theorem isKashiwaraMalgrangeFiltration_iff_exists_monic_mem_vIndicialIdeal
    {V : ℤ → Submodule R M} : IsKashiwaraMalgrangeFiltration R α V ↔
      ∃ hV : IsVFiltration R α V, ∃ b : R[X], b.Monic ∧ b ∈ vIndicialIdeal R α V hV :=
  ⟨fun ⟨hV, b, hb, hm⟩ ↦ ⟨hV, b, hb, mem_vIndicialIdeal_iff.mpr hm⟩,
   fun ⟨hV, b, hb, hm⟩ ↦ ⟨hV, b, hb, mem_vIndicialIdeal_iff.mp hm⟩⟩
theorem isKashiwaraMalgrangeFiltration_iff_of_isVFiltration {V : ℤ → Submodule R M}
    (hV : IsVFiltration R α V) :
    IsKashiwaraMalgrangeFiltration R α V ↔ ∃ b : R[X], b.Monic ∧ b ∈ vIndicialIdeal R α V hV :=
  isKashiwaraMalgrangeFiltration_iff_exists_monic_mem_vIndicialIdeal.trans
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hV, h⟩⟩
end IndicialIdeal
section FieldBFunctionPrep
variable {K α M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [Module (WeylAlgebra K (α ⊕ Unit)) M] [IsScalarTower K (WeylAlgebra K (α ⊕ Unit)) M]
/-- Over a field `K`, the indicial ideal of a Kashiwara–Malgrange filtration is nonzero. -/
theorem vIndicialIdeal_ne_bot {V : ℤ → Submodule K M}
    (hKM : IsKashiwaraMalgrangeFiltration K α V) : vIndicialIdeal K α V hKM.1 ≠ ⊥ := fun hb ↦ by
  obtain ⟨_, _, hbm, hm⟩ :=
    isKashiwaraMalgrangeFiltration_iff_exists_monic_mem_vIndicialIdeal.mp hKM
  rw [hb, Submodule.mem_bot] at hm; exact hbm.ne_zero hm
private lemma generator_vIndicialIdeal_ne_zero {V : ℤ → Submodule K M}
    (hKM : IsKashiwaraMalgrangeFiltration K α V) :
    Submodule.IsPrincipal.generator (vIndicialIdeal K α V hKM.1) ≠ 0 := fun h0 ↦ by
  have hg := Submodule.IsPrincipal.span_singleton_generator (vIndicialIdeal K α V hKM.1)
  rw [h0, Submodule.span_zero_singleton] at hg; exact vIndicialIdeal_ne_bot hKM hg.symm
end FieldBFunctionPrep
/-- Minimal monic `b`-function `b_V(s) ∈ K[X]` of a Kashiwara–Malgrange filtration `V`. -/
noncomputable def vBFunction (K α : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K (α ⊕ Unit)) M] [IsScalarTower K (WeylAlgebra K (α ⊕ Unit)) M]
    (V : ℤ → Submodule K M) (hKM : IsKashiwaraMalgrangeFiltration K α V) : K[X] :=
  let g := Submodule.IsPrincipal.generator (vIndicialIdeal K α V hKM.1)
  g * Polynomial.C g.leadingCoeff⁻¹
section FieldBFunction
variable {K α M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [Module (WeylAlgebra K (α ⊕ Unit)) M] [IsScalarTower K (WeylAlgebra K (α ⊕ Unit)) M]
theorem vBFunction_def {V : ℤ → Submodule K M} (hKM : IsKashiwaraMalgrangeFiltration K α V) :
    vBFunction K α V hKM = let g := Submodule.IsPrincipal.generator (vIndicialIdeal K α V hKM.1)
      g * Polynomial.C g.leadingCoeff⁻¹ := by rfl
theorem monic_vBFunction {V : ℤ → Submodule K M} (hKM : IsKashiwaraMalgrangeFiltration K α V) :
    (vBFunction K α V hKM).Monic := vBFunction_def hKM ▸
  Polynomial.monic_mul_leadingCoeff_inv (generator_vIndicialIdeal_ne_zero hKM)
theorem vBFunction_ne_zero {V : ℤ → Submodule K M}
    (hKM : IsKashiwaraMalgrangeFiltration K α V) : vBFunction K α V hKM ≠ 0 :=
  (monic_vBFunction hKM).ne_zero
theorem span_vBFunction_eq_vIndicialIdeal {V : ℤ → Submodule K M}
    (hKM : IsKashiwaraMalgrangeFiltration K α V) :
    Ideal.span {vBFunction K α V hKM} = vIndicialIdeal K α V hKM.1 :=
  vBFunction_def hKM ▸ (Ideal.span_singleton_mul_right_unit ((IsUnit.mk0 _ (inv_ne_zero
    (Polynomial.leadingCoeff_ne_zero.mpr (generator_vIndicialIdeal_ne_zero hKM)))).map
      Polynomial.C) _).trans
    (Submodule.IsPrincipal.span_singleton_generator (vIndicialIdeal K α V hKM.1))
theorem vBFunction_mem_vIndicialIdeal {V : ℤ → Submodule K M}
    (hKM : IsKashiwaraMalgrangeFiltration K α V) :
    vBFunction K α V hKM ∈ vIndicialIdeal K α V hKM.1 :=
  span_vBFunction_eq_vIndicialIdeal hKM ▸ Ideal.mem_span_singleton_self _
theorem vBFunction_dvd_iff {V : ℤ → Submodule K M}
    (hKM : IsKashiwaraMalgrangeFiltration K α V) (b : K[X]) :
    vBFunction K α V hKM ∣ b ↔ b ∈ vIndicialIdeal K α V hKM.1 := by
  rw [← Ideal.mem_span_singleton, span_vBFunction_eq_vIndicialIdeal hKM]
theorem eq_vBFunction_of_monic_of_span {V : ℤ → Submodule K M}
    (hKM : IsKashiwaraMalgrangeFiltration K α V) {q : K[X]} (hq_monic : q.Monic)
    (hq_span : Ideal.span {q} = vIndicialIdeal K α V hKM.1) : q = vBFunction K α V hKM :=
  Polynomial.eq_of_monic_of_associated hq_monic (monic_vBFunction hKM)
    (Ideal.span_singleton_eq_span_singleton.mp
      (hq_span.trans (span_vBFunction_eq_vIndicialIdeal hKM).symm))
end FieldBFunction
/-- On `MvPolynomial (α ⊕ Unit) K`, `vBFunction` of `mvPolyVFiltration K α` is `Polynomial.X`. -/
theorem vBFunction_mvPolyVFiltration (K α : Type*) [Field K] : vBFunction K α
    (mvPolyVFiltration K α) (isKashiwaraMalgrangeFiltration_mvPolyVFiltration K α) =
      Polynomial.X := by
  let θ := eulerOp K (Sum.inr () : α ⊕ Unit)
  have heul1 : θ • (1 : MvPolynomial (α ⊕ Unit) K) = 0 := by simp [θ, eulerOp_smul_mvPolynomial]
  have haev (b : K[X]) : Polynomial.aeval θ b • (1 : MvPolynomial (α ⊕ Unit) K) =
      MvPolynomial.C (b.eval 0) :=
    Polynomial.induction_on' b (fun _ _ h₁ h₂ ↦ by simp [add_smul, h₁, h₂]) fun n _ ↦ by
      rcases n with _ | n; · simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          smul_assoc, pow_succ, mul_smul, heul1]; simp
  refine (eq_vBFunction_of_monic_of_span _ Polynomial.monic_X (le_antisymm ?_ fun b hb ↦ ?_)).symm
  · rw [Ideal.span_singleton_le_iff_mem, mem_vIndicialIdeal_iff]; intro k p hp γ hγ
    rw [Polynomial.aeval_X, add_smul, algebraMap_smul_mvPolynomial] at hγ
    have hne : ((θ • p).coeff γ + ((k : K) • p).coeff γ) ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    rw [coeff_eulerOp_smul_mvPolynomial, MvPolynomial.coeff_smul, smul_eq_mul, ← add_mul] at hne
    have hne_exp : ((γ (Sum.inr ()) : ℤ) + k : ℤ) ≠ 0 := fun h0 ↦
      left_ne_zero_of_mul hne (by rw [← Int.cast_natCast, ← Int.cast_add, h0, Int.cast_zero])
    have hsupp := hp γ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)); omega
  · rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have hm := (mem_vIndicialIdeal_iff.mp hb) 0 (m := (1 : MvPolynomial (α ⊕ Unit) K))
      (mvPolyVFiltration_eq_top_of_nonneg K α le_rfl ▸ Submodule.mem_top)
    rw [Int.cast_zero, map_zero, add_zero, zero_sub, haev] at hm; by_contra h0
    simpa using (mem_mvPolyVFiltration_iff.mp hm) 0
      (by classical exact MvPolynomial.mem_support_iff.mpr (by simpa using h0))
/-! ### 3. Shift Equivariance, Good `V`-Filtrations, and Kashiwara–Malgrange Uniqueness -/
section ShiftFiltration
variable {R α M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Shifted `V`-filtration `(shiftVFiltration V r) k = V (k + r)`. -/
@[expose] def shiftVFiltration (V : ℤ → Submodule R M) (r k : ℤ) : Submodule R M := V (k + r)
theorem shiftVFiltration_def (V : ℤ → Submodule R M) (r : ℤ) :
    shiftVFiltration V r = fun k ↦ V (k + r) := rfl
@[simp, grind =] theorem shiftVFiltration_apply (V : ℤ → Submodule R M) (r k : ℤ) :
    shiftVFiltration V r k = V (k + r) := rfl
@[grind =] theorem mem_shiftVFiltration_iff {V : ℤ → Submodule R M} {r k : ℤ} {m : M} :
    m ∈ shiftVFiltration V r k ↔ m ∈ V (k + r) := Iff.rfl
variable [Module (WeylAlgebra R (α ⊕ Unit)) M]
/-- Shifting a `V`-filtration by `r : ℤ` preserves `IsVFiltration`. -/
theorem isVFiltration_shiftVFiltration {V : ℤ → Submodule R M} (hV : IsVFiltration R α V)
    (r : ℤ) : IsVFiltration R α (shiftVFiltration V r) where
  mono {_ _} hkl := hV.mono (by omega)
  exhaustive := eq_top_iff.mpr fun m _ ↦ by
    obtain ⟨l, hl⟩ := (Submodule.mem_iSup_of_directed V hV.mono.directed_le).mp
      (hV.exhaustive ▸ Submodule.mem_top : m ∈ _)
    exact Submodule.mem_iSup_of_mem (l - r) (by simpa [sub_add_cancel] using hl)
  smul_X_inr k {_} hm := by simpa [sub_add_eq_add_sub] using hV.smul_X_inr (k + r) hm
  smul_D_inr k {_} hm := by simpa [add_right_comm] using hV.smul_D_inr (k + r) hm
  smul_X_inl i k {_} hm := hV.smul_X_inl i (k + r) hm
  smul_D_inl i k {_} hm := hV.smul_D_inl i (k + r) hm
section ShiftIndicial
variable [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M]
private lemma aeval_eulerOp_add_comp_add (k r : ℤ) (c : R[X]) :
    Polynomial.aeval (eulerOp R (Sum.inr () : α ⊕ Unit) + algebraMap R _ (k : R))
        (c.comp (Polynomial.X + Polynomial.C (r : R))) = Polynomial.aeval (eulerOp R
      (Sum.inr () : α ⊕ Unit) + algebraMap R (WeylAlgebra R (α ⊕ Unit)) ((k + r : ℤ) : R)) c := by
  rw [Polynomial.aeval_comp]; congr 1; simp [Int.cast_add, add_assoc]
theorem comp_add_mem_vIndicialIdealAt_shiftVFiltration_iff {V : ℤ → Submodule R M}
    (hV : IsVFiltration R α V) (r k : ℤ) (c : R[X]) :
    c.comp (Polynomial.X + Polynomial.C (r : R)) ∈ vIndicialIdealAt R α (shiftVFiltration V r)
        (isVFiltration_shiftVFiltration hV r) k ↔ c ∈ vIndicialIdealAt R α V hV (k + r) := by
  simp only [mem_vIndicialIdealAt_iff, mem_shiftVFiltration_iff, aeval_eulerOp_add_comp_add,
    sub_add_eq_add_sub]
theorem comp_add_mem_vIndicialIdeal_shiftVFiltration_iff {V : ℤ → Submodule R M}
    (hV : IsVFiltration R α V) (r : ℤ) (c : R[X]) :
    c.comp (Polynomial.X + Polynomial.C (r : R)) ∈ vIndicialIdeal R α (shiftVFiltration V r)
        (isVFiltration_shiftVFiltration hV r) ↔ c ∈ vIndicialIdeal R α V hV := by
  rw [vIndicialIdeal, Ideal.mem_iInf, vIndicialIdeal, Ideal.mem_iInf]
  exact ⟨fun h k ↦ by simpa [sub_add_cancel] using
      (comp_add_mem_vIndicialIdealAt_shiftVFiltration_iff hV r (k - r) c).mp (h (k - r)),
    fun h k ↦ (comp_add_mem_vIndicialIdealAt_shiftVFiltration_iff hV r k c).mpr (h (k + r))⟩
theorem isKashiwaraMalgrangeFiltration_shiftVFiltration {V : ℤ → Submodule R M}
    (hKM : IsKashiwaraMalgrangeFiltration R α V) (r : ℤ) :
    IsKashiwaraMalgrangeFiltration R α (shiftVFiltration V r) :=
  let ⟨hV, b, hb, hm⟩ := isKashiwaraMalgrangeFiltration_iff_exists_monic_mem_vIndicialIdeal.mp hKM
  isKashiwaraMalgrangeFiltration_iff_exists_monic_mem_vIndicialIdeal.mpr
    ⟨isVFiltration_shiftVFiltration hV r, b.comp (Polynomial.X + Polynomial.C (r : R)),
      hb.comp_X_add_C (r : R), (comp_add_mem_vIndicialIdeal_shiftVFiltration_iff hV r b).mpr hm⟩
end ShiftIndicial
end ShiftFiltration
section ShiftField
variable {K α M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [Module (WeylAlgebra K (α ⊕ Unit)) M] [IsScalarTower K (WeylAlgebra K (α ⊕ Unit)) M]
/-- Shift equivariance of the minimal monic `b`-function: `b_{V(· + r)}(s) = b_V(s + r)`. -/
theorem vBFunction_shiftVFiltration {V : ℤ → Submodule K M}
    (hKM : IsKashiwaraMalgrangeFiltration K α V) (r : ℤ) : vBFunction K α
    (shiftVFiltration V r) (isKashiwaraMalgrangeFiltration_shiftVFiltration hKM r) =
      (vBFunction K α V hKM).comp (Polynomial.X + Polynomial.C (r : K)) := by
  refine (eq_vBFunction_of_monic_of_span _ ((monic_vBFunction hKM).comp_X_add_C (r : K))
    (le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr <|
      (comp_add_mem_vIndicialIdeal_shiftVFiltration_iff hKM.1 r _).mpr
        (vBFunction_mem_vIndicialIdeal hKM)) fun g hg ↦ ?_)).symm
  have hcomp : (g.comp (Polynomial.X - Polynomial.C (r : K))).comp
      (Polynomial.X + Polynomial.C (r : K)) = g := by simp [Polynomial.comp_assoc]
  obtain ⟨q, hq⟩ := (vBFunction_dvd_iff hKM _).mpr
    ((comp_add_mem_vIndicialIdeal_shiftVFiltration_iff hKM.1 r _).mp (hcomp.symm ▸ hg))
  exact Ideal.mem_span_singleton.mpr ⟨q.comp (Polynomial.X + Polynomial.C (r : K)), by
    have := congrArg (fun p : K[X] ↦ p.comp (Polynomial.X + Polynomial.C (r : K))) hq
    rwa [hcomp, Polynomial.mul_comp] at this⟩
end ShiftField
/-- A `V`-filtration `V` is *good* if `V_n(M) = ∑_i V_{n - k_i}(D) • m_i` for finitely many
`m_i ∈ V_{k_i}(M)`. -/
def IsGoodVFiltration (R α : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M]
    (V : ℤ → Submodule R M) : Prop :=
  IsVFiltration R α V ∧ ∃ (r : ℕ) (k : Fin r → ℤ) (m : Fin r → M), (∀ i, m i ∈ V (k i)) ∧
    ∀ n : ℤ, V n = ⨆ i : Fin r, (vRingFiltration R α (n - k i)).map
      ((LinearMap.toSpanSingleton (WeylAlgebra R (α ⊕ Unit)) M (m i)).restrictScalars R)
/-- `mvPolyVFiltration R α` is a good `V`-filtration generated by `1 ∈ V_0`. -/
theorem isGoodVFiltration_mvPolyVFiltration (R α : Type*) [CommRing R] :
    IsGoodVFiltration R α (mvPolyVFiltration R α) := by
  have h1 : (1 : MvPolynomial (α ⊕ Unit) R) ∈ mvPolyVFiltration R α 0 :=
    mvPolyVFiltration_eq_top_of_nonneg R α le_rfl ▸ Submodule.mem_top
  refine ⟨isVFiltration_mvPolyVFiltration R α, 1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ h1,
    fun n ↦ le_antisymm ?_ (iSup_le fun _ ↦ Submodule.map_le_iff_le_comap.mpr fun p hp ↦ by
      simpa using IsVFiltration.vRingFiltration_smul_mem (isVFiltration_mvPolyVFiltration R α)
        (by simpa [sub_zero] using hp) h1)⟩
  intro q hq; refine Submodule.mem_iSup_of_mem 0 ⟨ofMvPolynomialX R (α ⊕ Unit) q, ?_, by
    change ofMvPolynomialX R (α ⊕ Unit) q • (1 : MvPolynomial (α ⊕ Unit) R) = q
    simp [smul_mvPolynomial_def, toPolynomialEndAlgHom_ofMvPolynomialX]⟩
  rw [sub_zero, q.as_sum, map_sum]; refine Submodule.sum_mem _ fun γ hγ ↦ ?_
  rw [ofMvPolynomialX_monomial, ← mul_one (XMonomial R γ), ← DMonomial_zero (k := R)]
  exact Submodule.smul_mem _ _ (XMonomial_mul_DMonomial_mem_vRingFiltration
    (by simpa [vOrderWeight_eq] using (mem_mvPolyVFiltration_iff.mp hq) γ hγ))
section GoodVFiltration
variable {R α M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module (WeylAlgebra R (α ⊕ Unit)) M] [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M]
theorem isGoodVFiltration_def (V : ℤ → Submodule R M) :
    IsGoodVFiltration R α V = (IsVFiltration R α V ∧ ∃ (r : ℕ) (k : Fin r → ℤ) (m : Fin r → M),
      (∀ i, m i ∈ V (k i)) ∧ ∀ n : ℤ, V n = ⨆ i : Fin r, (vRingFiltration R α (n - k i)).map
        ((LinearMap.toSpanSingleton (WeylAlgebra R (α ⊕ Unit)) M (m i)).restrictScalars R)) := by
  rfl
@[grind =] theorem isGoodVFiltration_iff (V : ℤ → Submodule R M) :
    IsGoodVFiltration R α V ↔ IsVFiltration R α V ∧ ∃ (r : ℕ) (k : Fin r → ℤ) (m : Fin r → M),
      (∀ i, m i ∈ V (k i)) ∧ ∀ n : ℤ, V n = ⨆ i : Fin r, (vRingFiltration R α (n - k i)).map
        ((LinearMap.toSpanSingleton (WeylAlgebra R (α ⊕ Unit)) M (m i)).restrictScalars R) :=
  Iff.rfl
/-- Shifting a good `V`-filtration preserves `IsGoodVFiltration`. -/
theorem isGoodVFiltration_shiftVFiltration {V : ℤ → Submodule R M}
    (hG : IsGoodVFiltration R α V) (r₀ : ℤ) : IsGoodVFiltration R α (shiftVFiltration V r₀) := by
  rcases hG with ⟨hV, r, k, m, hm, hgen⟩
  refine ⟨isVFiltration_shiftVFiltration hV r₀, r, fun i ↦ k i - r₀, m,
    fun i ↦ by simpa [sub_add_cancel] using hm i, fun n ↦ ?_⟩
  rw [shiftVFiltration_apply, hgen (n + r₀)]
  exact iSup_congr fun i ↦ by rw [show n - (k i - r₀) = n + r₀ - k i by ring]
/-- A polynomial killing good-filtration generators at their weights lies in `vIndicialIdeal`. -/
theorem mem_vIndicialIdeal_of_isGoodVFiltration {V : ℤ → Submodule R M}
    (hV : IsVFiltration R α V) {r : ℕ} {k : Fin r → ℤ} {m : Fin r → M} (hm : ∀ i, m i ∈ V (k i))
    (hgen : ∀ n : ℤ, V n = ⨆ i : Fin r, (vRingFiltration R α (n - k i)).map
      ((LinearMap.toSpanSingleton (WeylAlgebra R (α ⊕ Unit)) M (m i)).restrictScalars R))
    {b : R[X]} (hb : ∀ i : Fin r, b ∈ vIndicialIdealAt R α V hV (k i)) :
    b ∈ vIndicialIdeal R α V hV := by
  rw [mem_vIndicialIdeal_iff]; intro n x hx; let θ := eulerOp R (Sum.inr () : α ⊕ Unit)
  rw [hgen n] at hx; refine Submodule.iSup_induction (motive := fun z ↦ Polynomial.aeval
      (θ + algebraMap R _ (n : R)) b • z ∈ V (n - 1)) _ hx (fun i _ ⟨P, hP, hy⟩ ↦ ?_)
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ h₁ h₂)
  subst hy; have hc := aeval_eulerOp_inr_add_mul_sub_mem_vRingFiltration hP (k i) b
  rw [show k i + (n - k i) = n by ring] at hc
  have h1 : (Polynomial.aeval (θ + algebraMap R _ (n : R)) b * P -
      P * Polynomial.aeval (θ + algebraMap R _ (k i : R)) b) • m i ∈ V (n - 1) := by
    simpa [show k i + (n - k i - 1) = n - 1 by ring] using
      IsVFiltration.vRingFiltration_smul_mem hV hc (hm i)
  have h2 : (P * Polynomial.aeval (θ + algebraMap R _ (k i : R)) b) • m i ∈ V (n - 1) := by
    rw [mul_smul]
    simpa [show k i - 1 + (n - k i) = n - 1 by ring] using
      IsVFiltration.vRingFiltration_smul_mem hV hP (hb i (hm i))
  change Polynomial.aeval (θ + algebraMap R (WeylAlgebra R (α ⊕ Unit)) (n : R)) b • (P • m i) ∈
    V (n - 1); rw [← mul_smul, ← sub_add_cancel (Polynomial.aeval (θ + algebraMap R _ (n : R)) b
    * P) (P * Polynomial.aeval (θ + algebraMap R _ (k i : R)) b), add_smul]
  exact Submodule.add_mem _ h1 h2
theorem exists_le_shift_of_isGoodVFiltration_of_isVFiltration {V₁ V₂ : ℤ → Submodule R M}
    (hG₁ : IsGoodVFiltration R α V₁) (hV₂ : IsVFiltration R α V₂) :
    ∃ d : ℕ, ∀ k : ℤ, V₁ k ≤ V₂ (k + d) := by
  rcases hG₁ with ⟨_, r, k₁, m₁, _, hgen⟩
  choose l hl using fun i : Fin r ↦ (Submodule.mem_iSup_of_directed V₂ hV₂.mono.directed_le).mp
    (hV₂.exhaustive ▸ Submodule.mem_top : m₁ i ∈ _)
  let d : ℕ := ∑ i : Fin r, (l i - k₁ i).toNat
  refine ⟨d, fun n ↦ (hgen n).symm ▸ iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr
    fun P hP ↦ ?_⟩; have hle : l i ≤ k₁ i + d := by
    have := Finset.single_le_sum (f := fun j : Fin r ↦ (l j - k₁ j).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  have hres := IsVFiltration.vRingFiltration_smul_mem hV₂ hP (hV₂.mono hle (hl i))
  rwa [show k₁ i + d + (n - k₁ i) = n + d by ring] at hres
/-- **Bounded equivalence of good `V`-filtrations**. -/
theorem areBoundedlyEquivalent_of_isGoodVFiltration {V₁ V₂ : ℤ → Submodule R M}
    (hG₁ : IsGoodVFiltration R α V₁) (hG₂ : IsGoodVFiltration R α V₂) :
    ∃ d : ℕ, ∀ k : ℤ, V₁ k ≤ V₂ (k + d) ∧ V₂ k ≤ V₁ (k + d) := by
  obtain ⟨d₁, hd₁⟩ := exists_le_shift_of_isGoodVFiltration_of_isVFiltration hG₁ hG₂.1
  obtain ⟨d₂, hd₂⟩ := exists_le_shift_of_isGoodVFiltration_of_isVFiltration hG₂ hG₁.1
  exact ⟨max d₁ d₂, fun k ↦ ⟨(hd₁ k).trans (hG₂.1.mono (by have := le_max_left d₁ d₂; omega)),
    (hd₂ k).trans (hG₁.1.mono (by have := le_max_right d₁ d₂; omega))⟩⟩
end GoodVFiltration
section Uniqueness
variable {K α M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [Module (WeylAlgebra K (α ⊕ Unit)) M] [IsScalarTower K (WeylAlgebra K (α ⊕ Unit)) M]
private lemma isCoprime_comp_swap {p₁ p₂ : K[X]} (m : ℤ)
    (h : IsCoprime p₁ (p₂.comp (Polynomial.X + Polynomial.C (-m : K)))) :
    IsCoprime p₂ (p₁.comp (Polynomial.X + Polynomial.C (m : K))) := by
  rcases h with ⟨u, v, huv⟩
  let φ : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X + Polynomial.C (m : K))
  have hc (g : K[X]) : φ g = g.comp (Polynomial.X + Polynomial.C (m : K)) :=
    Polynomial.induction_on' g (fun _ _ h₁ h₂ ↦ by rw [map_add, Polynomial.add_comp, h₁, h₂])
      fun _ _ ↦ by simp [φ, Polynomial.algebraMap_eq]
  have hinv : φ (p₂.comp (Polynomial.X + Polynomial.C (-m : K))) = p₂ := by
    rw [hc]; simp [Polynomial.comp_assoc]
  have hmap := congrArg φ huv; rw [map_add, map_mul, map_mul, map_one, hinv, hc p₁] at hmap
  exact ⟨φ v, φ u, add_comm (φ u * _) _ ▸ hmap⟩
private lemma le_of_bounded_of_isCoprime {V₁ V₂ : ℤ → Submodule K M}
    (hV₁ : IsKashiwaraMalgrangeFiltration K α V₁) (hV₂ : IsKashiwaraMalgrangeFiltration K α V₂)
    (hcop : ∀ m : ℤ, 0 < m → IsCoprime (vBFunction K α V₁ hV₁)
      ((vBFunction K α V₂ hV₂).comp (Polynomial.X + Polynomial.C (m : K))))
    (d : ℕ) (hd : ∀ k : ℤ, V₁ k ≤ V₂ (k + d)) : ∀ k : ℤ, V₁ k ≤ V₂ k := by
  induction d with | zero => simpa using hd | succ d ih =>
    refine ih fun k x hx ↦ ?_; let ev (j : ℤ) : K[X] →ₐ[K] WeylAlgebra K (α ⊕ Unit) :=
      Polynomial.aeval (eulerOp K (Sum.inr () : α ⊕ Unit) + algebraMap K _ (j : K))
    let m : ℤ := (d + 1 : ℕ); rcases hcop m (by positivity) with ⟨u, v, huv⟩
    have hx₁ : ev k (vBFunction K α V₁ hV₁) • x ∈ V₂ (k + d) := by
      have h := hd (k - 1) ((mem_vIndicialIdeal_iff.mp (vBFunction_mem_vIndicialIdeal hV₁)) k hx)
      rwa [show k - 1 + m = k + d by dsimp [m]; omega] at h
    have hx₂ : ev k ((vBFunction K α V₂ hV₂).comp (Polynomial.X + Polynomial.C (m : K))) • x ∈
        V₂ (k + d) := by
      have h := (mem_vIndicialIdeal_iff.mp (vBFunction_mem_vIndicialIdeal hV₂)) (k + m) (hd k hx)
      rw [aeval_eulerOp_add_comp_add]; rwa [show k + m - 1 = k + d by dsimp [m]; omega] at h
    have hsm : x = ev k u • (ev k (vBFunction K α V₁ hV₁) • x) + ev k v •
        (ev k ((vBFunction K α V₂ hV₂).comp (Polynomial.X + Polynomial.C (m : K))) • x) := by
      simp only [← mul_smul, ← map_mul, ← add_smul, ← map_add, huv, map_one, one_smul]
    have hact (q) {y} (hy : y ∈ V₂ (k + d)) :=
      IsVFiltration.vRingFiltrationZero_smul_mem hV₂.1
        (aeval_eulerOp_inr_add_mem_vRingFiltrationZero K α k q) hy
    exact hsm ▸ Submodule.add_mem _ (hact u hx₁) (hact v hx₂)
/-- **Kashiwara–Malgrange Uniqueness Theorem**: boundedly equivalent KM filtrations with
`IsCoprime (b_{V₁}(s)) (b_{V₂}(s + m))` for all `m ≠ 0` are equal. -/
theorem eq_of_isKashiwaraMalgrangeFiltration_of_isCoprime {V₁ V₂ : ℤ → Submodule K M}
    (hV₁ : IsKashiwaraMalgrangeFiltration K α V₁) (hV₂ : IsKashiwaraMalgrangeFiltration K α V₂)
    (heq : ∃ d : ℕ, ∀ k : ℤ, V₁ k ≤ V₂ (k + d) ∧ V₂ k ≤ V₁ (k + d))
    (hcop : ∀ m : ℤ, m ≠ 0 → IsCoprime (vBFunction K α V₁ hV₁)
      ((vBFunction K α V₂ hV₂).comp (Polynomial.X + Polynomial.C (m : K)))) : V₁ = V₂ := by
  obtain ⟨d, hd⟩ := heq; refine funext fun k ↦ le_antisymm
    (le_of_bounded_of_isCoprime hV₁ hV₂ (fun m hm ↦ hcop m hm.ne') d (fun k ↦ (hd k).1) k)
    (le_of_bounded_of_isCoprime hV₂ hV₁ (fun m hm ↦ isCoprime_comp_swap m
      (by simpa [Int.cast_neg] using hcop (-m) (neg_ne_zero.mpr hm.ne'))) d (fun k ↦ (hd k).2) k)
private lemma isCoprime_multiset_prod_left {R ι : Type*} [CommRing R] {f : ι → R}
    {s : Multiset ι} {y : R} (h : ∀ a ∈ s, IsCoprime (f a) y) : IsCoprime (s.map f).prod y := by
  induction s using Multiset.induction_on with
  | empty => simp [isCoprime_one_left]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]; exact (h a (Multiset.mem_cons_self _ _)).mul_left
      (ih fun _ hb ↦ h _ (Multiset.mem_cons_of_mem hb))
private lemma eq_of_isGoodVFiltration_of_roots_in_interval [CharZero K]
    {V₁ V₂ : ℤ → Submodule K M} (hG₁ : IsGoodVFiltration K α V₁)
    (hG₂ : IsGoodVFiltration K α V₂) (hKM₁ : IsKashiwaraMalgrangeFiltration K α V₁)
    (hKM₂ : IsKashiwaraMalgrangeFiltration K α V₂) {I : Set ℚ}
    (hdiam : ∀ q₁ ∈ I, ∀ q₂ ∈ I, q₂ - q₁ < 1 ∧ q₁ - q₂ < 1)
    {R₁ R₂ : Multiset ℚ} (hR₁ : ∀ q ∈ R₁, q ∈ I) (hR₂ : ∀ q ∈ R₂, q ∈ I)
    (hb₁ : vBFunction K α V₁ hKM₁ = (R₁.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod)
    (hb₂ : vBFunction K α V₂ hKM₂ = (R₂.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod)
    : V₁ = V₂ := by
  refine eq_of_isKashiwaraMalgrangeFiltration_of_isCoprime hKM₁ hKM₂
    (areBoundedlyEquivalent_of_isGoodVFiltration hG₁ hG₂) fun m hm ↦ ?_
  have hcomp₂ : (vBFunction K α V₂ hKM₂).comp (Polynomial.X + Polynomial.C (m : K)) =
      (R₂.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (((q - m : ℚ) : K))).prod := by
    rw [hb₂, Polynomial.multiset_prod_comp, Multiset.map_map]; refine congrArg Multiset.prod
      (Multiset.map_congr rfl fun q _ ↦ by simp [Rat.cast_sub]; ring)
  rw [hb₁, hcomp₂]; refine isCoprime_multiset_prod_left fun q₁ hq₁ ↦ (isCoprime_multiset_prod_left
    fun q₂ hq₂ ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ fun h0 ↦ ?_)).symm)
    |>.symm; have hqeq : q₁ = q₂ - m := Rat.cast_injective (sub_eq_zero.mp h0)
  have hdm := hdiam q₁ (hR₁ q₁ hq₁) q₂ (hR₂ q₂ hq₂)
  have hm_gt : (-1 : ℤ) < m := Int.cast_lt.mp (by linarith : (-1 : ℚ) < m)
  have hm_lt : m < 1 := Int.cast_lt.mp (by linarith : (m : ℚ) < 1); omega
theorem eq_of_isGoodVFiltration_of_roots_in_Ico [CharZero K] {V₁ V₂ : ℤ → Submodule K M}
    (hG₁ : IsGoodVFiltration K α V₁) (hG₂ : IsGoodVFiltration K α V₂)
    (hKM₁ : IsKashiwaraMalgrangeFiltration K α V₁) (hKM₂ : IsKashiwaraMalgrangeFiltration K α V₂)
    {R₁ R₂ : Multiset ℚ} (hR₁ : ∀ q ∈ R₁, q ∈ Set.Ico (0 : ℚ) 1)
    (hR₂ : ∀ q ∈ R₂, q ∈ Set.Ico (0 : ℚ) 1)
    (hb₁ : vBFunction K α V₁ hKM₁ = (R₁.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod)
    (hb₂ : vBFunction K α V₂ hKM₂ = (R₂.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod)
    : V₁ = V₂ :=
  eq_of_isGoodVFiltration_of_roots_in_interval hG₁ hG₂ hKM₁ hKM₂
    (fun _ h₁ _ h₂ ↦ ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) hR₁ hR₂ hb₁ hb₂
theorem eq_of_isGoodVFiltration_of_roots_in_Ioc [CharZero K] {V₁ V₂ : ℤ → Submodule K M}
    (hG₁ : IsGoodVFiltration K α V₁) (hG₂ : IsGoodVFiltration K α V₂)
    (hKM₁ : IsKashiwaraMalgrangeFiltration K α V₁) (hKM₂ : IsKashiwaraMalgrangeFiltration K α V₂)
    {R₁ R₂ : Multiset ℚ} (hR₁ : ∀ q ∈ R₁, q ∈ Set.Ioc (-1 : ℚ) 0)
    (hR₂ : ∀ q ∈ R₂, q ∈ Set.Ioc (-1 : ℚ) 0)
    (hb₁ : vBFunction K α V₁ hKM₁ = (R₁.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod)
    (hb₂ : vBFunction K α V₂ hKM₂ = (R₂.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod)
    : V₁ = V₂ :=
  eq_of_isGoodVFiltration_of_roots_in_interval hG₁ hG₂ hKM₁ hKM₂
    (fun _ h₁ _ h₂ ↦ ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) hR₁ hR₂ hb₁ hb₂
theorem existsUnique_kashiwaraMalgrange_of_good [CharZero K]
    (hex : ∃ V : ℤ → Submodule K M, IsGoodVFiltration K α V ∧
      ∃ hKM : IsKashiwaraMalgrangeFiltration K α V,
        ∃ R : Multiset ℚ, (∀ q ∈ R, q ∈ Set.Ico (0 : ℚ) 1) ∧
          vBFunction K α V hKM = (R.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod) :
    ∃! V : ℤ → Submodule K M, IsGoodVFiltration K α V ∧
      ∃ hKM : IsKashiwaraMalgrangeFiltration K α V,
        ∃ R : Multiset ℚ, (∀ q ∈ R, q ∈ Set.Ico (0 : ℚ) 1) ∧
          vBFunction K α V hKM = (R.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod :=
  let ⟨V₀, hG₀, hKM₀, R₀, hR₀, hb₀⟩ := hex
  ⟨V₀, ⟨hG₀, hKM₀, R₀, hR₀, hb₀⟩, fun _ ⟨hG, hKM, _, hR, hb⟩ ↦
    eq_of_isGoodVFiltration_of_roots_in_Ico hG hG₀ hKM hKM₀ hR hR₀ hb hb₀⟩
end Uniqueness
/-! ### 4. Malgrange Graph Embedding and `b_f ↔ b_V` -/
/-- Malgrange graph pushforward module `i_{f+} M = ⨁_{k ≥ 0} M ∂_t^k δ(t - f)` over
`WeylAlgebra R (σ ⊕ Unit)` associated to `f : MvPolynomial σ R`. -/
@[ext] structure MalgrangeGraph (R σ : Type*) [CommRing R] (f : MvPolynomial σ R)
    (M : Type*) [Zero M] where
  /-- Underlying finitely supported `ℕ`-indexed normal-jet sequence in `M`. -/
  toFinsupp : ℕ →₀ M
namespace MalgrangeGraph
section BasicInstances
variable {R σ : Type*} [CommRing R] {f : MvPolynomial σ R} {M : Type*} [AddCommGroup M]
noncomputable instance : AddCommGroup (MalgrangeGraph R σ f M) :=
  let e {u v : MalgrangeGraph R σ f M} (h : u.toFinsupp = v.toFinsupp) := MalgrangeGraph.ext h
  { add u v := ⟨u.toFinsupp + v.toFinsupp⟩, zero := ⟨0⟩, neg u := ⟨-u.toFinsupp⟩
    sub u v := ⟨u.toFinsupp - v.toFinsupp⟩, nsmul n u := ⟨n • u.toFinsupp⟩
    zsmul z u := ⟨z • u.toFinsupp⟩, add_assoc _ _ _ := e (add_assoc _ _ _)
    zero_add _ := e (zero_add _), add_zero _ := e (add_zero _), nsmul_zero _ := e (zero_smul ℕ _)
    nsmul_succ n _ := e (succ_nsmul _ n), sub_eq_add_neg _ _ := e (sub_eq_add_neg _ _)
    zsmul_zero' _ := e (zero_smul ℤ _), zsmul_succ' n _ := e (SubNegMonoid.zsmul_succ' n _)
    zsmul_neg' n _ := e (SubNegMonoid.zsmul_neg' n _), neg_add_cancel _ := e (neg_add_cancel _)
    add_comm _ _ := e (add_comm _ _) }
noncomputable instance [Module R M] : Module R (MalgrangeGraph R σ f M) :=
  let e {u v : MalgrangeGraph R σ f M} (h : u.toFinsupp = v.toFinsupp) := MalgrangeGraph.ext h
  { smul r u := ⟨r • u.toFinsupp⟩, one_smul _ := e (one_smul R _), mul_smul _ _ _ :=
      e (mul_smul _ _ _), smul_zero _ := e (smul_zero _), smul_add _ _ _ := e (smul_add _ _ _)
    add_smul _ _ _ := e (add_smul _ _ _), zero_smul _ := e (zero_smul R _) }
@[simp] theorem toFinsupp_zero : (0 : MalgrangeGraph R σ f M).toFinsupp = 0 := rfl
@[simp] theorem toFinsupp_add (u v : MalgrangeGraph R σ f M) :
    (u + v).toFinsupp = u.toFinsupp + v.toFinsupp := rfl
@[simp] theorem toFinsupp_neg (u : MalgrangeGraph R σ f M) : (-u).toFinsupp = -u.toFinsupp := rfl
@[simp] theorem toFinsupp_sub (u v : MalgrangeGraph R σ f M) :
    (u - v).toFinsupp = u.toFinsupp - v.toFinsupp := rfl
@[simp] theorem toFinsupp_smul [Module R M] (r : R) (u : MalgrangeGraph R σ f M) :
    (r • u).toFinsupp = r • u.toFinsupp := rfl
@[simp] theorem toFinsupp_sum {ι : Type*} (s : Finset ι) (g : ι → MalgrangeGraph R σ f M) :
    (∑ a ∈ s, g a).toFinsupp = ∑ a ∈ s, (g a).toFinsupp := by
  classical induction s using Finset.cons_induction <;> simp [*]
theorem eq_sum_single (u : MalgrangeGraph R σ f M) :
    u = ∑ k ∈ u.toFinsupp.support, ⟨Finsupp.single k (u.toFinsupp k)⟩ :=
  MalgrangeGraph.ext (by rw [toFinsupp_sum]; exact (Finsupp.sum_single u.toFinsupp).symm)
variable (R σ f M) in
/-- `R`-linear equivalence between `MalgrangeGraph R σ f M` and `ℕ →₀ M`. -/
noncomputable def toFinsuppLinearEquiv [Module R M] : MalgrangeGraph R σ f M ≃ₗ[R] (ℕ →₀ M) where
  toFun := toFinsupp; invFun := MalgrangeGraph.mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
end BasicInstances
section WeylAction
variable (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) (M : Type*) [AddCommGroup M]
  [Module R M] [Module (WeylAlgebra R σ) M] [IsScalarTower R (WeylAlgebra R σ) M]
private noncomputable def mulEnd (w : WeylAlgebra R σ) : Module.End R M where
  toFun m := w • m; map_add' := smul_add w; map_smul' r m := weyl_smul_comm_scalar w r m
private noncomputable def mgX : (σ ⊕ Unit) → Module.End R (ℕ →₀ M)
  | Sum.inl i => Finsupp.mapRange.linearMap (mulEnd R σ M (X R i))
  | Sum.inr () => Finsupp.lsum R fun k ↦ match k with
    | 0 => (Finsupp.lsingle 0).comp (mulEnd R σ M (ofMvPolynomialX R σ f))
    | k + 1 => (Finsupp.lsingle (k + 1)).comp (mulEnd R σ M (ofMvPolynomialX R σ f)) +
        (-(k + 1 : R) • Finsupp.lsingle k)
private noncomputable def mgD : (σ ⊕ Unit) → Module.End R (ℕ →₀ M)
  | Sum.inl i => Finsupp.lsum R fun k ↦ (Finsupp.lsingle k).comp (mulEnd R σ M (D R i)) -
      (Finsupp.lsingle (k + 1)).comp
        (mulEnd R σ M (ofMvPolynomialX R σ (MvPolynomial.pderiv i f)))
  | Sum.inr () => Finsupp.lsum R fun k ↦ Finsupp.lsingle (k + 1)
private lemma mgX_inl_single (i : σ) (k : ℕ) (m : M) :
    mgX R σ f M (Sum.inl i) (Finsupp.single k m) = Finsupp.single k (X R i • m) := by
  simp [mgX, mulEnd]
private lemma mgX_inr_single_zero (m : M) : mgX R σ f M (Sum.inr ()) (Finsupp.single 0 m) =
    Finsupp.single 0 (ofMvPolynomialX R σ f • m) := by simp [mgX, mulEnd]
private lemma mgX_inr_single_succ (k : ℕ) (m : M) : mgX R σ f M (Sum.inr ())
    (Finsupp.single (k + 1) m) = Finsupp.single (k + 1) (ofMvPolynomialX R σ f • m) +
      Finsupp.single k (-((k + 1 : ℕ) : R) • m) := by simp [mgX, mulEnd, Finsupp.smul_single]
private lemma mgD_inl_single (i : σ) (k : ℕ) (m : M) : mgD R σ f M (Sum.inl i)
    (Finsupp.single k m) = Finsupp.single k (D R i • m) - Finsupp.single (k + 1)
      (ofMvPolynomialX R σ (MvPolynomial.pderiv i f) • m) := by simp [mgD, mulEnd]
private lemma mgD_inr_single (k : ℕ) (m : M) :
    mgD R σ f M (Sum.inr ()) (Finsupp.single k m) = Finsupp.single (k + 1) m := by simp [mgD]
private lemma isWeylPair_mg : IsWeylPair (mgX R σ f M) (mgD R σ f M) := by
  have hcX (i : σ) (g : MvPolynomial σ R) : Commute (X R i) (ofMvPolynomialX R σ g) :=
    (ofMvPolynomialX_X R i).symm ▸ (Commute.all _ _).map _
  have hcp (g h : MvPolynomial σ R) (x : M) : ofMvPolynomialX R σ g • (ofMvPolynomialX R σ h • x)
      = ofMvPolynomialX R σ h • (ofMvPolynomialX R σ g • x) := by
    simp only [← mul_smul, ← map_mul, mul_comm]
  have hDX (i : σ) (g : MvPolynomial σ R) (m : M) : D R i • (ofMvPolynomialX R σ g • m) =
      ofMvPolynomialX R σ g • (D R i • m) + ofMvPolynomialX R σ (MvPolynomial.pderiv i g) • m :=
    by rw [← mul_smul, D_mul_ofMvPolynomialX, add_smul, mul_smul]
  have hstep (k : ℕ) (z : M) : Finsupp.single (k + 1) (-((k + 1 + 1 : ℕ) : R) • z) =
      Finsupp.single (k + 1) (-((k + 1 : ℕ) : R) • z) - Finsupp.single (k + 1) z := by
    rw [← Finsupp.single_sub]; congr 1; push_cast
    rw [neg_add, add_smul, neg_smul, neg_smul, one_smul, sub_eq_add_neg]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b hab ↦ ?_, fun a ↦ ?_⟩ <;>
    apply Finsupp.lhom_ext <;> intro k m
  · change mgX R σ f M a (mgX R σ f M b _) = _; rcases a with i | ⟨⟨⟩⟩ <;> rcases b with j | ⟨⟨⟩⟩
    · simp [mgX_inl_single, ← mul_smul, X_mul_X]
    case inr.inr => rfl
    all_goals rcases k with _ | k <;> simp [mgX_inl_single, mgX_inr_single_zero,
      mgX_inr_single_succ, map_add, ← mul_smul, (hcX _ f).eq, weyl_smul_comm_scalar]
  · change mgD R σ f M a (mgD R σ f M b _) = _; rcases a with i | ⟨⟨⟩⟩ <;> rcases b with j | ⟨⟨⟩⟩
    · simp only [mul_apply_eq_comp, mgD_inl_single, map_sub, hDX i, hDX j,
        MvPolynomial.pderiv_comm i j f]
      rw [show D R i • (D R j • m) = D R j • (D R i • m) by simp only [← mul_smul, D_mul_D],
        hcp (MvPolynomial.pderiv i f) (MvPolynomial.pderiv j f) m]; simp [Finsupp.single_add]; abel
    all_goals first | rfl | simp [mgD_inl_single, mgD_inr_single, map_sub]
  · change mgD R σ f M a (mgX R σ f M b _) = _; rcases a with i | ⟨⟨⟩⟩ <;> rcases b with j | ⟨⟨⟩⟩
    · simp only [mul_apply_eq_comp, mgD_inl_single, mgX_inl_single, map_sub, ← mul_smul]
      rw [D_mul_X_of_ne (fun h ↦ hab (congrArg Sum.inl h)), (hcX j _).symm.eq]
    · let d := ofMvPolynomialX R σ (MvPolynomial.pderiv i f) • m; rcases k with _ | k
      · simp only [mul_apply_eq_comp]; rw [mgX_inr_single_zero, mgD_inl_single, hDX,
          mgD_inl_single, map_sub, mgX_inr_single_zero, mgX_inr_single_succ, hcp _ f m,
          Finsupp.single_add, show (-((0 + 1 : ℕ) : R)) • d = -d by simp, Finsupp.single_neg]; abel
      · simp only [mul_apply_eq_comp]; rw [mgX_inr_single_succ, map_add, mgD_inl_single,
          mgD_inl_single, hDX, weyl_smul_comm_scalar, weyl_smul_comm_scalar, hcp _ f m,
          mgD_inl_single, map_sub, mgX_inr_single_succ, mgX_inr_single_succ, Finsupp.single_add,
          hstep k d]; abel
    · simp [mgD_inr_single, mgX_inl_single]
    · exact False.elim (hab rfl)
  · change mgD R σ f M a (mgX R σ f M a _) = mgX R σ f M a (mgD R σ f M a _) + Finsupp.single k m
    rcases a with i | ⟨⟨⟩⟩
    · simp only [mgX_inl_single, mgD_inl_single, map_sub, ← mul_smul, D_mul_X_self, add_smul,
        one_smul, (hcX i _).symm.eq, Finsupp.single_add]; abel
    · rcases k with _ | k; · simp [mgX_inr_single_zero, mgD_inr_single, mgX_inr_single_succ]
      · rw [mgX_inr_single_succ, map_add, mgD_inr_single, mgD_inr_single, mgD_inr_single,
          mgX_inr_single_succ, Nat.add_assoc k 1 1, add_assoc, hstep k m, sub_add_cancel]
/-- Representation of `WeylAlgebra R (σ ⊕ Unit)` on `MalgrangeGraph R σ f M`. -/
noncomputable def toEndAlgHom :
    WeylAlgebra R (σ ⊕ Unit) →ₐ[R] Module.End R (MalgrangeGraph R σ f M) :=
  ((toFinsuppLinearEquiv R σ f M).conjAlgEquiv R).symm.toAlgHom.comp <|
    lift R ⟨(mgX R σ f M, mgD R σ f M), isWeylPair_mg R σ f M⟩
noncomputable instance instModuleWeylAlgebra :
    Module (WeylAlgebra R (σ ⊕ Unit)) (MalgrangeGraph R σ f M) :=
  Module.compHom (MalgrangeGraph R σ f M) (toEndAlgHom R σ f M).toRingHom
instance instIsScalarTower : IsScalarTower R (WeylAlgebra R (σ ⊕ Unit)) (MalgrangeGraph R σ f M) :=
  IsScalarTower.of_algebraMap_smul fun r u ↦ by
    change (toEndAlgHom R σ f M (algebraMap R _ r)) u = r • u; rw [AlgHom.commutes]; rfl
variable {R σ f M}
private lemma toFinsupp_X_smul (j : σ ⊕ Unit) (u : MalgrangeGraph R σ f M) :
    (X R j • u).toFinsupp = mgX R σ f M j u.toFinsupp := by
  change ((toEndAlgHom R σ f M (X R j)) u).toFinsupp = _
  simp only [toEndAlgHom, AlgHom.comp_apply, lift_X, LinearEquiv.symm_conjAlgEquiv]; rfl
private lemma toFinsupp_D_smul (j : σ ⊕ Unit) (u : MalgrangeGraph R σ f M) :
    (D R j • u).toFinsupp = mgD R σ f M j u.toFinsupp := by
  change ((toEndAlgHom R σ f M (D R j)) u).toFinsupp = _
  simp only [toEndAlgHom, AlgHom.comp_apply, lift_D, LinearEquiv.symm_conjAlgEquiv]; rfl
@[simp] theorem X_inl_smul_single (i : σ) (k : ℕ) (m : M) :
    X R (Sum.inl i : σ ⊕ Unit) • (⟨Finsupp.single k m⟩ : MalgrangeGraph R σ f M) =
      ⟨Finsupp.single k (X R i • m)⟩ :=
  MalgrangeGraph.ext ((toFinsupp_X_smul _ _).trans (mgX_inl_single ..))
@[simp] theorem D_inl_smul_single (i : σ) (k : ℕ) (m : M) :
    D R (Sum.inl i : σ ⊕ Unit) • (⟨Finsupp.single k m⟩ : MalgrangeGraph R σ f M) =
      ⟨Finsupp.single k (D R i • m)⟩ -
        ⟨Finsupp.single (k + 1) (ofMvPolynomialX R σ (MvPolynomial.pderiv i f) • m)⟩ :=
  MalgrangeGraph.ext ((toFinsupp_D_smul _ _).trans (mgD_inl_single ..))
@[simp] theorem X_inr_smul_single_zero (m : M) :
    X R (Sum.inr () : σ ⊕ Unit) • (⟨Finsupp.single 0 m⟩ : MalgrangeGraph R σ f M) =
      ⟨Finsupp.single 0 (ofMvPolynomialX R σ f • m)⟩ :=
  MalgrangeGraph.ext ((toFinsupp_X_smul _ _).trans (mgX_inr_single_zero ..))
@[simp] theorem X_inr_smul_single_succ (k : ℕ) (m : M) :
    X R (Sum.inr () : σ ⊕ Unit) • (⟨Finsupp.single (k + 1) m⟩ : MalgrangeGraph R σ f M) =
      ⟨Finsupp.single (k + 1) (ofMvPolynomialX R σ f • m)⟩ +
        ⟨Finsupp.single k (-((k + 1 : ℕ) : R) • m)⟩ :=
  MalgrangeGraph.ext ((toFinsupp_X_smul _ _).trans (mgX_inr_single_succ ..))
@[simp] theorem D_inr_smul_single (k : ℕ) (m : M) :
    D R (Sum.inr () : σ ⊕ Unit) • (⟨Finsupp.single k m⟩ : MalgrangeGraph R σ f M) =
      ⟨Finsupp.single (k + 1) m⟩ :=
  MalgrangeGraph.ext ((toFinsupp_D_smul _ _).trans (mgD_inr_single ..))
section Map
variable {N : Type*} [AddCommGroup N] [Module R N] [Module (WeylAlgebra R σ) N]
  [IsScalarTower R (WeylAlgebra R σ) N]
/-- Functoriality of `MalgrangeGraph` along a `WeylAlgebra R σ`-linear map `φ : M →ₗ N`. -/
noncomputable def map (φ : M →ₗ[WeylAlgebra R σ] N) :
    MalgrangeGraph R σ f M →ₗ[WeylAlgebra R (σ ⊕ Unit)] MalgrangeGraph R σ f N :=
  let F : MalgrangeGraph R σ f M →+ MalgrangeGraph R σ f N :=
    { toFun u := ⟨u.toFinsupp.mapRange φ (map_zero φ)⟩, map_zero' := MalgrangeGraph.ext (by simp)
      map_add' _ _ := MalgrangeGraph.ext (by ext k; simp [map_add]) }
  { F with
    map_smul' := fun w u ↦ by
      change F (w • u) = w • F u
      have hφR (r : R) (m : M) : φ (r • m) = r • φ m := φ.map_smul_of_tower r m
      have hFs (k : ℕ) (m : M) : F ⟨Finsupp.single k m⟩ = ⟨Finsupp.single k (φ m)⟩ :=
        MalgrangeGraph.ext (Finsupp.mapRange_single (f := φ.toAddMonoidHom) (hf := map_zero _))
      have hsum (z : WeylAlgebra R (σ ⊕ Unit)) (u : MalgrangeGraph R σ f M)
          (hz : ∀ k m, F (z • ⟨Finsupp.single k m⟩) = z • F ⟨Finsupp.single k m⟩) :
          F (z • u) = z • F u := by
        rw [eq_sum_single u, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hz k _
      induction w using induction_on generalizing u with
      | halg r => rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
                  exact MalgrangeGraph.ext (by ext k; dsimp [F]; simp [hφR])
      | hX j =>
        refine hsum _ u fun k m ↦ ?_; rcases j with i | ⟨⟨⟩⟩; · simp [hFs, map_smul]
        · rcases k with _ | k <;> simp [map_add, hFs, map_smul, hφR]
      | hD j =>
        refine hsum _ u fun k m ↦ ?_; rcases j with i | ⟨⟨⟩⟩ <;> simp [map_sub, hFs, map_smul]
      | hadd _ _ h₁ h₂ => rw [add_smul, add_smul, map_add, h₁ u, h₂ u]
      | hmul _ _ h₁ h₂ => rw [mul_smul, h₁, h₂, mul_smul] }
@[simp] theorem toFinsupp_map_apply (φ : M →ₗ[WeylAlgebra R σ] N) (u : MalgrangeGraph R σ f M)
    (k : ℕ) : (MalgrangeGraph.map (f := f) φ u).toFinsupp k = φ (u.toFinsupp k) :=
  Finsupp.mapRange_apply (f := φ.toAddMonoidHom) (hf := map_zero _) (g := u.toFinsupp) (a := k)
end Map
end WeylAction
end MalgrangeGraph
section MalgrangeGen
variable {R σ : Type*} [CommRing R] {f : MvPolynomial σ R} {M : Type*}
/-- Canonical generator `m ⊗ δ(t - f) = ⟨Finsupp.single 0 m⟩` in `MalgrangeGraph R σ f M`. -/
noncomputable def malgrangeGen [Zero M] (m : M) : MalgrangeGraph R σ f M := ⟨Finsupp.single 0 m⟩
theorem malgrangeGen_def [Zero M] (m : M) :
    (malgrangeGen m : MalgrangeGraph R σ f M) = ⟨Finsupp.single 0 m⟩ := by rfl
@[simp] theorem toFinsupp_malgrangeGen [Zero M] (m : M) :
    (malgrangeGen m : MalgrangeGraph R σ f M).toFinsupp = Finsupp.single 0 m := by rfl
@[simp] theorem malgrangeGen_zero [AddCommGroup M] :
    (malgrangeGen 0 : MalgrangeGraph R σ f M) = 0 := MalgrangeGraph.ext (Finsupp.single_zero 0)
theorem malgrangeGen_add [AddCommGroup M] (m₁ m₂ : M) : (malgrangeGen (m₁ + m₂) :
    MalgrangeGraph R σ f M) = malgrangeGen m₁ + malgrangeGen m₂ :=
  MalgrangeGraph.ext (Finsupp.single_add 0 m₁ m₂)
theorem malgrangeGen_smul [AddCommGroup M] [Module R M] (r : R) (m : M) :
    (malgrangeGen (r • m) : MalgrangeGraph R σ f M) = r • malgrangeGen m :=
  MalgrangeGraph.ext (Finsupp.smul_single r 0 m).symm
@[simp] theorem MalgrangeGraph.map_malgrangeGen {N : Type*} [AddCommGroup M] [Module R M]
    [Module (WeylAlgebra R σ) M] [IsScalarTower R (WeylAlgebra R σ) M] [AddCommGroup N]
    [Module R N] [Module (WeylAlgebra R σ) N] [IsScalarTower R (WeylAlgebra R σ) N]
    (φ : M →ₗ[WeylAlgebra R σ] N) (m : M) :
    MalgrangeGraph.map (f := f) φ (malgrangeGen m) = malgrangeGen (φ m) :=
  MalgrangeGraph.ext (Finsupp.mapRange_single (f := φ.toAddMonoidHom) (hf := map_zero _))
section MalgrangeGenAction
variable [AddCommGroup M] [Module R M] [Module (WeylAlgebra R σ) M]
  [IsScalarTower R (WeylAlgebra R σ) M]
@[simp] theorem X_inl_smul_malgrangeGen (i : σ) (m : M) : X R (Sum.inl i : σ ⊕ Unit) •
    (malgrangeGen m : MalgrangeGraph R σ f M) = malgrangeGen (X R i • m) :=
  MalgrangeGraph.X_inl_smul_single i 0 m
@[simp] theorem D_inl_smul_malgrangeGen (i : σ) (m : M) :
    D R (Sum.inl i : σ ⊕ Unit) • (malgrangeGen m : MalgrangeGraph R σ f M) =
      malgrangeGen (D R i • m) -
        ⟨Finsupp.single 1 (ofMvPolynomialX R σ (MvPolynomial.pderiv i f) • m)⟩ :=
  MalgrangeGraph.D_inl_smul_single i 0 m
@[simp] theorem X_inr_smul_malgrangeGen (m : M) : X R (Sum.inr () : σ ⊕ Unit) •
    (malgrangeGen m : MalgrangeGraph R σ f M) = malgrangeGen (ofMvPolynomialX R σ f • m) :=
  MalgrangeGraph.X_inr_smul_single_zero m
@[simp] theorem D_inr_smul_malgrangeGen (m : M) : D R (Sum.inr () : σ ⊕ Unit) •
    (malgrangeGen m : MalgrangeGraph R σ f M) = ⟨Finsupp.single 1 m⟩ :=
  MalgrangeGraph.D_inr_smul_single 0 m
@[simp] theorem eulerOp_inr_add_one_smul_malgrangeGen (m : M) :
    (eulerOp R (Sum.inr () : σ ⊕ Unit) + 1) • (malgrangeGen m : MalgrangeGraph R σ f M) =
      ⟨Finsupp.single 1 (ofMvPolynomialX R σ f • m)⟩ := by
  rw [add_smul, one_smul, eulerOp_def, mul_smul, D_inr_smul_malgrangeGen,
    MalgrangeGraph.X_inr_smul_single_succ]; apply MalgrangeGraph.ext; simp
theorem neg_eulerOp_inr_add_one_smul_malgrangeGen (m : M) :
    -(eulerOp R (Sum.inr () : σ ⊕ Unit) + 1) • (malgrangeGen m : MalgrangeGraph R σ f M) =
      ⟨Finsupp.single 1 (-(ofMvPolynomialX R σ f • m))⟩ := by
  rw [neg_smul, eulerOp_inr_add_one_smul_malgrangeGen]
  exact MalgrangeGraph.ext (Finsupp.single_neg 1 _).symm
end MalgrangeGenAction
end MalgrangeGen
private noncomputable abbrev malgrangeTheta (R σ : Type*) [CommRing R] :
    WeylAlgebra R (σ ⊕ Unit) := -(eulerOp R (Sum.inr () : σ ⊕ Unit) + 1)
private lemma malgrange_theta_comm_X_inl (R σ : Type*) [CommRing R] (i : σ) :
    Commute (malgrangeTheta R σ) (X R (Sum.inl i : σ ⊕ Unit)) :=
  ((commute_eulerOp_X_of_ne (i := Sum.inr ()) (j := Sum.inl i) (by simp)).add_left
    (Commute.one_left _)).neg_left
private lemma malgrange_theta_comm_D_inl (R σ : Type*) [CommRing R] (i : σ) :
    Commute (malgrangeTheta R σ) (D R (Sum.inl i : σ ⊕ Unit)) :=
  ((commute_eulerOp_D_of_ne (i := Sum.inr ()) (j := Sum.inl i) (by simp)).add_left
    (Commute.one_left _)).neg_left
private noncomputable def malgrangeCentralizer (R σ : Type*) [CommRing R] :
    Subalgebra R (WeylAlgebra R (σ ⊕ Unit)) :=
  Subalgebra.centralizer R ({malgrangeTheta R σ} : Set _)
@[instance_reducible]
private noncomputable def malgrangeCentralizerPolyAlg (R σ : Type*) [CommRing R] :
    Algebra R[X] (malgrangeCentralizer R σ) :=
  let θC : malgrangeCentralizer R σ := ⟨malgrangeTheta R σ, fun _ h ↦ h ▸ rfl⟩
  let φ : R[X] →ₐ[R] malgrangeCentralizer R σ := Polynomial.aeval θC
  RingHom.toAlgebra' φ.toRingHom fun p c ↦ by
    have hθc : Commute θC c := Subtype.ext (c.2 _ rfl)
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
    | monomial n r =>
      change φ (Polynomial.monomial n r) * c = c * φ (Polynomial.monomial n r)
      dsimp [φ]; rw [Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm,
        (hθc.pow_left n).eq]
private noncomputable def malgrangeToCentralizer (R σ : Type*) [CommRing R] :
    WeylAlgebra R[X] σ →ₐ[R] malgrangeCentralizer R σ :=
  let _ := malgrangeCentralizerPolyAlg R σ
  let _ : IsScalarTower R R[X] (malgrangeCentralizer R σ) := IsScalarTower.of_algebraMap_smul
    fun r c ↦ by change Polynomial.aeval _ _ * c = r • c; simp [Algebra.smul_def]
  let xC (i : σ) : malgrangeCentralizer R σ :=
    ⟨X R (Sum.inl i : σ ⊕ Unit), fun _ h ↦ h ▸ (malgrange_theta_comm_X_inl R σ i).eq⟩
  let dC (i : σ) : malgrangeCentralizer R σ :=
    ⟨D R (Sum.inl i : σ ⊕ Unit), fun _ h ↦ h ▸ (malgrange_theta_comm_D_inl R σ i).eq⟩
  (lift R[X] ⟨(xC, dC), ⟨fun _ _ ↦ Subtype.ext (X_mul_X _ _), fun _ _ ↦ Subtype.ext (D_mul_D _ _),
    fun _ _ hij ↦ Subtype.ext (D_mul_X_of_ne (fun h ↦ hij (Sum.inl.inj h))),
    fun _ ↦ Subtype.ext (D_mul_X_self _)⟩⟩).restrictScalars R
/-- Canonical `R`-algebra morphism `WeylAlgebra R[X] σ →ₐ[R] WeylAlgebra R (σ ⊕ Unit)` mapping
`X i ↦ X (inl i)`, `D i ↦ D (inl i)`, and `Polynomial.X ↦ -(eulerOp R (Sum.inr ()) + 1)`. -/
noncomputable def malgrangeParamHom (R σ : Type*) [CommRing R] :
    WeylAlgebra R[X] σ →ₐ[R] WeylAlgebra R (σ ⊕ Unit) :=
  (malgrangeCentralizer R σ).val.comp (malgrangeToCentralizer R σ)
@[simp, grind =] theorem malgrangeParamHom_X (R σ : Type*) [CommRing R] (i : σ) :
    malgrangeParamHom R σ (X R[X] i) = X R (Sum.inl i : σ ⊕ Unit) := by
  let _ := malgrangeCentralizerPolyAlg R σ; exact congrArg Subtype.val (lift_X _ i)
@[simp, grind =] theorem malgrangeParamHom_D (R σ : Type*) [CommRing R] (i : σ) :
    malgrangeParamHom R σ (D R[X] i) = D R (Sum.inl i : σ ⊕ Unit) := by
  let _ := malgrangeCentralizerPolyAlg R σ; exact congrArg Subtype.val (lift_D _ i)
@[simp, grind =] theorem malgrangeParamHom_algebraMap (R σ : Type*) [CommRing R] (p : R[X]) :
    malgrangeParamHom R σ (algebraMap R[X] (WeylAlgebra R[X] σ) p) =
      Polynomial.aeval (-(eulerOp R (Sum.inr () : σ ⊕ Unit) + 1)) p := by
  let _ := malgrangeCentralizerPolyAlg R σ
  let θC : malgrangeCentralizer R σ := ⟨malgrangeTheta R σ, fun _ h ↦ h ▸ rfl⟩
  have h1 : malgrangeParamHom R σ (algebraMap R[X] (WeylAlgebra R[X] σ) p) =
      (malgrangeCentralizer R σ).val (Polynomial.aeval θC p) := by
    change (malgrangeCentralizer R σ).val (lift R[X] _ (algebraMap R[X] _ p)) = _
    rw [AlgHom.commutes]; rfl
  exact h1.trans (Polynomial.aeval_algHom_apply (malgrangeCentralizer R σ).val θC p).symm
@[grind =] theorem malgrangeParamHom_algebraMap_X (R σ : Type*) [CommRing R] :
    malgrangeParamHom R σ (algebraMap R[X] (WeylAlgebra R[X] σ) Polynomial.X) =
      -(eulerOp R (Sum.inr () : σ ⊕ Unit) + 1) := by
  rw [malgrangeParamHom_algebraMap, Polynomial.aeval_X]
theorem malgrangeParamHom_smul (R σ : Type*) [CommRing R] (p : R[X]) (P : WeylAlgebra R[X] σ) :
    malgrangeParamHom R σ (p • P) = Polynomial.aeval (-(eulerOp R (Sum.inr () : σ ⊕ Unit) + 1)) p
      * malgrangeParamHom R σ P := by rw [Algebra.smul_def, map_mul, malgrangeParamHom_algebraMap]
theorem malgrangeParamHom_mem_vRingFiltrationZero (R σ : Type*) [CommRing R]
    (P : WeylAlgebra R[X] σ) : malgrangeParamHom R σ P ∈ vRingFiltrationZero R σ := by
  induction P using induction_on with
  | halg p => rw [malgrangeParamHom_algebraMap]; exact aeval_mem_vRingFiltrationZero (neg_mem
      (add_mem (eulerOp_inr_mem_vRingFiltrationZero R σ) (one_mem_vRingFiltrationZero R σ))) p
  | hX i => rw [malgrangeParamHom_X]; exact X_inl_mem_vRingFiltrationZero R σ i
  | hD i => rw [malgrangeParamHom_D]; exact D_inl_mem_vRingFiltrationZero R σ i
  | hadd _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | hmul _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
theorem range_malgrangeParamHom_le_vRingFiltrationZero (R σ : Type*) [CommRing R] :
    (malgrangeParamHom R σ).range ≤ vRingFiltrationZero R σ := by
  rintro _ ⟨P, rfl⟩; exact malgrangeParamHom_mem_vRingFiltrationZero R σ P
private noncomputable def polyLocHom (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) :
    MvPolynomial σ R[X] →+* (Localization.Away f)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap R (Localization.Away f)))
    fun i ↦ Polynomial.C (algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i))
section
variable {R σ : Type*} [CommRing R]
variable {f : MvPolynomial σ R}
private lemma polyLocHom_C (p : R[X]) : polyLocHom R σ f (MvPolynomial.C p) =
    Polynomial.map (algebraMap R _) p := by rw [polyLocHom, MvPolynomial.eval₂Hom_C]; rfl
private lemma polyLocHom_X (i : σ) : polyLocHom R σ f (MvPolynomial.X i) =
    Polynomial.C (algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i)) := by simp [polyLocHom]
private lemma polyLocHom_map_C (g : MvPolynomial σ R) : polyLocHom R σ f
    (MvPolynomial.map Polynomial.C g) = Polynomial.C (algebraMap _ (Localization.Away f) g) := by
  induction g using MvPolynomial.induction_on with
  | C _ => simp [polyLocHom, IsScalarTower.algebraMap_apply R (MvPolynomial σ R) _]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X _ _ hp => simp [map_mul, hp, polyLocHom_X]
private noncomputable def locAwayToPolyLoc (f : MvPolynomial σ R) :
    Localization.Away (MvPolynomial.map Polynomial.C f) →+* (Localization.Away f)[X] :=
  IsLocalization.lift (M := Submonoid.powers (MvPolynomial.map Polynomial.C f))
    (g := polyLocHom R σ f) fun ⟨_, n, rfl⟩ ↦ by rw [map_pow, polyLocHom_map_C]; exact
      (RingHom.isUnit_map Polynomial.C (IsLocalization.Away.algebraMap_isUnit f)).pow n
private lemma locAwayToPolyLoc_algebraMap (p : MvPolynomial σ R[X]) :
    locAwayToPolyLoc f (algebraMap _ _ p) = polyLocHom R σ f p := IsLocalization.lift_eq _ p
private noncomputable def polyLocPderiv (f : MvPolynomial σ R) (i : σ) :
    (Localization.Away f)[X] →+ (Localization.Away f)[X] where
  toFun q := q.sum fun k u ↦ Polynomial.monomial k (locPderiv R f i u); map_zero' := by simp
  map_add' _ _ := Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp)
    (fun _ _ _ ↦ by rw [map_add, (Polynomial.monomial _).map_add])
private lemma polyLocPderiv_monomial (i : σ) (k : ℕ) (u : Localization.Away f) :
    polyLocPderiv f i (Polynomial.monomial k u) = Polynomial.monomial k (locPderiv R f i u) := by
  dsimp [polyLocPderiv]; exact Polynomial.sum_monomial_index u _ (by simp)
private lemma polyLocPderiv_leibniz (i : σ) (q₁ q₂ : (Localization.Away f)[X]) :
    polyLocPderiv f i (q₁ * q₂) = q₁ * polyLocPderiv f i q₂ + q₂ * polyLocPderiv f i q₁ := by
  induction q₁ using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_mul, map_add, mul_add]; abel
  | monomial n₁ _ => induction q₂ using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add, add_mul]; abel
    | monomial n₂ _ => simp only [Polynomial.monomial_mul_monomial, polyLocPderiv_monomial,
        Derivation.leibniz, smul_eq_mul, map_add]; rw [Nat.add_comm n₁ n₂, add_comm]
private lemma polyLocPderiv_polyLocHom (i : σ) (p : MvPolynomial σ R[X]) :
    polyLocPderiv f i (polyLocHom R σ f p) = polyLocHom R σ f (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.pderiv_C, map_zero, polyLocHom_C]; induction a using
      Polynomial.induction_on' <;> simp [*, polyLocPderiv_monomial, MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply R (MvPolynomial σ R) _, locPderiv_algebraMap]
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul_X p j hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, polyLocPderiv_leibniz, hp, polyLocHom_X]
    rw [← Polynomial.monomial_zero_left, polyLocPderiv_monomial, Polynomial.monomial_zero_left,
      locPderiv_algebraMap]
    by_cases hji : j = i <;> [ (subst hji; simp [MvPolynomial.pderiv_X_self, add_comm, mul_comm]);
      simp [MvPolynomial.pderiv_X_of_ne hji, mul_comm] ]
private lemma locAwayToPolyLoc_locPderiv (i : σ)
    (u : Localization.Away (MvPolynomial.map Polynomial.C f)) :
    locAwayToPolyLoc f (locPderiv R[X] (MvPolynomial.map Polynomial.C f) i u) =
      polyLocPderiv f i (locAwayToPolyLoc f u) := by
  let fP := MvPolynomial.map Polynomial.C f
  rcases IsLocalization.mk'_surjective (Submonoid.powers fP) u with ⟨⟨p, m⟩, hu⟩
  obtain ⟨n, hn⟩ := m.2
  have hm := (congrArg (fun z ↦ algebraMap (MvPolynomial σ R[X]) _ ↑m * z) hu.symm).trans
    (IsLocalization.mk'_spec' (Localization.Away fP) p m)
  have hL := congrArg (fun z ↦ locAwayToPolyLoc f (locPderiv R[X] fP i z)) hm
  have hR := congrArg (fun z ↦ polyLocPderiv f i (locAwayToPolyLoc f z)) hm
  simp only [fP, Derivation.leibniz, smul_eq_mul, map_add, map_mul, locPderiv_algebraMap,
    locAwayToPolyLoc_algebraMap] at hL; simp only [fP, map_mul, locAwayToPolyLoc_algebraMap,
    polyLocPderiv_leibniz, polyLocPderiv_polyLocHom] at hR
  have heq := add_right_cancel (hL.trans hR.symm); rw [← hn, map_pow, polyLocHom_map_C] at heq
  exact ((RingHom.isUnit_map Polynomial.C (IsLocalization.Away.algebraMap_isUnit f)).pow
    n).mul_right_inj.mp heq
private lemma locAwayToPolyLoc_logDeriv (i : σ) :
    locAwayToPolyLoc f (logDeriv R[X] σ (MvPolynomial.map Polynomial.C f) i) =
      Polynomial.C (logDeriv R σ f i) := by
  refine (RingHom.isUnit_map (Polynomial.C (R := Localization.Away f))
    (IsLocalization.Away.algebraMap_isUnit f)).mul_right_inj.mp ?_
  have h1 : Polynomial.C (algebraMap (MvPolynomial σ R) (Localization.Away f) f) *
      locAwayToPolyLoc f (logDeriv R[X] σ (MvPolynomial.map Polynomial.C f) i) =
      locAwayToPolyLoc f (algebraMap _ _ (MvPolynomial.map Polynomial.C f) *
        logDeriv R[X] σ (MvPolynomial.map Polynomial.C f) i) := by
    rw [map_mul, locAwayToPolyLoc_algebraMap, polyLocHom_map_C]
  rw [h1, logDeriv_def, IsLocalization.mk'_spec' _ _ ⟨_, Submonoid.mem_powers _⟩,
    locAwayToPolyLoc_algebraMap, MvPolynomial.pderiv_map, polyLocHom_map_C, ← map_mul,
    logDeriv_def, IsLocalization.mk'_spec' _ _ ⟨f, Submonoid.mem_powers f⟩]
private noncomputable def evalNegTheta (f : MvPolynomial σ R) :
    (Localization.Away f)[X] →+ MalgrangeGraph R σ f (Localization.Away f) where
  toFun q := q.sum fun k u ↦ malgrangeTheta R σ ^ k • malgrangeGen u; map_zero' := by simp
  map_add' _ _ := Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp)
    (fun _ _ _ ↦ by rw [malgrangeGen_add, smul_add])
private lemma evalNegTheta_monomial (k : ℕ) (u : Localization.Away f) :
    evalNegTheta f (Polynomial.monomial k u) = malgrangeTheta R σ ^ k • malgrangeGen u := by
  dsimp [evalNegTheta]; exact Polynomial.sum_monomial_index u _ (by simp)
private lemma evalNegTheta_C (u : Localization.Away f) :
    evalNegTheta f (Polynomial.C u) = malgrangeGen u := by
  rw [← Polynomial.monomial_zero_left, evalNegTheta_monomial, pow_zero, one_smul]
private lemma evalNegTheta_C_mul_comm (a : Localization.Away f) (w : WeylAlgebra R (σ ⊕ Unit))
    (hc : Commute w (malgrangeTheta R σ)) (ha : ∀ u : Localization.Away f,
      (malgrangeGen (a * u) : MalgrangeGraph R σ f _) = w • malgrangeGen u)
    (q : (Localization.Away f)[X]) : evalNegTheta f (Polynomial.C a * q) = w • evalNegTheta f q :=
  Polynomial.induction_on' q (fun _ _ h₁ h₂ ↦ by simp [mul_add, h₁, h₂, smul_add]) fun k u ↦ by
    rw [← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, zero_add,
      evalNegTheta_monomial, evalNegTheta_monomial, ha, ← mul_smul, (hc.pow_right k).symm.eq,
      mul_smul]
private lemma evalNegTheta_map_mul (p : R[X]) (q : (Localization.Away f)[X]) :
    evalNegTheta f (Polynomial.map (algebraMap R (Localization.Away f)) p * q) =
      Polynomial.aeval (malgrangeTheta R σ) p • evalNegTheta f q := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simp [Polynomial.map_add, add_mul, h₁, h₂, add_smul]
  | monomial n r =>
    induction q using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, smul_add]
    | monomial k u =>
      rw [Polynomial.map_monomial, Polynomial.monomial_mul_monomial, evalNegTheta_monomial,
        evalNegTheta_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def r u,
        malgrangeGen_smul, pow_add, ← Algebra.smul_def, mul_smul, weyl_smul_comm_scalar,
        weyl_smul_comm_scalar, smul_assoc]
private lemma evalNegTheta_pderiv_add_logDeriv (i : σ) (q : (Localization.Away f)[X]) :
    evalNegTheta f (polyLocPderiv f i q + Polynomial.X * (Polynomial.C (logDeriv R σ f i) * q)) =
      D R (Sum.inl i : σ ⊕ Unit) • evalNegTheta f q := by
  induction q using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, mul_add, mul_add, map_add, add_add_add_comm,
      ← map_add, ← map_add, h₁, h₂, ← smul_add, map_add]
  | monomial k u =>
    have hgen : D R (Sum.inl i : σ ⊕ Unit) • (malgrangeGen u : MalgrangeGraph R σ f _) =
        malgrangeGen (locPderiv R f i u) +
          malgrangeTheta R σ • malgrangeGen (logDeriv R σ f i * u) := by
      rw [D_inl_smul_malgrangeGen, D_smul_localizationAway, malgrangeTheta,
        neg_eulerOp_inr_add_one_smul_malgrangeGen]
      simp only [ofMvPolynomialX_smul_localizationAway, ← mul_assoc, logDeriv_def,
        IsLocalization.mk'_spec' _ _ ⟨f, Submonoid.mem_powers f⟩, sub_eq_add_neg]
      exact MalgrangeGraph.ext (by simp [Finsupp.single_neg])
    rw [polyLocPderiv_monomial, ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial,
      zero_add, ← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul,
      map_add, evalNegTheta_monomial, evalNegTheta_monomial, evalNegTheta_monomial, ← mul_smul,
      ((malgrange_theta_comm_D_inl R σ i).symm.pow_right k).eq, mul_smul, hgen, smul_add,
      ← mul_smul, add_comm 1 k, pow_add, pow_one]
end
/-- Canonical `WeylAlgebra R[X] σ`-linear comparison homomorphism from `TwistedLoc` to
`MalgrangeGraph R σ f (Localization.Away f)`. -/
noncomputable def twistedLocToMalgrangeGraph (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) :
    TwistedLoc R[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f) →+
      MalgrangeGraph R σ f (Localization.Away f) where
  toFun u := evalNegTheta f (locAwayToPolyLoc f u.val); map_zero' := by simp
  map_add' _ _ := by simp [map_add]
section
variable {R σ : Type*} [CommRing R]
theorem twistedLocToMalgrangeGraph_weylSMul (f : MvPolynomial σ R) (P : WeylAlgebra R[X] σ)
    (u : TwistedLoc R[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f)) :
    twistedLocToMalgrangeGraph R σ f (P • u) =
      malgrangeParamHom R σ P • twistedLocToMalgrangeGraph R σ f u := by
  let fP := MvPolynomial.map Polynomial.C f; induction P using induction_on generalizing u with
  | halg p =>
    rw [← weyl_scalar_smul_eq p u]; change evalNegTheta f (locAwayToPolyLoc f (p • u.val)) = _
    rw [malgrangeParamHom_algebraMap, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply
      R[X] (MvPolynomial σ R[X]) _, locAwayToPolyLoc_algebraMap, MvPolynomial.algebraMap_eq,
      polyLocHom_C]; exact evalNegTheta_map_mul p _
  | hX i =>
    change evalNegTheta f (locAwayToPolyLoc f (X R[X] i • u).val) = _; rw [malgrangeParamHom_X,
      val_X_smul_twistedLoc, map_mul, locAwayToPolyLoc_algebraMap, polyLocHom_X]
    exact evalNegTheta_C_mul_comm _ _ (malgrange_theta_comm_X_inl R σ i).symm
      (fun v ↦ by rw [← X_smul_localizationAway, X_inl_smul_malgrangeGen]) _
  | hD i =>
    change evalNegTheta f (locAwayToPolyLoc f (D R[X] i • u).val) = _; rw [malgrangeParamHom_D,
      val_D_smul_twistedLoc, map_add, locAwayToPolyLoc_locPderiv, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply R[X] (MvPolynomial σ R[X]) _, locAwayToPolyLoc_algebraMap,
      MvPolynomial.algebraMap_eq, polyLocHom_C, Polynomial.map_X, map_mul]
    rw [locAwayToPolyLoc_logDeriv]; exact evalNegTheta_pderiv_add_logDeriv i _
  | hadd _ _ h₁ h₂ => rw [add_smul, map_add, h₁, h₂, map_add, add_smul]
  | hmul _ _ h₁ h₂ => rw [mul_smul, h₁, h₂, map_mul, mul_smul]
theorem twistedLocToMalgrangeGraph_one (f : MvPolynomial σ R) :
    twistedLocToMalgrangeGraph R σ f ⟨1⟩ = malgrangeGen (1 : Localization.Away f) := by
  change evalNegTheta f (locAwayToPolyLoc f 1) = _; rw [map_one, ← Polynomial.C_1, evalNegTheta_C]
theorem twistedLocToMalgrangeGraph_map_C (f : MvPolynomial σ R) :
    twistedLocToMalgrangeGraph R σ f ⟨algebraMap _ _ (MvPolynomial.map Polynomial.C f)⟩ =
      X R (Sum.inr () : σ ⊕ Unit) • malgrangeGen (1 : Localization.Away f) := by
  change evalNegTheta f _ = _; rw [locAwayToPolyLoc_algebraMap, polyLocHom_map_C, evalNegTheta_C,
    X_inr_smul_malgrangeGen, ofMvPolynomialX_smul_localizationAway, mul_one]
theorem twistedLocToMalgrangeGraph_smul_one (f : MvPolynomial σ R) (b : R[X]) :
    twistedLocToMalgrangeGraph R σ f
        (b • (⟨1⟩ : TwistedLoc R[X] σ Polynomial.X (MvPolynomial.map Polynomial.C f))) =
      Polynomial.aeval (-(eulerOp R (Sum.inr () : σ ⊕ Unit) + 1)) b •
        malgrangeGen (1 : Localization.Away f) := by
  rw [weyl_scalar_smul_eq b, twistedLocToMalgrangeGraph_weylSMul, malgrangeParamHom_algebraMap,
    twistedLocToMalgrangeGraph_one]
end
/-- Cyclic `V`-filtration generated at weight `0` by `g : M`: `V_k = V_k(D) • g`. -/
@[expose] noncomputable def cyclicVFiltration (R α : Type*) [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module (WeylAlgebra R (α ⊕ Unit)) M]
    [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M] (g : M) (k : ℤ) : Submodule R M :=
  (vRingFiltration R α k).map
    ((LinearMap.toSpanSingleton (WeylAlgebra R (α ⊕ Unit)) M g).restrictScalars R)
theorem cyclicVFiltration_def (R α : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module (WeylAlgebra R (α ⊕ Unit)) M]
    [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M] (g : M) (k : ℤ) :
    cyclicVFiltration R α g k = (vRingFiltration R α k).map
      ((LinearMap.toSpanSingleton (WeylAlgebra R (α ⊕ Unit)) M g).restrictScalars R) := rfl
section CyclicVFiltration
variable {R α : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module (WeylAlgebra R (α ⊕ Unit)) M] [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M]
theorem mem_cyclicVFiltration_iff {g : M} {k : ℤ} {x : M} :
    x ∈ cyclicVFiltration R α g k ↔ ∃ p ∈ vRingFiltration R α k, p • g = x := Iff.rfl
theorem isVFiltration_cyclicVFiltration {g : M}
    (hg : Submodule.span (WeylAlgebra R (α ⊕ Unit)) {g} = ⊤) :
    IsVFiltration R α (cyclicVFiltration R α g) :=
  have st (k s : ℤ) {a : WeylAlgebra R (α ⊕ Unit)} (ha : a ∈ vRingFiltration R α s) {x : M}
      (hx : x ∈ cyclicVFiltration R α g k) : a • x ∈ cyclicVFiltration R α g (k + s) :=
    let ⟨p, hp, e⟩ := mem_cyclicVFiltration_iff.mp hx
    ⟨a * p, add_comm s k ▸ mul_mem_vRingFiltration ha hp, e ▸ mul_smul a p g⟩
  { mono := fun {_ _} h ↦ Submodule.map_mono (vRingFiltration_mono h)
    exhaustive := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.mp (hg ▸ Submodule.mem_top : x ∈ _)
      obtain ⟨k, hk⟩ := exists_mem_vRingFiltration R α w
      exact Submodule.mem_iSup_of_mem k ⟨w, hk, rfl⟩
    smul_X_inr := fun k {_} h ↦
      sub_eq_add_neg k 1 ▸ st k (-1) (X_inr_mem_vRingFiltration_neg_one R α) h
    smul_D_inr := fun k {_} h ↦ st k 1 (D_inr_mem_vRingFiltration_one R α) h
    smul_X_inl := fun i k {_} h ↦ by simpa using st k 0 (X_inl_mem_vRingFiltration_zero R α i) h
    smul_D_inl := fun i k {_} h ↦ by simpa using st k 0 (D_inl_mem_vRingFiltration_zero R α i) h }
theorem isGoodVFiltration_cyclicVFiltration {g : M}
    (hg : Submodule.span (WeylAlgebra R (α ⊕ Unit)) {g} = ⊤) :
    IsGoodVFiltration R α (cyclicVFiltration R α g) :=
  ⟨isVFiltration_cyclicVFiltration hg, 1, fun _ ↦ 0, fun _ ↦ g,
    fun _ ↦ mem_cyclicVFiltration_iff.mpr ⟨1, one_mem_vRingFiltration_zero R α, one_smul _ g⟩,
    fun n ↦ by simp [cyclicVFiltration_def]⟩
end CyclicVFiltration
/-- Cyclic `D`-submodule generated by `1 ⊗ δ(t - f)` in `MalgrangeGraph`. -/
noncomputable def malgrangeCyclicSubmodule (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) :
    Submodule (WeylAlgebra R (σ ⊕ Unit)) (MalgrangeGraph R σ f (Localization.Away f)) :=
  Submodule.span (WeylAlgebra R (σ ⊕ Unit)) {malgrangeGen (1 : Localization.Away f)}
/-- Carrier type for `malgrangeCyclicSubmodule R σ f` equipped with both `R`- and `D`-actions. -/
@[ext] structure MalgrangeCyclicModule (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) where
  /-- Ambient element in `MalgrangeGraph R σ f (Localization.Away f)`. -/
  val : MalgrangeGraph R σ f (Localization.Away f)
  /-- Membership proof in `malgrangeCyclicSubmodule R σ f`. -/
  mem : val ∈ malgrangeCyclicSubmodule R σ f
namespace MalgrangeCyclicModule
variable {R σ : Type*} [CommRing R] {f : MvPolynomial σ R}
noncomputable instance : AddCommGroup (MalgrangeCyclicModule R σ f) :=
  let e := @MalgrangeCyclicModule.ext R σ _ f; let S := malgrangeCyclicSubmodule R σ f
  { add u v := ⟨u.val + v.val, S.add_mem u.mem v.mem⟩, zero := ⟨0, S.zero_mem⟩
    neg u := ⟨-u.val, S.neg_mem u.mem⟩, sub u v := ⟨u.val - v.val, S.sub_mem u.mem v.mem⟩
    nsmul n u := ⟨n • u.val, nsmul_mem u.mem n⟩, zsmul z u := ⟨z • u.val, zsmul_mem u.mem z⟩
    add_assoc _ _ _ := e (add_assoc _ _ _), zero_add _ := e (zero_add _), add_zero _ :=
      e (add_zero _), nsmul_zero _ := e (zero_smul ℕ _), nsmul_succ n _ := e (succ_nsmul _ n),
    sub_eq_add_neg _ _ := e (sub_eq_add_neg _ _), zsmul_zero' _ := e (zero_smul ℤ _),
    zsmul_succ' n _ := e (SubNegMonoid.zsmul_succ' n _), zsmul_neg' n _ :=
      e (SubNegMonoid.zsmul_neg' n _), neg_add_cancel _ := e (neg_add_cancel _),
    add_comm _ _ := e (add_comm _ _) }
noncomputable instance : Module (WeylAlgebra R (σ ⊕ Unit)) (MalgrangeCyclicModule R σ f) :=
  let e := @MalgrangeCyclicModule.ext R σ _ f
  { smul w u := ⟨w • u.val, (malgrangeCyclicSubmodule R σ f).smul_mem w u.mem⟩
    one_smul _ := e (one_smul _ _), mul_smul _ _ _ := e (mul_smul _ _ _), smul_zero _ :=
      e (smul_zero _), smul_add _ _ _ := e (smul_add _ _ _), add_smul _ _ _ :=
      e (add_smul _ _ _), zero_smul _ := e (zero_smul (WeylAlgebra R _) _) }
noncomputable instance : Module R (MalgrangeCyclicModule R σ f) :=
  let e := @MalgrangeCyclicModule.ext R σ _ f
  { smul r u := ⟨r • u.val, IsScalarTower.algebraMap_smul (WeylAlgebra R (σ ⊕ Unit)) r u.val ▸
      (malgrangeCyclicSubmodule R σ f).smul_mem _ u.mem⟩
    one_smul _ := e (one_smul R _), mul_smul _ _ _ := e (mul_smul _ _ _), smul_zero _ :=
      e (smul_zero _), smul_add _ _ _ := e (smul_add _ _ _), add_smul _ _ _ :=
      e (add_smul _ _ _), zero_smul _ := e (zero_smul R _) }
instance : IsScalarTower R (WeylAlgebra R (σ ⊕ Unit)) (MalgrangeCyclicModule R σ f) :=
  IsScalarTower.of_algebraMap_smul fun r u ↦
    MalgrangeCyclicModule.ext (IsScalarTower.algebraMap_smul (WeylAlgebra R (σ ⊕ Unit)) r u.val)
@[simp] theorem val_smul_weyl (w : WeylAlgebra R (σ ⊕ Unit)) (u : MalgrangeCyclicModule R σ f) :
    (w • u).val = w • u.val := rfl
end MalgrangeCyclicModule
/-- Canonical generator `1 ⊗ δ(t - f)` viewed in `MalgrangeCyclicModule R σ f`. -/
noncomputable def malgrangeCyclicGen (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) :
    MalgrangeCyclicModule R σ f :=
  ⟨malgrangeGen (1 : Localization.Away f), Submodule.mem_span_singleton_self _⟩
theorem span_malgrangeCyclicGen_eq_top (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) :
    Submodule.span (WeylAlgebra R (σ ⊕ Unit)) {malgrangeCyclicGen R σ f} = ⊤ :=
  eq_top_iff.mpr fun ⟨_, hx⟩ _ ↦ let ⟨w, hw⟩ := Submodule.mem_span_singleton.mp hx
    Submodule.mem_span_singleton.mpr ⟨w, MalgrangeCyclicModule.ext hw⟩
private lemma polyRelation_of_parametric_v {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    {b : K[X]} {P₀ : WeylAlgebra K[X] σ} (hP : polyToRatFuncWeylAlgHom K σ P₀ • fsShiftGen K σ f =
      algebraMap K[X] (RatFunc K) b • fsGen K σ f) :
    let fP : MvPolynomial σ K[X] := MvPolynomial.map Polynomial.C f
    P₀ • (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) = b • ⟨1⟩ := by
  intro fP; have hmC : MvPolynomial.map (algebraMap K[X] (RatFunc K)) fP =
      MvPolynomial.map (algebraMap K (RatFunc K)) f := by
    simp [fP, MvPolynomial.map_map, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C]
  let ι : TwistedLoc K[X] σ Polynomial.X fP →+ ParametricFsModule K σ f :=
    (TwistedLoc.congr RatFunc.algebraMap_X hmC).toAddMonoidHom.comp
      (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)))
  have hsm (Q : WeylAlgebra K[X] σ) (u) : ι (Q • u) = polyToRatFuncWeylAlgHom K σ Q • ι u := by
    change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ (Q • u)) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
      polyToRatFuncWeylAlgHom_def, ← coe_mapScalarsAlgHom]; rfl
  have hpw (m : ℕ) : ι ⟨algebraMap _ _ (fP ^ m)⟩ = fsPowGen K σ f m :=
    (TwistedLoc.congr_mapScalars_pow _ RatFunc.algebraMap_X hmC m).trans
      (fsPowGen_def K σ f m).symm
  have hinj : Function.Injective ι := (TwistedLoc.congr RatFunc.algebraMap_X hmC).injective.comp
    fun _ _ h ↦ TwistedLoc.ext <| (Localization.awayMap_injective_iff.mpr fun g hg ↦ ⟨0, by
      rw [MvPolynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K))
        (hg.trans (map_zero _).symm), mul_zero]⟩) (by have hv := congrArg TwistedLoc.val h; rwa
        [TwistedLoc.val_mapScalars, TwistedLoc.val_mapScalars] at hv)
  refine hinj ?_; rw [show (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) =
      ⟨algebraMap _ _ (fP ^ 1)⟩ by ext; rw [pow_one], show (⟨1⟩ : TwistedLoc K[X] σ Polynomial.X
      fP) = ⟨algebraMap _ _ (fP ^ 0)⟩ by ext; rw [pow_zero, map_one], hsm, hpw, fsPowGen_one, hP,
    weyl_scalar_smul_eq b, hsm, AlgHom.commutes, IsScalarTower.algebraMap_apply K[X] (RatFunc K)
      (WeylAlgebra (RatFunc K) σ), ← weyl_scalar_smul_eq, hpw, fsPowGen_zero]
/-- **Exact Malgrange Graph Comparison Theorem**: any Bernstein–Sato equation lifts to
`MalgrangeGraph K σ f (Localization.Away f)` via `malgrangeParamHom`. -/
theorem malgrangeParamHom_smul_X_inr_gen {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    {P₀ : WeylAlgebra K[X] σ} {b : K[X]} (hP : polyToRatFuncWeylAlgHom K σ P₀ • fsShiftGen K σ f =
      algebraMap K[X] (RatFunc K) b • fsGen K σ f) :
    malgrangeParamHom K σ P₀ • (X K (Sum.inr () : σ ⊕ Unit) • (malgrangeGen
        (1 : Localization.Away f) : MalgrangeGraph K σ f (Localization.Away f))) =
      Polynomial.aeval (-(eulerOp K (Sum.inr () : σ ⊕ Unit) + 1)) b •
        malgrangeGen (1 : Localization.Away f) := by
  have h1 := congrArg (twistedLocToMalgrangeGraph K σ f) (polyRelation_of_parametric_v f hP)
  rwa [twistedLocToMalgrangeGraph_weylSMul, twistedLocToMalgrangeGraph_map_C,
    twistedLocToMalgrangeGraph_smul_one] at h1
/-- Bernstein–Sato functional equation evaluated at `-(θ_t + 1)` on `malgrangeGen 1`. -/
theorem bernsteinSatoPolynomial_eval_neg_eulerOp_add_one {K σ : Type*} [Field K] [CharZero K]
    [Finite σ] (f : MvPolynomial σ K) : ∃ P₀ : WeylAlgebra K[X] σ,
    malgrangeParamHom K σ P₀ • (X K (Sum.inr () : σ ⊕ Unit) • (malgrangeGen
        (1 : Localization.Away f) : MalgrangeGraph K σ f (Localization.Away f))) =
      Polynomial.aeval (-(eulerOp K (Sum.inr () : σ ⊕ Unit) + 1))
        (bernsteinSatoPolynomial K σ f) • malgrangeGen (1 : Localization.Away f) := by
  obtain ⟨_, hmem, hP⟩ := (mem_bernsteinSatoIdeal_iff (K := K) (σ := σ)).mp
    (bernsteinSatoPolynomial_mem_bernsteinSatoIdeal (K := K) (σ := σ) f)
  rcases (mem_parametricSubalgebra_iff K σ).mp hmem with ⟨P₀, rfl⟩
  exact ⟨P₀, malgrangeParamHom_smul_X_inr_gen f hP⟩
theorem bernsteinSatoPolynomial_comp_mem_vIndicialIdealAt_zero {K σ : Type*} [Field K]
    [CharZero K] [Finite σ] (f : MvPolynomial σ K) :
    (bernsteinSatoPolynomial K σ f).comp (-Polynomial.X - 1) ∈
      vIndicialIdealAt K σ (cyclicVFiltration K σ (malgrangeCyclicGen K σ f))
        (isVFiltration_cyclicVFiltration (span_malgrangeCyclicGen_eq_top K σ f)) 0 := by
  let V := cyclicVFiltration K σ (malgrangeCyclicGen K σ f)
  let hV := isVFiltration_cyclicVFiltration (span_malgrangeCyclicGen_eq_top K σ f)
  let b := bernsteinSatoPolynomial K σ f; let g := malgrangeCyclicGen K σ f
  let B₀ := Polynomial.aeval (eulerOp K (Sum.inr () : σ ⊕ Unit)) (b.comp (-Polynomial.X - 1))
  have haev : B₀ = Polynomial.aeval (malgrangeTheta K σ) b := by
    dsimp only [B₀]; rw [Polynomial.aeval_comp]; congr 1; simp [malgrangeTheta]; abel_nf
  obtain ⟨P₀, hP₀⟩ := bernsteinSatoPolynomial_eval_neg_eulerOp_add_one f
  have hgen : B₀ • g ∈ V (0 - 1) := ⟨malgrangeParamHom K σ P₀ * X K (Sum.inr () : σ ⊕ Unit),
    by simpa using mul_mem_vRingFiltration ((mem_vRingFiltrationZero_iff).mp
      (malgrangeParamHom_mem_vRingFiltrationZero K σ P₀)) (X_inr_mem_vRingFiltration_neg_one K σ),
    MalgrangeCyclicModule.ext <| by
      change (malgrangeParamHom K σ P₀ * X K (Sum.inr ())) • g.val = B₀ • g.val
      rw [haev, mul_smul]; exact hP₀⟩
  rw [mem_vIndicialIdealAt_iff, Int.cast_zero, map_zero, add_zero]; intro _ hQm
  obtain ⟨Q, hQ, rfl⟩ := mem_cyclicVFiltration_iff.mp hQm
  have hc := aeval_eulerOp_inr_add_mul_sub_mem_vRingFiltration hQ 0 (b.comp (-Polynomial.X - 1))
  simp only [add_zero, Int.cast_zero, map_zero] at hc; change B₀ • (Q • g) ∈ V (0 - 1)
  have hqg := IsVFiltration.vRingFiltration_smul_mem hV hQ hgen; rw [add_zero] at hqg
  rw [← mul_smul, ← sub_add_cancel (B₀ * Q) (Q * B₀), add_smul, mul_smul]
  exact Submodule.add_mem _ ⟨B₀ * Q - Q * B₀, hc, rfl⟩ hqg
theorem bernsteinSatoPolynomial_comp_mem_vIndicialIdeal {K σ : Type*} [Field K] [CharZero K]
    [Finite σ] (f : MvPolynomial σ K) : (bernsteinSatoPolynomial K σ f).comp (-Polynomial.X - 1) ∈
      vIndicialIdeal K σ (cyclicVFiltration K σ (malgrangeCyclicGen K σ f))
        (isVFiltration_cyclicVFiltration (span_malgrangeCyclicGen_eq_top K σ f)) :=
  mem_vIndicialIdeal_of_isGoodVFiltration _ (r := 1) (k := fun _ ↦ 0)
    (m := fun _ ↦ malgrangeCyclicGen K σ f) (fun _ ↦ mem_cyclicVFiltration_iff.mpr
      ⟨1, one_mem_vRingFiltration_zero K σ, one_smul _ _⟩)
    (fun n ↦ by simp [cyclicVFiltration_def])
    fun _ ↦ bernsteinSatoPolynomial_comp_mem_vIndicialIdealAt_zero f
private lemma monic_neg_one_pow_mul_comp_neg_X_sub_one {K : Type*} [Field K] {b : K[X]}
    (hb : b.Monic) :
    (Polynomial.C ((-1 : K) ^ b.natDegree) * b.comp (-Polynomial.X - 1)).Monic := by
  let lin : K[X] := -Polynomial.X - 1
  have hc1 : lin.coeff 1 = -1 := by simp [lin, Polynomial.coeff_one]
  have hdeg : lin.natDegree = 1 := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun n _ ↦ by simp [lin, Polynomial.coeff_X, Polynomial.coeff_one, show 1 ≠ n by omega,
      show n ≠ 0 by omega]) (Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; simp))
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_comp (hdeg ▸ one_ne_zero),
    show lin.leadingCoeff = -1 by rw [Polynomial.leadingCoeff, hdeg, hc1], hb.leadingCoeff,
    one_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow]
theorem isKashiwaraMalgrangeFiltration_cyclicMalgrange (K σ : Type*) [Field K] [CharZero K]
    [Finite σ] (f : MvPolynomial σ K) :
    IsKashiwaraMalgrangeFiltration K σ (cyclicVFiltration K σ (malgrangeCyclicGen K σ f)) :=
  (isKashiwaraMalgrangeFiltration_iff_of_isVFiltration (isVFiltration_cyclicVFiltration
    (span_malgrangeCyclicGen_eq_top K σ f))).mpr ⟨_, monic_neg_one_pow_mul_comp_neg_X_sub_one
      (monic_bernsteinSatoPolynomial f), Ideal.mul_mem_left _ _
        (bernsteinSatoPolynomial_comp_mem_vIndicialIdeal f)⟩
/-- **Comparison divisibility `b_V ∣ b_f(-s - 1)`**. -/
theorem vBFunction_cyclicMalgrange_dvd (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (f : MvPolynomial σ K) : vBFunction K σ (cyclicVFiltration K σ (malgrangeCyclicGen K σ f))
      (isKashiwaraMalgrangeFiltration_cyclicMalgrange K σ f) ∣
      Polynomial.C ((-1 : K) ^ (bernsteinSatoPolynomial K σ f).natDegree) *
        (bernsteinSatoPolynomial K σ f).comp (-Polynomial.X - 1) :=
  (vBFunction_dvd_iff _ _).mpr <| Ideal.mul_mem_left _ _
    (bernsteinSatoPolynomial_comp_mem_vIndicialIdeal f)
private noncomputable def coordZeroEvalFunctional (K : Type*) [CommRing K] :
    MalgrangeGraph K (Fin 1) (MvPolynomial.X 0) (MvPolynomial (Fin 1) K) →+ K where
  toFun u := u.toFinsupp.sum fun k p ↦ (D K (0 : Fin 1) ^ k • p).coeff 0; map_zero' := by simp
  map_add' u v := by
    rw [MalgrangeGraph.toFinsupp_add]; exact Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun k p q ↦ by change (D K (0 : Fin 1) ^ k • (p + q)).coeff 0 = _; rw [smul_add]; rfl)
private lemma coordZeroEvalFunctional_single (K : Type*) [CommRing K] (k : ℕ)
    (p : MvPolynomial (Fin 1) K) : coordZeroEvalFunctional K ⟨Finsupp.single k p⟩ =
      (D K (0 : Fin 1) ^ k • p).coeff 0 := by
  change (Finsupp.single k p).sum (fun n q ↦ (D K (0 : Fin 1) ^ n • q).coeff 0) = _
  exact Finsupp.sum_single_index (by simp)
private lemma coordZeroEvalFunctional_X_inr_smul (K : Type*) [CommRing K]
    (v : MalgrangeGraph K (Fin 1) (MvPolynomial.X 0) (MvPolynomial (Fin 1) K)) :
    coordZeroEvalFunctional K (X K (Sum.inr () : Fin 1 ⊕ Unit) • v) = 0 := by
  have hX0 (q : MvPolynomial (Fin 1) K) : (MvPolynomial.X 0 * q).coeff 0 = 0 := by
    rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_X, zero_mul]
  rw [v.eq_sum_single, Finset.smul_sum, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases k with _ | k
  · rw [MalgrangeGraph.X_inr_smul_single_zero, coordZeroEvalFunctional_single, pow_zero, one_smul,
      ofMvPolynomialX_X, X_smul_mvPolynomial_eq, hX0]
  · rw [MalgrangeGraph.X_inr_smul_single_succ, map_add, coordZeroEvalFunctional_single,
      coordZeroEvalFunctional_single, ofMvPolynomialX_X, X_smul_mvPolynomial_eq,
      ← X_smul_mvPolynomial_eq (0 : Fin 1), ← mul_smul, D_pow_mul_X_self, Nat.add_sub_cancel,
      add_smul, mul_smul, X_smul_mvPolynomial_eq, ← MvPolynomial.constantCoeff_eq, map_add,
      MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq, hX0, zero_add, smul_assoc,
      ← Nat.cast_smul_eq_nsmul K, weyl_smul_comm_scalar, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul]; push_cast; ring
/-- Exact indicial `b`-function `s` for the cyclic Malgrange graph module of `X 0`. -/
theorem vBFunction_cyclicMalgrange_X_zero (K : Type*) [Field K] [CharZero K] :
    vBFunction K (Fin 1)
        (cyclicVFiltration K (Fin 1) (malgrangeCyclicGen K (Fin 1) (MvPolynomial.X 0)))
        (isKashiwaraMalgrangeFiltration_cyclicMalgrange K (Fin 1) (MvPolynomial.X 0)) =
      Polynomial.X := by
  let f : MvPolynomial (Fin 1) K := MvPolynomial.X 0
  have hcomp2 : Polynomial.C ((-1 : K) ^ (bernsteinSatoPolynomial K (Fin 1) f).natDegree) *
      (bernsteinSatoPolynomial K (Fin 1) f).comp (-Polynomial.X - 1) = Polynomial.X := by
    rw [bernsteinSatoPolynomial_X (K := K) (0 : Fin 1), ← Polynomial.C_1,
      Polynomial.natDegree_X_add_C]; simp [Polynomial.add_comp]
  let bV := vBFunction K (Fin 1) (cyclicVFiltration K (Fin 1) (malgrangeCyclicGen K (Fin 1) f))
    (isKashiwaraMalgrangeFiltration_cyclicMalgrange K (Fin 1) f)
  have hnot1 : (1 : K[X]) ∉ vIndicialIdeal K (Fin 1) (cyclicVFiltration K (Fin 1)
      (malgrangeCyclicGen K (Fin 1) f)) (isVFiltration_cyclicVFiltration
      (span_malgrangeCyclicGen_eq_top K (Fin 1) f)) := fun h1 ↦ by
    obtain ⟨P, hP, hPg⟩ := mem_cyclicVFiltration_iff.mp (show malgrangeCyclicGen K (Fin 1) f ∈
      cyclicVFiltration K (Fin 1) (malgrangeCyclicGen K (Fin 1) f) (-1) from by
        simpa using (mem_vIndicialIdeal_iff.mp h1) 0 (mem_cyclicVFiltration_iff.mpr
          ⟨1, one_mem_vRingFiltration_zero K (Fin 1), one_smul _ _⟩))
    rw [vRingFiltration_neg_one_eq_X_inr_mul] at hP; rcases hP with ⟨Q, _, rfl⟩
    let Φ := MalgrangeGraph.map (f := f) (mvPolyToLocalizationLinearMap K f)
    have hΦ : Function.Injective Φ := fun _ _ hu ↦ MalgrangeGraph.ext <| Finsupp.ext fun k ↦
      IsLocalization.injective (Localization.Away f) (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0))) <| by
          simpa [Φ, mvPolyToLocalizationLinearMap_apply] using
            congrArg (fun z : MalgrangeGraph _ _ _ _ ↦ z.toFinsupp k) hu
    have heq : X K (Sum.inr () : Fin 1 ⊕ Unit) • (Q • (malgrangeGen
        (1 : MvPolynomial (Fin 1) K) : MalgrangeGraph _ _ f _)) = malgrangeGen 1 := hΦ <| by
      rw [Φ.map_smul, Φ.map_smul, ← mul_smul, show Φ (malgrangeGen (1 : _)) =
        malgrangeGen (1 : Localization.Away f) by simp [Φ, mvPolyToLocalizationLinearMap_apply]]
      exact congrArg MalgrangeCyclicModule.val hPg
    have hbad := congrArg (coordZeroEvalFunctional K) heq
    rw [coordZeroEvalFunctional_X_inr_smul, malgrangeGen_def, coordZeroEvalFunctional_single,
      pow_zero, one_smul, MvPolynomial.coeff_one] at hbad; simp at hbad
  have hm := monic_vBFunction (isKashiwaraMalgrangeFiltration_cyclicMalgrange K (Fin 1) f)
  rcases Polynomial.irreducible_X.dvd_iff.mp
      (hcomp2 ▸ vBFunction_cyclicMalgrange_dvd K (Fin 1) f) with hu | ha
  · obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
    exact absurd ((by simpa [show c = 1 by simpa [← hc] using hm.leadingCoeff] using hc.symm :
      bV = 1) ▸ vBFunction_mem_vIndicialIdeal _) hnot1
  · exact Polynomial.eq_of_monic_of_associated hm Polynomial.monic_X ha.symm
example : let f : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
    bernsteinSatoPolynomial ℚ (Fin 1) f = Polynomial.X + 1 ∧ vBFunction ℚ (Fin 1)
      (cyclicVFiltration ℚ (Fin 1) (malgrangeCyclicGen ℚ (Fin 1) f))
      (isKashiwaraMalgrangeFiltration_cyclicMalgrange ℚ (Fin 1) f) = Polynomial.X ∧ vBFunction ℚ
      (Fin 1) (mvPolyVFiltration ℚ (Fin 1)) (isKashiwaraMalgrangeFiltration_mvPolyVFiltration _ _)
      = Polynomial.X := ⟨bernsteinSatoPolynomial_X 0, vBFunction_cyclicMalgrange_X_zero ℚ,
    vBFunction_mvPolyVFiltration _ _⟩
end PaperLib.WeylAlgebra
