module

public import PaperLib.AlgebraicGeometry.HolonomicDModule.HolonomicSixFunctors
public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Existence
public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Local
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.Meta.Megatheorem
public import PaperLib.RingTheory.WeylAlgebra.Hypergeometric

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Kashiwara–Malgrange `V`-Filtrations, Rationality of `b`-Roots, Steenbrink Exponents, and GKZ

This module develops the fourth foundational layer of algebraic `D`-module theory connecting
singularity invariants and hypergeometric systems:

1. **Kashiwara–Malgrange `V`-Filtrations Along `{t = 0}`**: the normal-order weight
   `PaperLib.WeylAlgebra.vOrderWeight`, the ring `V`-filtration
   `PaperLib.WeylAlgebra.vRingFiltration`, module `V`-filtrations
   `PaperLib.WeylAlgebra.IsVFiltration`, graded pieces `PaperLib.WeylAlgebra.vGradedPiece`,
   algebraic nearby and vanishing graded pieces `PaperLib.WeylAlgebra.nearbyGradedPiece` and
   `PaperLib.WeylAlgebra.vanishingGradedPiece`, Kashiwara–Malgrange indicial `V`-filtrations
   `PaperLib.WeylAlgebra.IsKashiwaraMalgrangeFiltration`, and the constructive polynomial
   `V`-filtration `PaperLib.WeylAlgebra.mvPolyVFiltration` with smooth vanishing-cycle triviality
   and nearby-cycle nontriviality.
2. **Exact Monomial-Power `b`-Functions & Kashiwara's Rationality Theorem**: exact unconditional
   determination of `bernsteinSatoPolynomial K σ (MvPolynomial.X i ^ r)` via parametric-to-localized
   twisted pullback, the atomic published megatheorem
   `PaperLib.WeylAlgebra.kashiwara_bernsteinSato_roots_neg_rat`
   (Kashiwara 1976), global and local negative-rational root corollaries, and constructive special
   cases proved under standard Lean axioms.
3. **Milnor Algebra Dimension & Steenbrink–Brieskorn Exponents**: finite `K`-dimension of the
   Brieskorn–Pham Milnor algebra, the Steenbrink–Brieskorn exponent multiset
   `PaperLib.WeylAlgebra.brieskornExponents`, strict interval bounds `(0, |σ|)`, Hodge spectral
   symmetry `q ↦ |σ| - q`, and the univariate Milnor–Bernstein–Sato degree identity.
4. **GKZ `A`-Hypergeometric Contiguity & Diagonal Regular Holonomicity**: differential contiguity
   operators `PaperLib.WeylAlgebra.GKZModule.contiguityLinearMap` shifting parameters
   `β + B_{·, i₀} ↦ β`, commutativity of contiguity operators, and unconditional coordinate regular
   holonomicity of nondegenerate diagonal GKZ systems `GKZModule K (Matrix.diagonal d) β`.
-/

public section

open scoped Polynomial
open WeylAlgebra

namespace PaperLib.WeylAlgebra

/-! ### 1. Kashiwara–Malgrange `V`-Filtration Along `{t = 0}` -/

section VFiltration

/-- Normal-order `V`-weight `δ(inr ()) - γ(inr ()) ∈ ℤ` of a Weyl monomial `X^γ D^δ` along `{t=0}`.
-/
@[expose]
def vOrderWeight {α : Type*} (γ δ : α ⊕ Unit →₀ ℕ) : ℤ :=
  (δ (Sum.inr ()) : ℤ) - (γ (Sum.inr ()) : ℤ)

@[simp, grind =]
theorem vOrderWeight_zero {α : Type*} : vOrderWeight (0 : α ⊕ Unit →₀ ℕ) 0 = 0 := by
  simp [vOrderWeight]

theorem vOrderWeight_add {α : Type*} (γ₁ γ₂ δ₁ δ₂ : α ⊕ Unit →₀ ℕ) :
    vOrderWeight (γ₁ + γ₂) (δ₁ + δ₂) = vOrderWeight γ₁ δ₁ + vOrderWeight γ₂ δ₂ := by
  simp only [vOrderWeight, Finsupp.add_apply, Nat.cast_add]; ring

/-- Increasing Kashiwara–Malgrange ring `V`-filtration on `WeylAlgebra R (α ⊕ Unit)` along `{t=0}`,
spanned over `R` by normally ordered monomials `X^γ D^δ` of `vOrderWeight γ δ ≤ k`. -/
@[expose]
noncomputable def vRingFiltration (R α : Type*) [CommRing R] (k : ℤ) :
    Submodule R (WeylAlgebra R (α ⊕ Unit)) :=
  Submodule.span R { w | ∃ γ δ : α ⊕ Unit →₀ ℕ,
    vOrderWeight γ δ ≤ k ∧ XMonomial R γ * DMonomial R δ = w }

theorem vRingFiltration_def (R α : Type*) [CommRing R] (k : ℤ) :
    vRingFiltration R α k = Submodule.span R { w | ∃ γ δ : α ⊕ Unit →₀ ℕ,
      vOrderWeight γ δ ≤ k ∧ XMonomial R γ * DMonomial R δ = w } := rfl

theorem XMonomial_mul_DMonomial_mem_vRingFiltration {R α : Type*} [CommRing R]
    {γ δ : α ⊕ Unit →₀ ℕ} {k : ℤ} (h : vOrderWeight γ δ ≤ k) :
    XMonomial R γ * DMonomial R δ ∈ vRingFiltration R α k :=
  Submodule.subset_span ⟨γ, δ, h, rfl⟩

@[gcongr, mono]
theorem vRingFiltration_mono {R α : Type*} [CommRing R] {k l : ℤ} (hkl : k ≤ l) :
    vRingFiltration R α k ≤ vRingFiltration R α l :=
  Submodule.span_mono fun _ ⟨γ, δ, h, hw⟩ ↦ ⟨γ, δ, h.trans hkl, hw⟩

theorem monotone_vRingFiltration (R α : Type*) [CommRing R] : Monotone (vRingFiltration R α) :=
  fun _ _ h ↦ vRingFiltration_mono h

theorem one_mem_vRingFiltration_zero (R α : Type*) [CommRing R] :
    (1 : WeylAlgebra R (α ⊕ Unit)) ∈ vRingFiltration R α 0 := by
  simpa using XMonomial_mul_DMonomial_mem_vRingFiltration (R := R) (α := α)
    (γ := 0) (δ := 0) (k := 0) (by simp)

theorem X_inr_mem_vRingFiltration_neg_one (R α : Type*) [CommRing R] :
    X R (Sum.inr () : α ⊕ Unit) ∈ vRingFiltration R α (-1) := by
  have h := XMonomial_mul_DMonomial_mem_vRingFiltration (R := R) (α := α)
    (γ := Finsupp.single (Sum.inr ()) 1) (δ := 0) (k := -1) (by simp [vOrderWeight])
  rwa [XMonomial_single_one, DMonomial_zero, mul_one] at h

theorem D_inr_mem_vRingFiltration_one (R α : Type*) [CommRing R] :
    D R (Sum.inr () : α ⊕ Unit) ∈ vRingFiltration R α 1 := by
  have h := XMonomial_mul_DMonomial_mem_vRingFiltration (R := R) (α := α)
    (γ := 0) (δ := Finsupp.single (Sum.inr ()) 1) (k := 1) (by simp [vOrderWeight])
  rwa [XMonomial_zero, DMonomial_single_one, one_mul] at h

theorem X_inl_mem_vRingFiltration_zero (R α : Type*) [CommRing R] (i : α) :
    X R (Sum.inl i : α ⊕ Unit) ∈ vRingFiltration R α 0 := by
  have h := XMonomial_mul_DMonomial_mem_vRingFiltration (R := R) (α := α)
    (γ := Finsupp.single (Sum.inl i) 1) (δ := 0) (k := 0) (by simp [vOrderWeight])
  rwa [XMonomial_single_one, DMonomial_zero, mul_one] at h

theorem D_inl_mem_vRingFiltration_zero (R α : Type*) [CommRing R] (i : α) :
    D R (Sum.inl i : α ⊕ Unit) ∈ vRingFiltration R α 0 := by
  have h := XMonomial_mul_DMonomial_mem_vRingFiltration (R := R) (α := α)
    (γ := 0) (δ := Finsupp.single (Sum.inl i) 1) (k := 0) (by simp [vOrderWeight])
  rwa [XMonomial_zero, DMonomial_single_one, one_mul] at h

theorem eulerOp_inr_mem_vRingFiltration_zero (R α : Type*) [CommRing R] :
    eulerOp R (Sum.inr () : α ⊕ Unit) ∈ vRingFiltration R α 0 := by
  have h := XMonomial_mul_DMonomial_mem_vRingFiltration (R := R) (α := α)
    (γ := Finsupp.single (Sum.inr ()) 1) (δ := Finsupp.single (Sum.inr ()) 1) (k := 0)
    (by simp [vOrderWeight])
  rwa [XMonomial_single_one, DMonomial_single_one, ← eulerOp_def] at h

/-- An increasing `ℤ`-indexed module `V`-filtration along `{t = 0}` on a left
`WeylAlgebra R (α ⊕ Unit)`-module `M`. -/
structure IsVFiltration (R α : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] (V : ℤ → Submodule R M) : Prop where
  mono : Monotone V
  exhaustive : (⨆ k : ℤ, V k) = ⊤
  smul_X_inr : ∀ (k : ℤ) {m : M}, m ∈ V k → X R (Sum.inr () : α ⊕ Unit) • m ∈ V (k - 1)
  smul_D_inr : ∀ (k : ℤ) {m : M}, m ∈ V k → D R (Sum.inr () : α ⊕ Unit) • m ∈ V (k + 1)
  smul_X_inl : ∀ (i : α) (k : ℤ) {m : M}, m ∈ V k → X R (Sum.inl i : α ⊕ Unit) • m ∈ V k
  smul_D_inl : ∀ (i : α) (k : ℤ) {m : M}, m ∈ V k → D R (Sum.inl i : α ⊕ Unit) • m ∈ V k

theorem IsVFiltration.smul_eulerOp_inr {R α M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] {V : ℤ → Submodule R M} (hV : IsVFiltration R α V)
    (k : ℤ) {m : M} (hm : m ∈ V k) : eulerOp R (Sum.inr () : α ⊕ Unit) • m ∈ V k := by
  rw [eulerOp_def, mul_smul]
  simpa [add_sub_cancel_right] using hV.smul_X_inr (k + 1) (hV.smul_D_inr k hm)

/-- Graded piece `gr^V_k(M) = V_k(M) / V_{k - 1}(M)` of a `ℤ`-indexed filtration `V`. -/
abbrev vGradedPiece {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (V : ℤ → Submodule R M) (k : ℤ) : Type _ :=
  ↥(V k) ⧸ (V (k - 1)).comap (V k).subtype

/-- Unipotent algebraic nearby-cycle graded piece `ψ_{t, 1}(M) := gr^V_0(M) = V_0(M) / V_{-1}(M)`.
-/
abbrev nearbyGradedPiece {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (V : ℤ → Submodule R M) : Type _ := vGradedPiece V 0

/-- Unipotent algebraic vanishing-cycle graded piece `ϕ_{t, 1}(M) := gr^V_1(M) = V_1(M) / V_0(M)`.
-/
abbrev vanishingGradedPiece {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (V : ℤ → Submodule R M) : Type _ := vGradedPiece V 1

/-- **Kashiwara–Malgrange filtration**: a `V`-filtration carrying a monic indicial polynomial
`b ∈ R[X]` such that `b(θ_t + k)` maps `V_k(M)` into `V_{k - 1}(M)` for every `k ∈ ℤ`. -/
@[expose]
def IsKashiwaraMalgrangeFiltration (R α : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module (WeylAlgebra R (α ⊕ Unit)) M] (V : ℤ → Submodule R M) : Prop :=
  IsVFiltration R α V ∧ ∃ b : R[X], b.Monic ∧ ∀ (k : ℤ) {m : M}, m ∈ V k →
    Polynomial.aeval
      (eulerOp R (Sum.inr () : α ⊕ Unit) + algebraMap R (WeylAlgebra R (α ⊕ Unit)) (k : R)) b •
        m ∈ V (k - 1)

/-- Constructive `V`-filtration on the smooth polynomial `D`-module `MvPolynomial (α ⊕ Unit) R`:
`V_k = t^{max(0, -k)} R[x, t]`, consisting of polynomials whose support exponents satisfy
`-γ(inr ()) ≤ k`. -/
@[expose]
def mvPolyVFiltration (R α : Type*) [CommRing R] (k : ℤ) :
    Submodule R (MvPolynomial (α ⊕ Unit) R) where
  carrier := { p | ∀ γ ∈ p.support, -((γ (Sum.inr ()) : ℤ)) ≤ k }
  zero_mem' := by simp
  add_mem' {p q} hp hq γ hγ := by
    classical
    rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
    · exact hp γ h
    · exact hq γ h
  smul_mem' r {p} hp γ hγ := hp γ (MvPolynomial.support_smul hγ)

theorem mem_mvPolyVFiltration_iff {R α : Type*} [CommRing R] {k : ℤ}
    {p : MvPolynomial (α ⊕ Unit) R} :
    p ∈ mvPolyVFiltration R α k ↔ ∀ γ ∈ p.support, -((γ (Sum.inr ()) : ℤ)) ≤ k := Iff.rfl

theorem mvPolyVFiltration_eq_top_of_nonneg (R α : Type*) [CommRing R] {k : ℤ} (hk : 0 ≤ k) :
    mvPolyVFiltration R α k = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ ↦ by omega

theorem isVFiltration_mvPolyVFiltration (R α : Type*) [CommRing R] :
    IsVFiltration R α (mvPolyVFiltration R α) where
  mono {_ _} hkl _ hp γ hγ := (hp γ hγ).trans hkl
  exhaustive := eq_top_iff.mpr fun p _ ↦ Submodule.mem_iSup_of_mem (0 : ℤ)
    ((mvPolyVFiltration_eq_top_of_nonneg R α le_rfl).symm ▸ Submodule.mem_top)
  smul_X_inr k {p} hp := by
    classical
    rw [X_smul_mvPolynomial_eq, p.as_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun β hβ γ hγ ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at hγ
    have hγeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
    subst hγeq; have := hp β hβ; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  smul_D_inr k {p} hp := by
    classical
    rw [D_smul_mvPolynomial_eq, p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun β hβ γ hγ ↦ ?_
    rw [MvPolynomial.pderiv_monomial] at hγ
    have hγeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
    subst hγeq; have := hp β hβ; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  smul_X_inl i k {p} hp := by
    classical
    rw [X_smul_mvPolynomial_eq, p.as_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun β hβ γ hγ ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at hγ
    have hγeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
    subst hγeq; simpa [Finsupp.single_apply] using hp β hβ
  smul_D_inl i k {p} hp := by
    classical
    rw [D_smul_mvPolynomial_eq, p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun β hβ γ hγ ↦ ?_
    rw [MvPolynomial.pderiv_monomial] at hγ
    have hγeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
    subst hγeq; simpa [Finsupp.single_apply] using hp β hβ

/-- `mvPolyVFiltration R α` is a Kashiwara–Malgrange filtration with indicial polynomial `b(s) = s`
over every commutative ring `R`. -/
theorem isKashiwaraMalgrangeFiltration_mvPolyVFiltration (R α : Type*) [CommRing R] :
    IsKashiwaraMalgrangeFiltration R α (mvPolyVFiltration R α) := by
  refine ⟨isVFiltration_mvPolyVFiltration R α, Polynomial.X, Polynomial.monic_X, fun k p hp γ hγ ↦
    ?_⟩
  rw [Polynomial.aeval_X, add_smul, algebraMap_smul_mvPolynomial] at hγ
  have hne : (((eulerOp R (Sum.inr () : α ⊕ Unit) • p) + (k : R) • p)).coeff γ ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hγ
  rw [show ((eulerOp R (Sum.inr () : α ⊕ Unit) • p) + (k : R) • p).coeff γ =
        (eulerOp R (Sum.inr () : α ⊕ Unit) • p).coeff γ + ((k : R) • p).coeff γ from rfl,
    coeff_eulerOp_smul_mvPolynomial, MvPolynomial.coeff_smul, smul_eq_mul, ← add_mul] at hne
  have hp_mem : γ ∈ p.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hsum_ne : ((γ (Sum.inr ()) : ℤ) + k : ℤ) ≠ 0 := fun h0 ↦
    left_ne_zero_of_mul hne (by rw [← Int.cast_natCast, ← Int.cast_add, h0, Int.cast_zero])
  have hle := hp γ hp_mem
  omega

/-- Smooth vanishing-cycle vanishing: along `{t = 0}`, the vanishing graded piece `ϕ_{t, 1}` of
`MvPolynomial (α ⊕ Unit) R` is zero (`Subsingleton`). -/
theorem subsingleton_vanishingGradedPiece_mvPoly (R α : Type*) [CommRing R] :
    Subsingleton (vanishingGradedPiece (mvPolyVFiltration R α)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (Submodule.Quotient.eq _).mpr ?_
  change a - b ∈ mvPolyVFiltration R α (1 - 1)
  rw [sub_self, mvPolyVFiltration_eq_top_of_nonneg R α le_rfl]; exact Submodule.mem_top

/-- Smooth nearby-cycle nontriviality: when `[Nontrivial R]`, `ψ_{t, 1}` of
`MvPolynomial (α ⊕ Unit) R` is nontrivial, witnessed by the residue class of `1`. -/
theorem nontrivial_nearbyGradedPiece_mvPoly (R α : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (nearbyGradedPiece (mvPolyVFiltration R α)) := by
  have h1 : (1 : MvPolynomial (α ⊕ Unit) R) ∈ mvPolyVFiltration R α 0 := by
    rw [mvPolyVFiltration_eq_top_of_nonneg R α le_rfl]; exact Submodule.mem_top
  refine ⟨⟨Submodule.Quotient.mk ⟨1, h1⟩, 0, fun h ↦ ?_⟩⟩
  have hmem : (1 : MvPolynomial (α ⊕ Unit) R) ∈ mvPolyVFiltration R α (0 - 1) :=
    Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h)
  have h0supp : (0 : α ⊕ Unit →₀ ℕ) ∈ (1 : MvPolynomial (α ⊕ Unit) R).support := by
    classical
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one]; exact one_ne_zero
  have hbad := hmem 0 h0supp
  simp at hbad

end VFiltration

/-! ### 2. Exact Monomial-Power `b`-Functions and Kashiwara's Rationality Theorem -/

section BernsteinSatoExactAndRationality

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {K : Type*} [Field K] :
    ∀ (m : ℕ) {c : ℕ → K} {b : K[X]},
      (∀ i < m, ∀ j < m, c i = c j → i = j) →
      (∀ j < m, b.eval (c j) = 0) →
      (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (c j))) ∣ b
  | 0, _, _, _, _ => by simp
  | m + 1, c, b, hinj, hroot => by
    obtain ⟨q, rfl⟩ := prod_X_sub_C_dvd_of_eval_eq_zero m
      (fun i hi j hj hij ↦ hinj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
      (fun j hj ↦ hroot j (Nat.lt_succ_of_lt hj))
    have hprod_ne :
        (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (c j))).eval (c m) ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun heq ↦ absurd (hinj m (Nat.lt_succ_self m) j
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)) heq) (Nat.ne_of_gt (Finset.mem_range.mp hj))
    have hqm : q.IsRoot (c m) := by
      have hm := hroot m (Nat.lt_succ_self m)
      rw [Polynomial.eval_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left hprod_ne
    rw [Finset.prod_range_succ]
    exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.mpr hqm)

private lemma polyRelation_of_parametric {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    {b : K[X]} {P : WeylAlgebra K[X] σ}
    (hP : polyToRatFuncWeylAlgHom K σ P • fsShiftGen K σ f =
      algebraMap K[X] (RatFunc K) b • fsGen K σ f) :
    let fP : MvPolynomial σ K[X] := MvPolynomial.map Polynomial.C f
    P • (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) = b • ⟨1⟩ := by
  intro fP
  have hmap_C : MvPolynomial.map (algebraMap K[X] (RatFunc K)) fP =
      MvPolynomial.map (algebraMap K (RatFunc K)) f := by
    rw [MvPolynomial.map_map, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C]
  let ι : TwistedLoc K[X] σ Polynomial.X fP →+ ParametricFsModule K σ f :=
    (TwistedLoc.congr RatFunc.algebraMap_X hmap_C).toAddMonoidHom.comp
      (TwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)))
  have hι_inj : Function.Injective ι := by
    refine (TwistedLoc.congr _ _).injective.comp fun _ _ h ↦ TwistedLoc.ext ?_
    have hval := congrArg TwistedLoc.val h
    rw [TwistedLoc.val_mapScalars, TwistedLoc.val_mapScalars] at hval
    refine (Localization.awayMap_injective_iff.mpr fun g hg ↦ ?_) hval
    have hg0 := MvPolynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K))
      (hg.trans (map_zero _).symm)
    exact ⟨0, by rw [hg0, mul_zero]⟩
  have hι_smul : ∀ (Q : WeylAlgebra K[X] σ) (u : TwistedLoc K[X] σ Polynomial.X fP),
      ι (Q • u) = polyToRatFuncWeylAlgHom K σ Q • ι u := fun Q u ↦ by
    change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ (Q • u)) = _
    rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul,
      polyToRatFuncWeylAlgHom_def, ← coe_mapScalarsAlgHom]; rfl
  have hι_pow : ∀ m : ℕ, ι ⟨algebraMap _ _ (fP ^ m)⟩ = fsPowGen K σ f m := fun m ↦
    (TwistedLoc.congr_mapScalars_pow (algebraMap K[X] (RatFunc K)) RatFunc.algebraMap_X
      hmap_C m).trans (fsPowGen_def K σ f m).symm
  apply hι_inj
  rw [show (⟨algebraMap _ _ fP⟩ : TwistedLoc K[X] σ Polynomial.X fP) = ⟨algebraMap _ _ (fP ^ 1)⟩
      by ext; rw [pow_one],
    show (⟨1⟩ : TwistedLoc K[X] σ Polynomial.X fP) = ⟨algebraMap _ _ (fP ^ 0)⟩
      by ext; rw [pow_zero, map_one],
    hι_smul, hι_pow, fsPowGen_one, hP, weyl_scalar_smul_eq b, hι_smul, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ),
    ← weyl_scalar_smul_eq, hι_pow, fsPowGen_zero]

private noncomputable def powAwayAlgHom {R σ : Type*} [CommRing R] (f : MvPolynomial σ R)
    (r : ℕ) : Localization.Away (f ^ r) →ₐ[MvPolynomial σ R] Localization.Away f :=
  let hu : IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away f) (f ^ r)) :=
    (map_pow (algebraMap (MvPolynomial σ R) (Localization.Away f)) f r) ▸
      (IsLocalization.Away.algebraMap_isUnit f).pow r
  { IsLocalization.Away.lift (f ^ r) hu with commutes' := IsLocalization.Away.lift_eq (f ^ r) hu }

private lemma powAwayAlgHom_locPderiv {R σ : Type*} [CommRing R] (f : MvPolynomial σ R) (r : ℕ)
    (l : σ) (u : Localization.Away (f ^ r)) :
    powAwayAlgHom f r (locPderiv R (f ^ r) l u) = locPderiv R f l (powAwayAlgHom f r u) := by
  let ψ := powAwayAlgHom f r
  let _ : MulAction (Localization.Away (f ^ r)) (Localization.Away f) :=
    MulAction.compHom _ ψ.toRingHom.toMonoidHom
  exact congrFun (IsLocalization.eq_of_leibniz (Submonoid.powers (f ^ r))
    (δ₁ := fun z ↦ ψ (locPderiv R (f ^ r) l z))
    (δ₂ := fun z ↦ locPderiv R f l (ψ z))
    (fun _ _ ↦ by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun _ _ ↦ by rw [map_mul, Derivation.leibniz]; rfl)
    (fun p ↦ by rw [locPderiv_algebraMap, ψ.commutes, ψ.commutes, locPderiv_algebraMap])) u

private lemma powAwayAlgHom_logDeriv {R σ : Type*} [CommRing R] (f : MvPolynomial σ R)
    {r : ℕ} (hr : 1 ≤ r) (l : σ) :
    powAwayAlgHom f r (logDeriv R σ (f ^ r) l) = (r : R) • logDeriv R σ f l := by
  let ψ := powAwayAlgHom f r
  let sfr : Submonoid.powers (f ^ r) := ⟨f ^ r, Submonoid.mem_powers _⟩
  let sf : Submonoid.powers f := ⟨f, Submonoid.mem_powers _⟩
  have hu : IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away f) (f ^ r)) :=
    (map_pow (algebraMap (MvPolynomial σ R) (Localization.Away f)) f r) ▸
      (IsLocalization.Away.algebraMap_isUnit f).pow r
  apply hu.mul_right_inj.mp
  calc algebraMap _ _ (f ^ r) * ψ (logDeriv R σ (f ^ r) l)
      = ψ (algebraMap _ _ (f ^ r) * logDeriv R σ (f ^ r) l) := by rw [map_mul, ψ.commutes]
    _ = algebraMap _ _ (MvPolynomial.pderiv l (f ^ r)) := by
        rw [logDeriv_def, IsLocalization.mk'_spec' _ _ sfr, ψ.commutes]
    _ = (r : R) • (algebraMap _ _ (f ^ (r - 1)) * algebraMap _ _ (MvPolynomial.pderiv l f)) := by
        rw [Derivation.leibniz_pow, smul_eq_mul, map_nsmul, map_mul, Nat.cast_smul_eq_nsmul]
    _ = algebraMap _ _ (f ^ r) * ((r : R) • logDeriv R σ f l) := by
        rw [mul_smul_comm, show f ^ r = f ^ (r - 1) * f by rw [← pow_succ, Nat.sub_add_cancel hr],
          map_mul, mul_assoc, logDeriv_def, IsLocalization.mk'_spec' _ _ sf]

private noncomputable def twistedLocPowPullback {R σ : Type*} [CommRing R] (s : R)
    (f : MvPolynomial σ R) {r : ℕ} (hr : 1 ≤ r) :
    TwistedLoc R σ s (f ^ r) →ₗ[WeylAlgebra R σ] TwistedLoc R σ (s * (r : R)) f where
  toFun u := ⟨powAwayAlgHom f r u.val⟩
  map_add' u v := TwistedLoc.ext (map_add _ u.val v.val)
  map_smul' w u := by
    rw [RingHom.id_apply]
    induction w using WeylAlgebra.induction_on generalizing u with
    | halg c =>
      ext; rw [← weyl_scalar_smul_eq, ← weyl_scalar_smul_eq, TwistedLoc.val_smul,
        TwistedLoc.val_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Localization.Away (f ^ r)),
        (powAwayAlgHom f r).commutes,
        ← IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Localization.Away f)]
    | hX j =>
      ext; simp only [val_X_smul_twistedLoc, map_mul, (powAwayAlgHom f r).commutes]
    | hD l =>
      ext; simp only [val_D_smul_twistedLoc]
      rw [map_add, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Localization.Away (f ^ r)),
        (powAwayAlgHom f r).commutes,
        ← IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Localization.Away f),
        ← Algebra.smul_def, powAwayAlgHom_locPderiv, map_mul, powAwayAlgHom_logDeriv f hr l,
        smul_mul_assoc, smul_smul]
    | hadd _ _ ih₁ ih₂ =>
      rw [add_smul, add_smul, ← ih₁, ← ih₂]; ext; exact map_add _ _ _
    | hmul _ _ ih₁ ih₂ => rw [mul_smul, ih₁, ih₂, mul_smul]

/-- **Exact Bernstein–Sato polynomial of a coordinate power**: over any characteristic-zero field
`K` and finite index type `σ`, for `i : σ` and `1 ≤ r`,
`bernsteinSatoPolynomial K σ (X_i ^ r) = ∏_{j = 0}^{r - 1} (X + (j + 1) / r)`. -/
theorem bernsteinSatoPolynomial_X_pow_eq {K σ : Type*} [Field K] [CharZero K] [Finite σ] (i : σ)
    {r : ℕ} (hr : 1 ≤ r) :
    bernsteinSatoPolynomial K σ (MvPolynomial.X i ^ r) =
      ∏ j ∈ Finset.range r, (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : K) / (r : K))) := by
  let xi : MvPolynomial σ K := MvPolynomial.X i
  let xr : MvPolynomial σ K := xi ^ r
  let hr0 : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℕ → K := fun j ↦ -(((j + 1 : ℕ) : K) / (r : K))
  let Q : K[X] := ∏ j ∈ Finset.range r,
    (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : K) / (r : K)))
  have hQ_eq : Q = ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (c j)) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [c, sub_eq_add_neg]
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C _
  have hdvd1 : bernsteinSatoPolynomial K σ xr ∣ Q := bernsteinSatoPolynomial_X_pow_dvd i hr
  have hdvd2 : Q ∣ bernsteinSatoPolynomial K σ xr := by
    rw [hQ_eq]
    refine prod_X_sub_C_dvd_of_eval_eq_zero r (fun j₁ _ j₂ _ h ↦ ?_) (fun j hj ↦ ?_)
    · have h1 : ((j₁ + 1 : ℕ) : K) = ((j₂ + 1 : ℕ) : K) :=
        (div_left_inj₀ hr0).mp (neg_inj.mp h)
      exact Nat.succ.inj (Nat.cast_injective h1)
    · rcases (mem_bernsteinSatoIdeal_iff (K := K) (σ := σ)).mp
          (bernsteinSatoPolynomial_mem_bernsteinSatoIdeal (K := K) (σ := σ) xr) with ⟨_, hmem, hP⟩
      rcases (mem_parametricSubalgebra_iff K σ).mp hmem with ⟨P, rfl⟩
      have hpoly := polyRelation_of_parametric xr hP
      let xrP : MvPolynomial σ K[X] := MvPolynomial.map Polynomial.C xr
      let ev : K[X] →ₐ[K] K := Polynomial.aeval (c j)
      have hmap_ev : MvPolynomial.map ev.toRingHom xrP = xr := by
        rw [MvPolynomial.map_map, show ev.toRingHom.comp Polynomial.C = RingHom.id K from
          RingHom.ext fun a ↦ ev.commutes a, MvPolynomial.map_id]
      have hev_X : ev.toRingHom Polynomial.X = c j := by change ev Polynomial.X = _; simp [ev]
      let sp : TwistedLoc K[X] σ Polynomial.X xrP →+ TwistedLoc K σ (c j) xr :=
        (TwistedLoc.congr hev_X hmap_ev).toAddMonoidHom.comp (TwistedLoc.mapScalars ev.toRingHom)
      have hsp_smul : ∀ (W : WeylAlgebra K[X] σ) (u : TwistedLoc K[X] σ Polynomial.X xrP),
          sp (W • u) = mapScalars ev.toRingHom W • sp u := fun W u ↦ by
        change TwistedLoc.congr _ _ (TwistedLoc.mapScalars _ (W • u)) = _
        rw [TwistedLoc.mapScalars_weylSMul, (TwistedLoc.congr _ _).map_smul]; rfl
      have hsp1 : sp ⟨algebraMap _ _ xrP⟩ = ⟨algebraMap _ _ xr⟩ := by
        rw [show (⟨algebraMap _ _ xrP⟩ : TwistedLoc K[X] σ Polynomial.X xrP) =
              ⟨algebraMap _ _ (xrP ^ 1)⟩ by ext; rw [pow_one],
          show (⟨algebraMap _ _ xr⟩ : TwistedLoc K σ (c j) xr) =
              ⟨algebraMap _ _ (xr ^ 1)⟩ by ext; rw [pow_one]]
        exact TwistedLoc.congr_mapScalars_pow ev.toRingHom hev_X hmap_ev 1
      have hsp0 : sp ⟨1⟩ = ⟨1⟩ := by
        rw [show (⟨1⟩ : TwistedLoc K[X] σ Polynomial.X xrP) =
              ⟨algebraMap _ _ (xrP ^ 0)⟩ by ext; rw [pow_zero, map_one],
          show (⟨1⟩ : TwistedLoc K σ (c j) xr) =
              ⟨algebraMap _ _ (xr ^ 0)⟩ by ext; rw [pow_zero, map_one]]
        exact TwistedLoc.congr_mapScalars_pow ev.toRingHom hev_X hmap_ev 0
      let P₀ : WeylAlgebra K σ := mapScalars ev.toRingHom P
      have hrel₀ : P₀ • (⟨algebraMap _ _ xr⟩ : TwistedLoc K σ (c j) xr) =
          (bernsteinSatoPolynomial K σ xr).eval (c j) • ⟨1⟩ := by
        have h := congrArg sp hpoly
        rwa [hsp_smul, hsp1,
          weyl_scalar_smul_eq (bernsteinSatoPolynomial K σ xr), hsp_smul, mapScalars_algebraMap,
          show ev.toRingHom (bernsteinSatoPolynomial K σ xr) =
            (bernsteinSatoPolynomial K σ xr).eval (c j) from Polynomial.aeval_def _ _,
          ← weyl_scalar_smul_eq, hsp0] at h
      have hcj_mul : c j * (r : K) = (0 : K) - ((j + 1 : ℕ) : K) := by
        simp [c, div_mul_cancel₀ _ hr0]
      let Φ : TwistedLoc K σ (c j) xr →ₗ[WeylAlgebra K σ] Localization.Away xi :=
        (twistedLocZeroLinearEquiv K σ xi).toLinearMap.comp <|
          (TwistedLoc.shiftPowLinearEquiv (0 : K) xi (j + 1)).symm.toLinearMap.comp <|
            (TwistedLoc.congr hcj_mul (rfl : xi = xi)).toLinearMap.comp
              (twistedLocPowPullback (c j) xi hr)
      let sj1 : Submonoid.powers xi := ⟨xi ^ (j + 1), j + 1, rfl⟩
      have hΦ0 : Φ ⟨1⟩ = IsLocalization.mk' (Localization.Away xi) 1 sj1 := by
        change twistedLocZeroLinearEquiv K σ xi
          ((TwistedLoc.shiftPowLinearEquiv (0 : K) xi (j + 1)).symm
            (TwistedLoc.congr hcj_mul rfl (twistedLocPowPullback (c j) xi hr ⟨1⟩))) = _
        have hp0 : twistedLocPowPullback (c j) xi hr ⟨1⟩ =
            ⟨algebraMap (MvPolynomial σ K) (Localization.Away xi) 1⟩ :=
          TwistedLoc.ext ((map_one (powAwayAlgHom xi r)).trans (map_one _).symm)
        rw [hp0, TwistedLoc.congr_algebraMap, twistedLocZeroLinearEquiv_apply,
          TwistedLoc.val_shiftPowLinearEquiv_symm_apply, map_one, mul_one]
      have hΦ1 : Φ ⟨algebraMap _ _ xr⟩ =
          algebraMap (MvPolynomial σ K) (Localization.Away xi) (xi ^ (r - (j + 1))) := by
        change twistedLocZeroLinearEquiv K σ xi
          ((TwistedLoc.shiftPowLinearEquiv (0 : K) xi (j + 1)).symm
            (TwistedLoc.congr hcj_mul rfl
              (twistedLocPowPullback (c j) xi hr
                ⟨algebraMap (MvPolynomial σ K) (Localization.Away xr) xr⟩))) = _
        have hp1 : twistedLocPowPullback (c j) xi hr
            ⟨algebraMap (MvPolynomial σ K) (Localization.Away xr) xr⟩ =
            ⟨algebraMap (MvPolynomial σ K) (Localization.Away xi) xr⟩ :=
          TwistedLoc.ext ((powAwayAlgHom xi r).commutes xr)
        rw [hp1, TwistedLoc.congr_algebraMap, twistedLocZeroLinearEquiv_apply,
          TwistedLoc.val_shiftPowLinearEquiv_symm_apply]
        apply (IsLocalization.map_units (Localization.Away xi) sj1).mul_right_inj.mp
        change algebraMap _ _ (xi ^ (j + 1)) * _ = algebraMap _ _ (xi ^ (j + 1)) * _
        rw [← mul_assoc, IsLocalization.mk'_spec' _ 1 sj1, map_one, one_mul, ← map_mul,
          ← pow_add, show j + 1 + (r - (j + 1)) = r by omega]
      have hloc := (mvPolyToLocalizationLinearMap K xi).map_smul P₀ (xi ^ (r - (j + 1)))
      rw [mvPolyToLocalizationLinearMap_apply, mvPolyToLocalizationLinearMap_apply] at hloc
      have hact := congrArg Φ hrel₀
      rw [Φ.map_smul, hΦ1, weyl_scalar_smul_eq ((bernsteinSatoPolynomial K σ xr).eval (c j)),
        Φ.map_smul, IsScalarTower.algebraMap_smul (WeylAlgebra K σ), hΦ0, ← hloc] at hact
      have hmul := congrArg
        (algebraMap (MvPolynomial σ K) (Localization.Away xi) (xi ^ (j + 1)) * ·) hact
      change algebraMap _ _ (xi ^ (j + 1)) * algebraMap _ _ (P₀ • (xi ^ (r - (j + 1)))) =
        algebraMap _ _ (xi ^ (j + 1)) *
          ((bernsteinSatoPolynomial K σ xr).eval (c j) • IsLocalization.mk' _ 1 sj1) at hmul
      rw [← map_mul, mul_smul_comm ((bernsteinSatoPolynomial K σ xr).eval (c j)),
        IsLocalization.mk'_spec' _ 1 sj1, map_one, Algebra.smul_def, mul_one,
        IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (Localization.Away xi),
        MvPolynomial.algebraMap_eq] at hmul
      have hpoly_eq := IsLocalization.injective (Localization.Away xi)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero i))) hmul
      have hcc := congrArg MvPolynomial.constantCoeff hpoly_eq
      simpa [xi, zero_pow (Nat.succ_ne_zero j)] using hcc.symm
  exact Polynomial.eq_of_monic_of_associated (monic_bernsteinSatoPolynomial xr) hQ_monic
    (associated_of_dvd_dvd hdvd1 hdvd2)

/-- **Kashiwara's Rationality Theorem** (M. Kashiwara, *B-functions and holonomic systems.
Rationality of roots of B-functions*, Invent. Math. **38** (1976/77), no. 1, 33–53, Theorem 0.1):
over any characteristic-zero field `K` and finite index set `σ`, for every nonzero polynomial
`f ∈ K[x_i | i ∈ σ]`, the Bernstein–Sato polynomial `bernsteinSatoPolynomial K σ f` factors
completely into monic linear factors `X - q` whose roots `q ∈ ℚ` are strictly negative rational
numbers. -/
megatheorem kashiwara_bernsteinSato_roots_neg_rat {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ R : Multiset ℚ, (∀ q ∈ R, q < 0) ∧
      bernsteinSatoPolynomial K σ f =
        (R.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod

/-- Every root in `K` of `bernsteinSatoPolynomial K σ f` (`f ≠ 0`) is the image `(q : K)` of a
strictly negative rational number `q < 0`. -/
@[megatheorem_corollary]
theorem exists_neg_rat_of_isRoot_bernsteinSatoPolynomial {K σ : Type*} [Field K] [CharZero K]
    [Finite σ] {f : MvPolynomial σ K} (hf : f ≠ 0) {r : K}
    (hr : (bernsteinSatoPolynomial K σ f).IsRoot r) :
    ∃ q : ℚ, q < 0 ∧ (q : K) = r := by
  obtain ⟨R, hneg, hfac⟩ := kashiwara_bernsteinSato_roots_neg_rat hf
  change (bernsteinSatoPolynomial K σ f).eval r = 0 at hr
  rw [hfac, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hr
  rcases Multiset.mem_map.mp hr with ⟨q, hqR, hq0⟩
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hq0
  exact ⟨q, hneg q hqR, hq0.symm⟩

/-- For `f ≠ 0`, `bernsteinSatoPolynomial K σ f` never vanishes at any nonnegative rational `(q:K)`.
-/
@[megatheorem_corollary]
theorem eval_nonneg_rat_bernsteinSatoPolynomial_ne_zero {K σ : Type*} [Field K] [CharZero K]
    [Finite σ] {f : MvPolynomial σ K} (hf : f ≠ 0) {q : ℚ} (hq : 0 ≤ q) :
    (bernsteinSatoPolynomial K σ f).eval (q : K) ≠ 0 := fun hr ↦ by
  obtain ⟨q', hq'_neg, hqq'⟩ := exists_neg_rat_of_isRoot_bernsteinSatoPolynomial hf hr
  have heq : q' = q := Rat.cast_injective hqq'
  linarith

/-- Every root in `K` of the local Bernstein–Sato polynomial `localBernsteinSatoPolynomial K σ f x`
(`f ≠ 0`) is the image `(q : K)` of a strictly negative rational number `q < 0`. -/
@[megatheorem_corollary]
theorem exists_neg_rat_of_isRoot_localBernsteinSatoPolynomial {K σ : Type*} [Field K] [CharZero K]
    [Finite σ] {f : MvPolynomial σ K} (hf : f ≠ 0) (x : σ → K) {r : K}
    (hr : (localBernsteinSatoPolynomial K σ f x).IsRoot r) :
    ∃ q : ℚ, q < 0 ∧ (q : K) = r := by
  obtain ⟨g, hg⟩ := localBernsteinSatoPolynomial_dvd_bernsteinSatoPolynomial f x
  refine exists_neg_rat_of_isRoot_bernsteinSatoPolynomial hf ?_
  change (bernsteinSatoPolynomial K σ f).eval r = 0
  change (localBernsteinSatoPolynomial K σ f x).eval r = 0 at hr
  rw [hg, Polynomial.eval_mul, hr, zero_mul]

/-- Constructive special case of Kashiwara's rationality theorem proved under standard Lean axioms:
for any nonzero constant `c ≠ 0`, `bernsteinSatoPolynomial K σ (C c)` has the empty
negative-rational root multiset `0`. -/
theorem bernsteinSatoPolynomial_C_roots_empty {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    {c : K} (hc : c ≠ 0) :
    ∃ R : Multiset ℚ, (∀ q ∈ R, q < 0) ∧
      bernsteinSatoPolynomial K σ (MvPolynomial.C c) =
        (R.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod :=
  ⟨0, by simp, by rw [bernsteinSatoPolynomial_C hc]; simp⟩

/-- Constructive special case of Kashiwara's rationality theorem proved under standard Lean axioms:
for any coordinate power `X_i ^ r` (`1 ≤ r`), `bernsteinSatoPolynomial K σ (X_i ^ r)` factors over
`R = { -1/r, -2/r, …, -r/r } ⊆ ℚ_{< 0}`. -/
theorem bernsteinSatoPolynomial_X_pow_roots_neg_rat {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    (i : σ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ R : Multiset ℚ, (∀ q ∈ R, q < 0) ∧
      bernsteinSatoPolynomial K σ (MvPolynomial.X i ^ r) =
        (R.map fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : K)).prod := by
  let R : Multiset ℚ :=
    (Finset.range r).val.map fun j : ℕ ↦ -(((j + 1 : ℕ) : ℚ) / (r : ℚ))
  refine ⟨R, fun q hq ↦ ?_, ?_⟩
  · rcases Multiset.mem_map.mp hq with ⟨j, _, rfl⟩
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
    have hj_pos : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
    exact neg_lt_zero.mpr (div_pos hj_pos hr_pos)
  · rw [bernsteinSatoPolynomial_X_pow_eq i hr, Finset.prod, Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun j _ ↦ ?_
    simp [sub_eq_add_neg]

end BernsteinSatoExactAndRationality

/-! ### 3. Milnor Algebra Dimension and Steenbrink–Brieskorn Exponents -/

section MilnorAndSteenbrinkExponents

/-- Finite `K`-dimension of the polynomial Milnor algebra of a Brieskorn–Pham polynomial
`∑_i X_i^{a_i}`: `finrank K (MilnorAlgebra (brieskornPham a)) = ∏_i (a_i - 1)`. -/
theorem finrank_milnorAlgebra_brieskornPham {σ K : Type*} [Fintype σ] [Field K] (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : K) ≠ 0) :
    Module.finrank K (MvPolynomial.MilnorAlgebra (MvPolynomial.brieskornPham a : MvPolynomial σ K))
      = ∏ i : σ, (a i - 1) := by
  classical
  exact (Module.finrank_eq_card_basis (MvPolynomial.brieskornPhamMilnorBasis a ha₀)).trans (by simp)

/-- Steenbrink–Brieskorn spectral exponent `q(m) = ∑_{i ∈ σ} (m_i + 1) / a_i ∈ ℚ` indexed by a
monomial box multi-index `m : ∀ i : σ, Fin (a i - 1)`. -/
@[expose]
def brieskornExponent {σ : Type*} [Fintype σ] (a : σ → ℕ) (m : ∀ i : σ, Fin (a i - 1)) : ℚ :=
  ∑ i : σ, (((m i : ℕ) + 1 : ℚ) / (a i : ℚ))

/-- Full Steenbrink–Brieskorn spectral exponent multiset of `∑_{i ∈ σ} X_i^{a_i}` at the origin. -/
@[expose]
noncomputable def brieskornExponents {σ : Type*} [Fintype σ] (a : σ → ℕ) : Multiset ℚ := by
  classical
  exact Finset.univ.val.map (brieskornExponent a)

@[simp]
theorem card_brieskornExponents {σ : Type*} [Fintype σ] (a : σ → ℕ) :
    (brieskornExponents a).card = ∏ i : σ, (a i - 1) := by
  classical
  simp [brieskornExponents]

/-- Over a characteristic-zero field `K`, the cardinality of `brieskornExponents a` (`∀ i, 1 ≤ a i`)
equals `finrank K` of the Brieskorn–Pham Milnor algebra. -/
theorem card_brieskornExponents_eq_finrank_milnorAlgebra {σ K : Type*} [Fintype σ] [Field K]
    [CharZero K] {a : σ → ℕ} (ha : ∀ i, 1 ≤ a i) :
    (brieskornExponents a).card =
      Module.finrank K
        (MvPolynomial.MilnorAlgebra (MvPolynomial.brieskornPham a : MvPolynomial σ K)) := by
  rw [card_brieskornExponents, finrank_milnorAlgebra_brieskornPham a
    (fun i ↦ Nat.cast_ne_zero.mpr (by have := ha i; omega))]

/-- **Strict Steenbrink interval bounds**: when `[Nonempty σ]` and `∀ i, 2 ≤ a i`, every
Brieskorn–Pham exponent `q ∈ brieskornExponents a` satisfies `0 < q < |σ|`. -/
theorem brieskornExponents_pos_and_lt_card {σ : Type*} [Fintype σ] [Nonempty σ] {a : σ → ℕ}
    (ha : ∀ i, 2 ≤ a i) {q : ℚ} (hq : q ∈ brieskornExponents a) :
    0 < q ∧ q < (Fintype.card σ : ℚ) := by
  classical
  rw [brieskornExponents] at hq
  rcases Multiset.mem_map.mp hq with ⟨m, _, rfl⟩
  have hpos_i : ∀ i : σ, 0 < (((m i : ℕ) + 1 : ℚ) / (a i : ℚ)) := fun i ↦ by
    have ha_pos : (0 : ℚ) < (a i : ℚ) := by exact_mod_cast (show 0 < a i by have := ha i; omega)
    exact div_pos (by positivity) ha_pos
  have hlt_i : ∀ i : σ, (((m i : ℕ) + 1 : ℚ) / (a i : ℚ)) < 1 := fun i ↦ by
    have ha_pos : (0 : ℚ) < (a i : ℚ) := by exact_mod_cast (show 0 < a i by have := ha i; omega)
    rw [div_lt_one ha_pos]
    exact_mod_cast (show (m i : ℕ) + 1 < a i by have := (m i).2; have := ha i; omega)
  refine ⟨Finset.sum_pos (fun i _ ↦ hpos_i i) Finset.univ_nonempty, ?_⟩
  calc ∑ i : σ, (((m i : ℕ) + 1 : ℚ) / (a i : ℚ))
      < ∑ _i : σ, (1 : ℚ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt_i i
    _ = (Fintype.card σ : ℚ) := by simp

/-- **Steenbrink–Hodge spectral symmetry**: for `∀ i, 2 ≤ a i`, the multiset `brieskornExponents a`
is invariant under `q ↦ |σ| - q`. -/
theorem map_sub_card_brieskornExponents {σ : Type*} [Fintype σ] {a : σ → ℕ}
    (ha : ∀ i, 2 ≤ a i) :
    (brieskornExponents a).map (fun q ↦ (Fintype.card σ : ℚ) - q) = brieskornExponents a := by
  classical
  let invIdx : (∀ i : σ, Fin (a i - 1)) ≃ (∀ i : σ, Fin (a i - 1)) :=
    { toFun := fun m i ↦ ⟨a i - 2 - (m i : ℕ), by have := (m i).2; have := ha i; omega⟩
      invFun := fun m i ↦ ⟨a i - 2 - (m i : ℕ), by have := (m i).2; have := ha i; omega⟩
      left_inv := fun m ↦ funext fun i ↦ Fin.ext (by dsimp; have := (m i).2; have := ha i; omega)
      right_inv := fun m ↦ funext fun i ↦ Fin.ext (by dsimp; have := (m i).2; have := ha i; omega) }
  have hexp : ∀ m : ∀ i : σ, Fin (a i - 1),
      brieskornExponent a (invIdx m) = (Fintype.card σ : ℚ) - brieskornExponent a m := fun m ↦ by
    have hterm : ∀ i : σ, (((invIdx m i : ℕ) + 1 : ℚ) / (a i : ℚ)) =
        1 - (((m i : ℕ) + 1 : ℚ) / (a i : ℚ)) := fun i ↦ by
      have ha0 : (a i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
      have hnat : (invIdx m i : ℕ) + 1 + ((m i : ℕ) + 1) = a i := by
        dsimp [invIdx]; have := (m i).2; have := ha i; omega
      have hq : (((invIdx m i : ℕ) + 1 : ℚ) + (((m i : ℕ) + 1 : ℚ))) = (a i : ℚ) := by
        exact_mod_cast hnat
      rw [one_sub_div ha0, ← hq]; ring
    simp only [brieskornExponent, hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have huniv : Finset.univ.val.map invIdx = (Finset.univ : Finset (∀ i : σ, Fin (a i - 1))).val :=
    congrArg Finset.val (show Finset.univ.map invIdx.toEmbedding = Finset.univ by ext; simp)
  calc (brieskornExponents a).map (fun q ↦ (Fintype.card σ : ℚ) - q)
      = Finset.univ.val.map (fun m ↦ brieskornExponent a (invIdx m)) := by
          rw [brieskornExponents, Multiset.map_map]
          exact Multiset.map_congr rfl fun m _ ↦ (hexp m).symm
    _ = (Finset.univ.val.map invIdx).map (brieskornExponent a) :=
          (Multiset.map_map (brieskornExponent a) invIdx Finset.univ.val).symm
    _ = brieskornExponents a := by rw [huniv, brieskornExponents]

/-- **Univariate Milnor–Bernstein–Sato degree identity**: for `f = X_0 ^ r` (`1 ≤ r`) on `Fin 1`,
`natDegree (bernsteinSatoPolynomial K (Fin 1) f) = finrank K (MilnorAlgebra f) + 1`. -/
theorem natDegree_bernsteinSatoPolynomial_brieskornPham_fin_one {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (hr : 1 ≤ r) :
    (bernsteinSatoPolynomial K (Fin 1) (MvPolynomial.brieskornPham fun _ : Fin 1 ↦ r)).natDegree =
      Module.finrank K
        (MvPolynomial.MilnorAlgebra
          (MvPolynomial.brieskornPham (fun _ : Fin 1 ↦ r) : MvPolynomial (Fin 1) K)) + 1 := by
  have hbp : (MvPolynomial.brieskornPham (fun _ : Fin 1 ↦ r) : MvPolynomial (Fin 1) K) =
      MvPolynomial.X 0 ^ r := by simp [MvPolynomial.brieskornPham_def]
  rw [finrank_milnorAlgebra_brieskornPham (fun _ : Fin 1 ↦ r)
      (fun _ ↦ Nat.cast_ne_zero.mpr (by omega)),
    Fin.prod_univ_one, hbp, bernsteinSatoPolynomial_X_pow_eq 0 hr,
    Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]
  omega

end MilnorAndSteenbrinkExponents

/-! ### 4. GKZ `A`-Hypergeometric Contiguity and Diagonal Regular Holonomicity -/

section GKZContiguityAndRegularHolonomic

theorem commute_gkzBoxOp_D (R : Type*) [CommRing R] {s : ℕ} (l : Fin s → ℤ) (i₀ : Fin s) :
    Commute (gkzBoxOp R l) (D R i₀) := by
  rw [gkzBoxOp_def]
  exact ((Finset.noncommProd_commute _ _ _ _ fun i _ ↦ (commute_D i₀ i).pow_right _).symm).sub_left
    ((Finset.noncommProd_commute _ _ _ _ fun i _ ↦ (commute_D i₀ i).pow_right _).symm)

/-- **GKZ Euler parameter-shift commutation identity**:
`E_j(B, β + B_{·, i₀}) * D_{i₀} = D_{i₀} * E_j(B, β)`. -/
theorem gkzEulerOp_mul_D (R : Type*) [CommRing R] {t s : ℕ} (B : Matrix (Fin t) (Fin s) ℤ)
    (β : Fin t → R) (i₀ : Fin s) (j : Fin t) :
    gkzEulerOp B (fun k ↦ β k + (B k i₀ : R)) j * D R i₀ = D R i₀ * gkzEulerOp B β j := by
  have hterm : ∀ i : Fin s, ((B j i : R) • eulerOp R i) * D R i₀ =
      D R i₀ * ((B j i : R) • eulerOp R i) -
        if i = i₀ then algebraMap R (WeylAlgebra R (Fin s)) (B j i₀ : R) * D R i₀ else 0 := by
    intro i; split_ifs with hi
    · subst hi; have h1 := eulerOp_mul_D_pow (R := R) (σ := Fin s) i 1
      rw [pow_one, Nat.cast_one] at h1
      rw [smul_mul_assoc, h1, mul_sub, mul_one, smul_sub, mul_smul_comm, Algebra.smul_def,
        Algebra.smul_def]
    · rw [sub_zero, smul_mul_assoc, (commute_eulerOp_D_of_ne hi).eq, mul_smul_comm]
  have hite : (∑ x : Fin s,
      if x = i₀ then algebraMap R (WeylAlgebra R (Fin s)) (B j i₀ : R) * D R i₀ else 0) =
      algebraMap R (WeylAlgebra R (Fin s)) (B j i₀ : R) * D R i₀ := by simp
  rw [gkzEulerOp_def, gkzEulerOp_def, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, hite, map_add, add_mul,
    Algebra.commutes (β j) (D R i₀)]
  abel

namespace GKZModule

open _root_.WeylAlgebra.GKZModule

/-- **GKZ differential contiguity operator**: right multiplication by `D_{i₀}` descends to a
`WeylAlgebra R (Fin s)`-linear map `M_B(β + B_{·, i₀}) →ₗ M_B(β)`. -/
@[expose]
noncomputable def contiguityLinearMap (R : Type*) [CommRing R] {t s : ℕ}
    (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (i₀ : Fin s) :
    GKZModule R B (fun j ↦ β j + (B j i₀ : R)) →ₗ[WeylAlgebra R (Fin s)] GKZModule R B β :=
  lift B (fun j ↦ β j + (B j i₀ : R)) ((gkzIdeal R B β).mkQ (D R i₀))
    (fun l hl ↦ by
      rw [← LinearMap.map_smul, smul_eq_mul, (commute_gkzBoxOp_D R l i₀).eq, ← smul_eq_mul,
        LinearMap.map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (gkzBoxOp_mem_gkzIdeal hl), smul_zero])
    (fun j ↦ by
      rw [← LinearMap.map_smul, smul_eq_mul, gkzEulerOp_mul_D R B β i₀ j, ← smul_eq_mul,
        LinearMap.map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (gkzEulerOp_mem_gkzIdeal B β j), smul_zero])

theorem contiguityLinearMap_mkQ (R : Type*) [CommRing R] {t s : ℕ} (B : Matrix (Fin t) (Fin s) ℤ)
    (β : Fin t → R) (i₀ : Fin s) (P : WeylAlgebra R (Fin s)) :
    contiguityLinearMap R B β i₀ ((gkzIdeal R B (fun j ↦ β j + (B j i₀ : R))).mkQ P) =
      (gkzIdeal R B β).mkQ (P * D R i₀) := by
  rw [contiguityLinearMap, lift_mkQ, ← LinearMap.map_smul, smul_eq_mul]

private lemma eqRec_id_mkQ {R : Type*} [CommRing R] {t s : ℕ} (B : Matrix (Fin t) (Fin s) ℤ)
    {β₁ β₂ : Fin t → R} (h : β₁ = β₂) (P : WeylAlgebra R (Fin s)) :
    (Eq.rec (motive := fun γ _ ↦ GKZModule R B β₁ →ₗ[WeylAlgebra R (Fin s)] GKZModule R B γ)
      LinearMap.id h) ((gkzIdeal R B β₁).mkQ P) = (gkzIdeal R B β₂).mkQ P := by
  subst h; rfl

/-- Commutativity of GKZ contiguity operators along any two coordinate directions `i₁, i₂`. -/
theorem contiguityLinearMap_comp_comm (R : Type*) [CommRing R] {t s : ℕ}
    (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (i₁ i₂ : Fin s)
    (hshift : (fun j ↦ β j + (B j i₁ : R) + (B j i₂ : R)) =
        (fun j ↦ β j + (B j i₂ : R) + (B j i₁ : R)) :=
      funext fun j ↦ add_right_comm (β j) (B j i₁ : R) (B j i₂ : R)) :
    (contiguityLinearMap R B β i₁).comp (contiguityLinearMap R B (fun j ↦ β j + (B j i₁ : R)) i₂) =
      ((contiguityLinearMap R B β i₂).comp
        (contiguityLinearMap R B (fun j ↦ β j + (B j i₂ : R)) i₁)).comp
        (Eq.rec (motive := fun γ _ ↦ GKZModule R B _ →ₗ[WeylAlgebra R (Fin s)] GKZModule R B γ)
          LinearMap.id hshift) := by
  apply hom_ext
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, eqRec_id_mkQ,
    contiguityLinearMap_mkQ, contiguityLinearMap_mkQ, contiguityLinearMap_mkQ,
    contiguityLinearMap_mkQ, one_mul, one_mul, D_mul_D i₂ i₁]

end GKZModule

theorem eulerOp_smul_gkzDiagonal_mkQ_one {K : Type*} [Field K] {s : ℕ} (d : Fin s → ℤ)
    (hd : ∀ i : Fin s, (d i : K) ≠ 0) (β : Fin s → K) (i : Fin s) :
    eulerOp K i • (gkzIdeal K (Matrix.diagonal d) β).mkQ 1 =
      (-(β i / (d i : K))) • (gkzIdeal K (Matrix.diagonal d) β).mkQ 1 := by
  let I := gkzIdeal K (Matrix.diagonal d) β
  have hmem : gkzEulerOp (Matrix.diagonal d) β i ∈ I := gkzEulerOp_mem_gkzIdeal _ β i
  have hzero : I.mkQ (gkzEulerOp (Matrix.diagonal d) β i) = 0 :=
    (Submodule.Quotient.mk_eq_zero I).mpr hmem
  have hdiag : gkzEulerOp (Matrix.diagonal d) β i =
      (d i : K) • eulerOp K i + algebraMap K (WeylAlgebra K (Fin s)) (β i) := by
    rw [gkzEulerOp_def, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; rw [Matrix.diagonal_apply_ne' _ hki, Int.cast_zero, zero_smul]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hrel : (d i : K) • (eulerOp K i • I.mkQ 1) + β i • I.mkQ 1 = 0 := by
    calc (d i : K) • (eulerOp K i • I.mkQ 1) + β i • I.mkQ 1
        = ((d i : K) • eulerOp K i + algebraMap K _ (β i)) • I.mkQ 1 := by
            rw [add_smul, smul_assoc, IsScalarTower.algebraMap_smul]
      _ = I.mkQ (gkzEulerOp (Matrix.diagonal d) β i) := by
            rw [← hdiag, ← LinearMap.map_smul, smul_eq_mul, mul_one]
      _ = 0 := hzero
  have heq : (d i : K) • (eulerOp K i • I.mkQ 1) = (-(β i)) • I.mkQ 1 :=
    eq_neg_of_add_eq_zero_left hrel |>.trans (neg_smul (β i) (I.mkQ 1)).symm
  calc eulerOp K i • I.mkQ 1
      = (d i : K)⁻¹ • ((d i : K) • (eulerOp K i • I.mkQ 1)) := by
          rw [smul_smul, inv_mul_cancel₀ (hd i), one_smul]
    _ = (-(β i / (d i : K))) • I.mkQ 1 := by
          rw [heq, smul_smul]; congr 1; field_simp [hd i]

/-- Every nondegenerate diagonal GKZ module `GKZModule K (Matrix.diagonal d) β` (`∀ i, (d_i : K)≠0`)
has coordinate regular singularities. -/
theorem isCoordinateRegularSingular_gkzModule_diagonal {K : Type*} [Field K] {s : ℕ}
    (d : Fin s → ℤ) (hd : ∀ i : Fin s, (d i : K) ≠ 0) (β : Fin s → K) :
    IsCoordinateRegularSingular K (Fin s) (GKZModule K (Matrix.diagonal d) β) := fun i ↦ by
  let I := gkzIdeal K (Matrix.diagonal d) β
  refine isFuchsianAlong_of_span_eq_top (S := {I.mkQ 1}) (eq_top_iff.mpr fun x _ ↦ ?_) ?_
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective I x
    rw [show I.mkQ w = w • I.mkQ 1 by rw [← LinearMap.map_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ w (Submodule.subset_span rfl)
  · rintro _ rfl
    exact mem_fuchsianWeylSubmodule_of_eulerOp_smul (eulerOp_smul_gkzDiagonal_mkQ_one d hd β i)

private lemma eulerOp_mul_DMonomial {R σ : Type*} [CommRing R] (i : σ) (γ : σ →₀ ℕ) :
    eulerOp R i * DMonomial R γ = DMonomial R γ * (eulerOp R i - (γ i : WeylAlgebra R σ)) := by
  classical
  induction γ using Finsupp.induction with
  | zero => simp
  | single_add j m δ hj _ ih =>
    rw [DMonomial_add, DMonomial_single, ← mul_assoc]
    by_cases hji : j = i
    · subst hji
      rw [eulerOp_mul_D_pow j m, mul_assoc, sub_mul, ih, (Nat.cast_commute m (DMonomial R δ)).eq,
        ← mul_sub, ← mul_assoc, sub_sub, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add,
        add_comm (m : WeylAlgebra R σ)]
    · rw [((commute_eulerOp_D_of_ne (Ne.symm hji)).pow_right m).eq, mul_assoc, ih, ← mul_assoc,
        Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji), zero_add]

private noncomputable def diagAlpha {s : ℕ} (m : ℕ) (c : Fin s → Fin (2 * m + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ if (c i : ℕ) ≤ m then (c i : ℕ) else 0

private noncomputable def diagGamma {s : ℕ} (m : ℕ) (c : Fin s → Fin (2 * m + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ if (c i : ℕ) ≤ m then 0 else (c i : ℕ) - m

private noncomputable def diagNormalForm (K : Type*) [CommRing K] {s : ℕ} (d : Fin s → ℤ)
    (β : Fin s → K) (m : ℕ) (c : Fin s → Fin (2 * m + 1)) : GKZModule K (Matrix.diagonal d) β :=
  (gkzIdeal K (Matrix.diagonal d) β).mkQ
    (XMonomial K (diagAlpha m c) * DMonomial K (diagGamma m c))

private lemma finsupp_le_sum {σ : Type*} (α : σ →₀ ℕ) (i : σ) :
    α i ≤ α.sum fun _ x ↦ x := by
  by_cases hi : i ∈ α.support
  · exact Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private lemma mkQ_monomial_mem_span_diagNormalForm {K : Type*} [Field K] {s : ℕ} (d : Fin s → ℤ)
    (hd : ∀ i : Fin s, (d i : K) ≠ 0) (β : Fin s → K) (m : ℕ) :
    ∀ (N : ℕ) (α γ : Fin s →₀ ℕ),
      (α.sum fun _ x ↦ x) + (γ.sum fun _ x ↦ x) = N → N ≤ m →
      (gkzIdeal K (Matrix.diagonal d) β).mkQ (XMonomial K α * DMonomial K γ) ∈
        Submodule.span K (Set.range (diagNormalForm K d β m)) := by
  let I := gkzIdeal K (Matrix.diagonal d) β
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro α γ hN hNm
    by_cases hred : ∃ i : Fin s, 1 ≤ α i ∧ 1 ≤ γ i
    · rcases hred with ⟨i, hαi, hγi⟩
      let α' : Fin s →₀ ℕ := α - Finsupp.single i 1
      let γ' : Fin s →₀ ℕ := γ - Finsupp.single i 1
      have hα_eq : α = α' + Finsupp.single i 1 := by
        ext j; simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji <;> [ (subst hji; omega); omega ]
      have hγ_eq : γ = Finsupp.single i 1 + γ' := by
        ext j; simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji <;> [ (subst hji; omega); omega ]
      have hsum_α : (α.sum fun _ x ↦ x) = (α'.sum fun _ x ↦ x) + 1 := by
        conv_lhs => rw [hα_eq]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      have hsum_γ : (γ.sum fun _ x ↦ x) = 1 + (γ'.sum fun _ x ↦ x) := by
        conv_lhs => rw [hγ_eq]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      let N' := (α'.sum fun _ x ↦ x) + (γ'.sum fun _ x ↦ x)
      have hN'_lt : N' < N := by omega
      have hprod : XMonomial K α * DMonomial K γ =
          (XMonomial K α' * DMonomial K γ') *
            (eulerOp K i - (γ' i : WeylAlgebra K (Fin s))) := by
        conv_lhs => rw [hα_eq, hγ_eq]
        rw [XMonomial_add, XMonomial_single_one, DMonomial_add, DMonomial_single_one,
          mul_assoc (XMonomial K α'), ← mul_assoc (X K i), ← eulerOp_def,
          eulerOp_mul_DMonomial, ← mul_assoc]
      have hscalar : (eulerOp K i - (γ' i : WeylAlgebra K (Fin s))) • I.mkQ 1 =
          (-(β i / (d i : K)) - (γ' i : K)) • I.mkQ 1 := by
        rw [sub_smul, eulerOp_smul_gkzDiagonal_mkQ_one d hd β i,
          show (γ' i : WeylAlgebra K (Fin s)) = algebraMap K _ (γ' i : K) from
            (map_natCast _ _).symm,
          IsScalarTower.algebraMap_smul, sub_smul]
      have hmkQ : I.mkQ (XMonomial K α * DMonomial K γ) =
          (-(β i / (d i : K)) - (γ' i : K)) • I.mkQ (XMonomial K α' * DMonomial K γ') := by
        calc I.mkQ (XMonomial K α * DMonomial K γ)
            = (XMonomial K α * DMonomial K γ) • I.mkQ 1 := by
                rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
          _ = (XMonomial K α' * DMonomial K γ') •
                ((eulerOp K i - (γ' i : WeylAlgebra K (Fin s))) • I.mkQ 1) := by
                rw [hprod, mul_smul]
          _ = (-(β i / (d i : K)) - (γ' i : K)) • I.mkQ (XMonomial K α' * DMonomial K γ') := by
                rw [hscalar, weyl_smul_comm_scalar, ← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [hmkQ]
      exact Submodule.smul_mem _ _ (ih N' hN'_lt α' γ' rfl (by omega))
    · push Not at hred
      have hbound : ∀ i : Fin s, (α i = 0 ∨ γ i = 0) ∧ α i + γ i ≤ m := fun i ↦ by
        have h1 := finsupp_le_sum α i
        have h2 := finsupp_le_sum γ i
        have h3 := hred i
        exact ⟨by omega, by omega⟩
      let c : Fin s → Fin (2 * m + 1) := fun i ↦
        if h0 : γ i = 0 then ⟨α i, by have := (hbound i).2; omega⟩
        else ⟨m + γ i, by have := (hbound i).2; omega⟩
      have hα_c : diagAlpha m c = α := by
        ext i; change (if (c i : ℕ) ≤ m then (c i : ℕ) else 0) = α i
        by_cases h0 : γ i = 0
        · have hle : α i ≤ m := by have := (hbound i).2; omega
          simp [c, h0, hle]
        · have hα0 : α i = 0 := (hbound i).1.resolve_right h0
          have hgt : ¬ m + γ i ≤ m := by omega
          simp [c, h0, hgt, hα0]
      have hγ_c : diagGamma m c = γ := by
        ext i; change (if (c i : ℕ) ≤ m then 0 else (c i : ℕ) - m) = γ i
        by_cases h0 : γ i = 0
        · have hle : α i ≤ m := by have := (hbound i).2; omega
          simp [c, h0, hle]
        · have hgt : ¬ m + γ i ≤ m := by omega
          simp [c, h0, hgt]
      refine Submodule.subset_span ⟨c, ?_⟩
      simp [diagNormalForm, hα_c, hγ_c]

/-- **Holonomicity of nondegenerate diagonal GKZ `A`-hypergeometric modules**: over any field `K`,
if `∀ i, (d_i : K) ≠ 0`, then `GKZModule K (Matrix.diagonal d) β` is holonomic. -/
theorem isHolonomic_gkzModule_diagonal {K : Type*} [Field K] {s : ℕ} (d : Fin s → ℤ)
    (hd : ∀ i : Fin s, (d i : K) ≠ 0) (β : Fin s → K) :
    IsHolonomic K (Fin s) (GKZModule K (Matrix.diagonal d) β) := by
  let I := gkzIdeal K (Matrix.diagonal d) β
  let π : WeylAlgebra K (Fin s) →ₗ[K] GKZModule K (Matrix.diagonal d) β := I.mkQ.restrictScalars K
  let Γ : ℕ → Submodule K (GKZModule K (Matrix.diagonal d) β) :=
    fun m ↦ (bernsteinFiltration K (Fin s) m).map π
  have hbern : IsBernsteinFiltration K (Fin s) Γ := by
    rw [isBernsteinFiltration_def]
    exact ⟨fun {_ _} hmn ↦ Submodule.map_mono (bernsteinFiltration_mono hmn),
      fun m n u hu _ hx ↦ by
        rcases hx with ⟨v, hv, rfl⟩
        exact ⟨u * v, bernsteinFiltration_mul_le m n (Submodule.mul_mem_mul hu hv),
          by change I.mkQ (u * v) = u • I.mkQ v; rw [← LinearMap.map_smul, smul_eq_mul]⟩⟩
  have hexh : (⨆ m : ℕ, Γ m) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective I x
    obtain ⟨m, hm⟩ := (Algebra.Filtration.isExhaustive_iff_forall_exists_mem
      (monotone_bernsteinFiltration (k := K) (σ := Fin s))).mp inferInstance w
    exact Submodule.mem_iSup_of_mem m ⟨w, hm, rfl⟩
  have hle_span : ∀ m : ℕ, Γ m ≤ Submodule.span K (Set.range (diagNormalForm K d β m)) := by
    intro m; rw [Submodule.map_le_iff_le_comap, bernsteinFiltration_def, Submodule.span_le]
    rintro _ ⟨α, γ, hαγ, rfl⟩
    exact mkQ_monomial_mem_span_diagNormalForm d hd β m _ α γ rfl hαγ
  have hfin_and_rank : ∀ m : ℕ, Module.Finite K (Γ m) ∧
      Module.finrank K (Γ m) ≤ 3 ^ Fintype.card (Fin s) * (m + 1) ^ Fintype.card (Fin s) := by
    intro m
    let W := Submodule.span K (Set.range (diagNormalForm K d β m))
    let L : ((Fin s → Fin (2 * m + 1)) → K) →ₗ[K] GKZModule K (Matrix.diagonal d) β :=
      Fintype.linearCombination K (diagNormalForm K d β m)
    have hW_eq : LinearMap.range L = W := Fintype.range_linearCombination K _
    have _ : Module.Finite K W := hW_eq ▸ Module.Finite.range L
    let S' : Submodule K W := (Γ m).comap W.subtype
    have _ : Module.Finite K S' := inferInstance
    let inc : S' →ₗ[K] Γ m := (W.subtype.comp S'.subtype).codRestrict (Γ m) fun x ↦ x.2
    have hinc_bij : Function.Bijective inc :=
      ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Γ m → _) h)),
        fun ⟨y, hy⟩ ↦ ⟨⟨⟨y, hle_span m hy⟩, hy⟩, rfl⟩⟩
    let e := LinearEquiv.ofBijective inc hinc_bij
    refine ⟨Module.Finite.equiv e, ?_⟩
    have h1 : Module.finrank K (Γ m) ≤ Module.finrank K W :=
      e.finrank_eq.symm ▸ Submodule.finrank_le S'
    have h2 : Module.finrank K W ≤ (2 * m + 1) ^ s := by
      rw [← hW_eq]
      exact (LinearMap.finrank_range_le L).trans (by simp)
    have h3 : (2 * m + 1) ^ s ≤ 3 ^ Fintype.card (Fin s) * (m + 1) ^ Fintype.card (Fin s) := by
      rw [Fintype.card_fin, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) s
    exact h1.trans (h2.trans h3)
  rw [isHolonomic_iff]
  exact ⟨Γ, (isHolonomicFiltration_iff K (Fin s) Γ).mpr
    ⟨hbern, hexh, fun m ↦ (hfin_and_rank m).1, 3 ^ Fintype.card (Fin s), 0,
      fun m _ ↦ (hfin_and_rank m).2⟩⟩

/-- **Regular holonomicity of nondegenerate diagonal GKZ `A`-hypergeometric modules**: over any
field `K`, if `∀ i, (d_i : K) ≠ 0`, then `GKZModule K (Matrix.diagonal d) β` is coordinate regular
holonomic. -/
theorem isRegularHolonomic_gkzModule_diagonal {K : Type*} [Field K] {s : ℕ} (d : Fin s → ℤ)
    (hd : ∀ i : Fin s, (d i : K) ≠ 0) (β : Fin s → K) :
    IsRegularHolonomic K (Fin s) (GKZModule K (Matrix.diagonal d) β) :=
  ⟨isHolonomic_gkzModule_diagonal d hd β, isCoordinateRegularSingular_gkzModule_diagonal d hd β⟩

end GKZContiguityAndRegularHolonomic

end PaperLib.WeylAlgebra
