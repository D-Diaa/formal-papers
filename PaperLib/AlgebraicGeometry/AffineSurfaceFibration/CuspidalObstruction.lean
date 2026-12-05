module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.CuspidalCone
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearHypersurface

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Cuspidal Sharpness Obstructions for Monomial Linear Hypersurfaces

This module completes the arbitrary-characteristic sharpness analysis of monomial linear
hypersurfaces $(\prod_{i \in \sigma} X_i^{r_i} a_i(X_i)) Y + f(Z_0, Z_1) + X_{i_0}$ by bridging
`LinearHypersurface` and `CuspidalCone`. It proves that the bivariate cuspidal cubic
$X_0^2 - X_1^3$ is non-linearizable over every integral domain, shows that dropping $a_i \neq 0$
or $r_i \ge 1$ collapses the quotient to $R^{[|\sigma|+2]}$ for every $f \in R[Z_0, Z_1]$, and
identifies the $m = 1, r_0 = 1, a_0 = 1$ cuspidal linear hypersurface quotient with the cuspidal
affine cone $R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$ to show that the exponent
threshold $\forall i,\, r_i \ge 2$ in linearizability rigidity for monomial linear
hypersurfaces cannot be weakened to $\forall i,\, r_i \ge 1$ over any field.

## Main declarations

* `MvPolynomial.not_isCoprimeLinearizable_cuspidalCubic`,
  `MvPolynomial.not_isLinearizable_cuspidalCubic`: non-coprime-linearizability over nontrivial
  commutative rings and non-linearizability over integral domains of arbitrary characteristic for
  `MvPolynomial.cuspidalCubic`.
* `MvPolynomial.isPolynomialAlgebra_adjoin_monomialLinearHypersurface_of_apply_eq_zero`,
  `MvPolynomial.isPolynomialAlgebra_quotient_monomialLinearHypersurface_of_apply_eq_zero`,
  `MvPolynomial.isMakarLimanovTrivial_quotient_monomialLinearHypersurface_of_apply_eq_zero`,
  `MvPolynomial.isPolynomialAlgebra_adjoin_monomialLinearHypersurface_zero_one`,
  `MvPolynomial.isPolynomialAlgebra_quotient_monomialLinearHypersurface_zero_one`,
  `MvPolynomial.isMakarLimanovTrivial_quotient_monomialLinearHypersurface_zero_one`,
  `MvPolynomial.irreducible_and_not_isLinearizable_and_quotient_zero_coeff`,
  `MvPolynomial.irreducible_and_not_isCoprimeLinearizable_and_quotient_zero_coeff`,
  `MvPolynomial.irreducible_and_not_isLinearizable_and_quotient_zero_exp`,
  `MvPolynomial.irreducible_and_not_isCoprimeLinearizable_and_quotient_zero_exp`: sharpness of
  $a_i \neq 0$ and $r_i \ge 1$.
* `MvPolynomial.quotientMonomialLinearHypersurfaceCuspidalAlgEquiv`,
  `MvPolynomial.isMakarLimanovTrivial_quotient_monomialLinearHypersurface_one_cuspidalCubic`,
  `MvPolynomial.exists_counterexample_rigidity_threshold_one`,
  `MvPolynomial.exists_counterexample_rigidity_threshold_one_not_isCoprimeLinearizable`,
  `MvPolynomial.not_forall_isLinearizable_of_one_le_exp`: explicit $R$-algebra isomorphism with
  the cuspidal affine cone, Makar–Limanov triviality over every integral domain, and failure of
  rigidity at exponent threshold $r_0 = 1$ over every field.
-/

@[expose] public section

namespace MvPolynomial

open PaperLib.MvPolynomial

/-! ### 1. Non-linearizability of the cuspidal cubic in arbitrary characteristic -/
section CuspidalNonLinearizability
/-- Over any nontrivial commutative ring $R$, the bivariate cuspidal cubic
$X_0^2 - X_1^3$ (`MvPolynomial.cuspidalCubic R`) is not coprime linearizable over $R$. -/
theorem not_isCoprimeLinearizable_cuspidalCubic {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsCoprimeLinearizable (cuspidalCubic R) :=
  cuspidalCubic_def R ▸ not_isCoprimeLinearizable_X_zero_sq_sub_X_one_cube

/-- Over every integral domain $R$ of arbitrary characteristic, the bivariate cuspidal cubic
$X_0^2 - X_1^3$ (`MvPolynomial.cuspidalCubic R`) is not linearizable over $R$. -/
theorem not_isLinearizable_cuspidalCubic {R : Type*} [CommRing R] [IsDomain R] :
    ¬ IsLinearizable (cuspidalCubic R) := fun hf ↦ by
  let L := AlgebraicClosure (FractionRing R)
  have hL : IsLinearizable (cuspidalCubic L) := by
    simpa only [map_cuspidalCubic] using IsLinearizable.map hf
      ((algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R)))
      ((algebraMap (FractionRing R) L).injective.comp
        (IsFractionRing.injective R (FractionRing R)))
  have hirr : Irreducible (map (algebraMap L L) (cuspidalCubic L)) := by
    simpa only [map_cuspidalCubic] using (irreducible_cuspidalCubic (R := L))
  exact not_isCoprimeLinearizable_cuspidalCubic
    (IsLinearizable.isCoprimeLinearizable_of_irreducible_map hL hirr)
end CuspidalNonLinearizability

/-! ### 2. Sharpness of `a_i ≠ 0` and `r_i ≥ 1` -/
section ZeroCoeffAndZeroExpSharpness
private lemma rename_mem_adjoin_compl {R τ ι : Type*} [CommSemiring R] {j₀ : ι} (k : τ → ι)
    (hk : ∀ t, k t ≠ j₀) (p : MvPolynomial τ R) :
    rename k p ∈ Algebra.adjoin R ((X : ι → MvPolynomial ι R) '' ({j₀}ᶜ : Set ι)) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [rename_C, ← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ r
  | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
  | mul_X p₁ t ih =>
    rw [map_mul, rename_X]; exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨k t, hk t, rfl⟩)

private lemma isPolynomialAlgebra_quotient_of_isCoordinate {R ι : Type*} [CommRing R] [Fintype ι]
    {n : ℕ} (hcard : Fintype.card ι = n + 1) {g : MvPolynomial ι R} (hg : g.IsCoordinate) :
    Algebra.IsPolynomialAlgebra R n (MvPolynomial ι R ⧸ Ideal.span {g}) := by
  rcases hg with ⟨i, σ, rfl⟩
  let e : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simp [hcard])
  have hcoord : (renameEquiv R e (σ (X i))).IsCoordinate :=
    ⟨e i, (renameEquiv R e).symm.trans (σ.trans (renameEquiv R e)), by simp⟩
  obtain ⟨φ⟩ := hcoord.nonempty_quotient_algEquiv
  refine (Algebra.isPolynomialAlgebra_iff R n _).mpr
    ⟨(Ideal.quotientEquivAlg _ _ (renameEquiv R e) ?_).trans φ⟩
  rw [Ideal.map_span, Set.image_singleton]; rfl

private lemma card_sum_unit_fin_two (σ : Type*) [Fintype σ] :
    Fintype.card (σ ⊕ Unit ⊕ Fin 2) = (Fintype.card σ + 2) + 1 := by
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]

/-- Over any commutative ring $R$ and finite index type $\sigma$ with $i_0 \in \sigma$, if
$a_{i_1} = 0$ for some $i_1 \in \sigma$, then for every $f \in R[Z_0, Z_1]$ the ambient
polynomial ring $R[X_\sigma, Y, Z_0, Z_1]$ is a polynomial algebra in $|\sigma| + 2$ variables
over $R[G_{r,a,f,i_0}]$. -/
theorem isPolynomialAlgebra_adjoin_monomialLinearHypersurface_of_apply_eq_zero {R σ : Type*}
    [CommRing R] [Fintype σ] (r : σ → ℕ) {a : σ → Polynomial R}
    (f : MvPolynomial (Fin 2) R) (i₀ : σ) {i₁ : σ} (ha : a i₁ = 0) :
    Algebra.IsPolynomialAlgebra
      (Algebra.adjoin R
        ({monomialLinearHypersurface r a f i₀} : Set (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R)))
      (Fintype.card σ + 2) (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R) := by
  classical
  have hnot : (Sum.inl i₀ : σ ⊕ Unit ⊕ Fin 2) ∉
      (rename (Sum.inr ∘ Sum.inr : Fin 2 → σ ⊕ Unit ⊕ Fin 2) f).vars := by
    intro hmem
    rcases Finset.mem_image.mp (vars_rename _ _ hmem) with ⟨j, _, hj⟩
    exact Sum.inr_ne_inl hj
  have hshift := isPolynomialAlgebra_adjoin_units_smul_X_add
    (Sum.inl i₀ : σ ⊕ Unit ⊕ Fin 2) (1 : Rˣ) hnot
  have hG : ((1 : Rˣ) : R) • (X (Sum.inl i₀) : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R) +
      rename (Sum.inr ∘ Sum.inr) f = monomialLinearHypersurface r a f i₀ := by
    rw [monomialLinearHypersurface_def, monomialFactorProd_eq_zero_of_apply_eq_zero r ha,
      linearHypersurface_def]
    simp [add_comm]
  have hcard : Fintype.card (σ ⊕ Unit ⊕ Fin 2) - 1 = Fintype.card σ + 2 := by
    rw [card_sum_unit_fin_two, Nat.add_sub_cancel]
  rwa [hG, hcard] at hshift

/-- Over any commutative ring $R$ and finite index type $\sigma$ with $i_0 \in \sigma$, if
$a_{i_1} = 0$ for some $i_1 \in \sigma$, then for every $f \in R[Z_0, Z_1]$ the quotient
$R[X_\sigma, Y, Z_0, Z_1] / (G_{r,a,f,i_0})$ is a polynomial algebra in $|\sigma| + 2$ variables
over $R$. -/
theorem isPolynomialAlgebra_quotient_monomialLinearHypersurface_of_apply_eq_zero {R σ : Type*}
    [CommRing R] [Fintype σ] (r : σ → ℕ) {a : σ → Polynomial R} (f : MvPolynomial (Fin 2) R)
    (i₀ : σ) {i₁ : σ} (ha : a i₁ = 0) :
    Algebra.IsPolynomialAlgebra R (Fintype.card σ + 2)
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {monomialLinearHypersurface r a f i₀}) := by
  have hmem : rename (Sum.inr ∘ Sum.inr : Fin 2 → σ ⊕ Unit ⊕ Fin 2) f ∈
      Algebra.adjoin R (X '' ({Sum.inl i₀}ᶜ : Set (σ ⊕ Unit ⊕ Fin 2))) :=
    rename_mem_adjoin_compl _ (fun _ ↦ by simp) f
  have hG : monomialLinearHypersurface r a f i₀ =
      C (1 : R) * X (Sum.inl i₀) + rename (Sum.inr ∘ Sum.inr) f := by
    rw [monomialLinearHypersurface_def, monomialFactorProd_eq_zero_of_apply_eq_zero r ha,
      linearHypersurface_def]
    simp [add_comm]
  refine isPolynomialAlgebra_quotient_of_isCoordinate (card_sum_unit_fin_two σ) ?_
  exact ⟨Sum.inl i₀, elementaryAut (Sum.inl i₀) 1 _ hmem,
    (elementaryAut_apply_X_self _ 1 _ hmem).trans hG.symm⟩

/-- Over any commutative ring $R$ and finite index type $\sigma$ with $i_0 \in \sigma$, if
$a_{i_1} = 0$ for some $i_1 \in \sigma$, then for every $f \in R[Z_0, Z_1]$ the quotient
$R[X_\sigma, Y, Z_0, Z_1] / (G_{r,a,f,i_0})$ is Makar–Limanov trivial over $R$. -/
theorem isMakarLimanovTrivial_quotient_monomialLinearHypersurface_of_apply_eq_zero {R σ : Type*}
    [CommRing R] [Fintype σ] (r : σ → ℕ) {a : σ → Polynomial R} (f : MvPolynomial (Fin 2) R)
    (i₀ : σ) {i₁ : σ} (ha : a i₁ = 0) :
    Algebra.IsMakarLimanovTrivial R
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {monomialLinearHypersurface r a f i₀}) :=
  (isPolynomialAlgebra_quotient_monomialLinearHypersurface_of_apply_eq_zero r f i₀
    ha).isMakarLimanovTrivial

/-- Over any commutative ring $R$ and finite index type $\sigma$ with $i_0 \in \sigma$, at
$r = 0$ and $a = 1$, for every $f \in R[Z_0, Z_1]$ the ambient polynomial ring
$R[X_\sigma, Y, Z_0, Z_1]$ is a polynomial algebra in $|\sigma| + 2$ variables over
$R[G_{0,1,f,i_0}]$. -/
theorem isPolynomialAlgebra_adjoin_monomialLinearHypersurface_zero_one {R σ : Type*}
    [CommRing R] [Fintype σ] (f : MvPolynomial (Fin 2) R) (i₀ : σ) :
    Algebra.IsPolynomialAlgebra
      (Algebra.adjoin R
        ({monomialLinearHypersurface 0 1 f i₀} : Set (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R)))
      (Fintype.card σ + 2) (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R) := by
  classical
  let yIdx : σ ⊕ Unit ⊕ Fin 2 := Sum.inr (Sum.inl ())
  let rest : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R :=
    rename (Sum.inr ∘ Sum.inr) f + rename Sum.inl (X i₀)
  have hnot : yIdx ∉ rest.vars := by
    intro hmem
    rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with h1 | h2
    · rcases Finset.mem_image.mp (vars_rename _ _ h1) with ⟨j, _, hj⟩
      exact Sum.inr_ne_inl (Sum.inr.inj hj)
    · rcases Finset.mem_image.mp (vars_rename _ _ h2) with ⟨i, _, hi⟩
      exact Sum.inl_ne_inr hi
  have hshift := isPolynomialAlgebra_adjoin_units_smul_X_add yIdx (1 : Rˣ) hnot
  have hG : ((1 : Rˣ) : R) • (X yIdx : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R) + rest =
      monomialLinearHypersurface 0 1 f i₀ := by
    rw [monomialLinearHypersurface_def, monomialFactorProd_zero_one, linearHypersurface_def]
    simp [yIdx, rest, add_assoc]
  have hcard : Fintype.card (σ ⊕ Unit ⊕ Fin 2) - 1 = Fintype.card σ + 2 := by
    rw [card_sum_unit_fin_two, Nat.add_sub_cancel]
  rwa [hG, hcard] at hshift

/-- Over any commutative ring $R$ and finite index type $\sigma$ with $i_0 \in \sigma$, at
$r = 0$ and $a = 1$, for every $f \in R[Z_0, Z_1]$ the quotient
$R[X_\sigma, Y, Z_0, Z_1] / (G_{0,1,f,i_0})$ is a polynomial algebra in $|\sigma| + 2$ variables
over $R$. -/
theorem isPolynomialAlgebra_quotient_monomialLinearHypersurface_zero_one {R σ : Type*}
    [CommRing R] [Fintype σ] (f : MvPolynomial (Fin 2) R) (i₀ : σ) :
    Algebra.IsPolynomialAlgebra R (Fintype.card σ + 2)
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {monomialLinearHypersurface 0 1 f i₀}) := by
  let yIdx : σ ⊕ Unit ⊕ Fin 2 := Sum.inr (Sum.inl ())
  have hmem : rename (Sum.inr ∘ Sum.inr : Fin 2 → σ ⊕ Unit ⊕ Fin 2) f + rename Sum.inl (X i₀) ∈
      Algebra.adjoin R (X '' ({yIdx}ᶜ : Set (σ ⊕ Unit ⊕ Fin 2))) :=
    Subalgebra.add_mem _ (rename_mem_adjoin_compl _ (fun _ ↦ by simp [yIdx]) f)
      (rename_mem_adjoin_compl _ (fun _ ↦ by simp [yIdx]) (X i₀))
  have hG : monomialLinearHypersurface 0 1 f i₀ =
      C (1 : R) * X yIdx + (rename (Sum.inr ∘ Sum.inr) f + rename Sum.inl (X i₀)) := by
    rw [monomialLinearHypersurface_def, monomialFactorProd_zero_one, linearHypersurface_def]
    simp [yIdx, add_assoc]
  refine isPolynomialAlgebra_quotient_of_isCoordinate (card_sum_unit_fin_two σ) ?_
  exact ⟨yIdx, elementaryAut yIdx 1 _ hmem,
    (elementaryAut_apply_X_self yIdx 1 _ hmem).trans hG.symm⟩

/-- Over any commutative ring $R$ and finite index type $\sigma$ with $i_0 \in \sigma$, at
$r = 0$ and $a = 1$, for every $f \in R[Z_0, Z_1]$ the quotient
$R[X_\sigma, Y, Z_0, Z_1] / (G_{0,1,f,i_0})$ is Makar–Limanov trivial over $R$. -/
theorem isMakarLimanovTrivial_quotient_monomialLinearHypersurface_zero_one {R σ : Type*}
    [CommRing R] [Fintype σ] (f : MvPolynomial (Fin 2) R) (i₀ : σ) :
    Algebra.IsMakarLimanovTrivial R
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {monomialLinearHypersurface 0 1 f i₀}) :=
  (isPolynomialAlgebra_quotient_monomialLinearHypersurface_zero_one f i₀).isMakarLimanovTrivial

/-- Concrete sharpness of $a_i \neq 0$ over any field $K$: `cuspidalCubic K` is irreducible and
non-linearizable over $K$, yet at $a = 0$ its monomial linear hypersurface quotient is isomorphic
to $K^{[m+2]}$ and Makar–Limanov trivial over $K$ for every exponent tuple $r$. -/
theorem irreducible_and_not_isLinearizable_and_quotient_zero_coeff (K : Type*) [Field K]
    {m : ℕ} (i₀ : Fin m) (r : Fin m → ℕ) :
    Irreducible (cuspidalCubic K) ∧ ¬ IsLinearizable (cuspidalCubic K) ∧
      Algebra.IsPolynomialAlgebra K (m + 2)
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface r 0 (cuspidalCubic K) i₀}) ∧
      Algebra.IsMakarLimanovTrivial K
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface r 0 (cuspidalCubic K) i₀}) :=
  ⟨irreducible_cuspidalCubic, not_isLinearizable_cuspidalCubic, by
    simpa only [Fintype.card_fin] using
      isPolynomialAlgebra_quotient_monomialLinearHypersurface_of_apply_eq_zero
        r (cuspidalCubic K) i₀ (i₁ := i₀) rfl,
    isMakarLimanovTrivial_quotient_monomialLinearHypersurface_of_apply_eq_zero
      r (cuspidalCubic K) i₀ (i₁ := i₀) rfl⟩

/-- Concrete sharpness of $a_i \neq 0$ over any field $K$ for coprime linearizability:
`cuspidalCubic K` is irreducible and not coprime linearizable over $K$, yet at $a = 0$ its
monomial linear hypersurface quotient is isomorphic to $K^{[m+2]}$ and Makar–Limanov trivial over
$K$ for every exponent tuple $r$. -/
theorem irreducible_and_not_isCoprimeLinearizable_and_quotient_zero_coeff (K : Type*) [Field K]
    {m : ℕ} (i₀ : Fin m) (r : Fin m → ℕ) :
    Irreducible (cuspidalCubic K) ∧ ¬ IsCoprimeLinearizable (cuspidalCubic K) ∧
      Algebra.IsPolynomialAlgebra K (m + 2)
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface r 0 (cuspidalCubic K) i₀}) ∧
      Algebra.IsMakarLimanovTrivial K
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface r 0 (cuspidalCubic K) i₀}) :=
  let ⟨hirr, _, hPoly, hML⟩ :=
    irreducible_and_not_isLinearizable_and_quotient_zero_coeff K i₀ r
  ⟨hirr, not_isCoprimeLinearizable_cuspidalCubic, hPoly, hML⟩

/-- Concrete sharpness of $r_i \ge 1$ over any field $K$: `cuspidalCubic K` is irreducible and
non-linearizable over $K$ and every entry of $a = 1$ is nonzero, yet at $r = 0$ its monomial
linear hypersurface quotient is isomorphic to $K^{[m+2]}$ and Makar–Limanov trivial over $K$. -/
theorem irreducible_and_not_isLinearizable_and_quotient_zero_exp (K : Type*) [Field K]
    {m : ℕ} (i₀ : Fin m) :
    Irreducible (cuspidalCubic K) ∧ ¬ IsLinearizable (cuspidalCubic K) ∧
      (∀ i : Fin m, (1 : Fin m → Polynomial K) i ≠ 0) ∧
      Algebra.IsPolynomialAlgebra K (m + 2)
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface 0 1 (cuspidalCubic K) i₀}) ∧
      Algebra.IsMakarLimanovTrivial K
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface 0 1 (cuspidalCubic K) i₀}) :=
  ⟨irreducible_cuspidalCubic, not_isLinearizable_cuspidalCubic, fun _ ↦ one_ne_zero, by
    simpa only [Fintype.card_fin] using
      isPolynomialAlgebra_quotient_monomialLinearHypersurface_zero_one (cuspidalCubic K) i₀,
    isMakarLimanovTrivial_quotient_monomialLinearHypersurface_zero_one (cuspidalCubic K) i₀⟩

/-- Concrete sharpness of $r_i \ge 1$ over any field $K$ for coprime linearizability:
`cuspidalCubic K` is irreducible and not coprime linearizable over $K$ and every entry of $a = 1$
is nonzero, yet at $r = 0$ its monomial linear hypersurface quotient is isomorphic to $K^{[m+2]}$
and Makar–Limanov trivial over $K$. -/
theorem irreducible_and_not_isCoprimeLinearizable_and_quotient_zero_exp (K : Type*) [Field K]
    {m : ℕ} (i₀ : Fin m) :
    Irreducible (cuspidalCubic K) ∧ ¬ IsCoprimeLinearizable (cuspidalCubic K) ∧
      (∀ i : Fin m, (1 : Fin m → Polynomial K) i ≠ 0) ∧
      Algebra.IsPolynomialAlgebra K (m + 2)
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface 0 1 (cuspidalCubic K) i₀}) ∧
      Algebra.IsMakarLimanovTrivial K
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface 0 1 (cuspidalCubic K) i₀}) :=
  let ⟨hirr, _, ha, hPoly, hML⟩ :=
    irreducible_and_not_isLinearizable_and_quotient_zero_exp K i₀
  ⟨hirr, not_isCoprimeLinearizable_cuspidalCubic, ha, hPoly, hML⟩
end ZeroCoeffAndZeroExpSharpness

/-! ### 3. Exact threshold sharpness at `r_0 = 1` via cuspidal cone trivialization -/
section ThresholdOneSharpness
private lemma cuspidalThresholdInv_comp_fwd (R : Type*) [CommRing R] :
    (aeval ![X (Sum.inl 0), X (Sum.inr (Sum.inl ())) + 1,
        X (Sum.inr (Sum.inr 0)), X (Sum.inr (Sum.inr 1))] :
          MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R).comp
      (aeval (Sum.elim (fun _ ↦ X 0) (Sum.elim (fun _ ↦ X 1 - 1) ![X 2, X 3]))) =
      AlgHom.id R (MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R) :=
  algHom_ext fun x ↦ by
    rcases x with i | ⟨⟨⟩ | j⟩
    · rw [Fin.fin_one_eq_zero i]; simp
    · simp
    · fin_cases j <;> simp

private lemma cuspidalThresholdFwd_comp_inv (R : Type*) [CommRing R] :
    (aeval (Sum.elim (fun _ ↦ X 0) (Sum.elim (fun _ ↦ X 1 - 1) ![X 2, X 3])) :
          MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R →ₐ[R] MvPolynomial (Fin 4) R).comp
      (aeval ![X (Sum.inl 0), X (Sum.inr (Sum.inl ())) + 1,
        X (Sum.inr (Sum.inr 0)), X (Sum.inr (Sum.inr 1))]) =
      AlgHom.id R (MvPolynomial (Fin 4) R) :=
  algHom_ext fun k ↦ by fin_cases k <;> simp

private lemma cuspidalThresholdFwd_hypersurface (R : Type*) [CommRing R] :
    aeval (Sum.elim (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 4) R))
        (Sum.elim (fun _ : Unit ↦ X 1 - 1) ![X 2, X 3]))
      (monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0) =
      cuspidalConePoly R := by
  simp only [aeval_monomialLinearHypersurface, Fin.prod_univ_one, pow_one, map_one, mul_one,
    Sum.elim_inl, Sum.elim_inr]
  have hcomp : (Sum.elim (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 4) R))
      (Sum.elim (fun _ : Unit ↦ X 1 - 1) ![X 2, X 3]) ∘ Sum.inr ∘ Sum.inr) = ![X 2, X 3] := by
    ext j; fin_cases j <;> rfl
  rw [hcomp, aeval_cuspidalCubic, cuspidalConePoly_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma cuspidalThresholdInv_conePoly (R : Type*) [CommRing R] :
    aeval (![X (Sum.inl 0), X (Sum.inr (Sum.inl ())) + 1,
        X (Sum.inr (Sum.inr 0)), X (Sum.inr (Sum.inr 1))] :
          Fin 4 → MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R) (cuspidalConePoly R) =
      monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0 := by
  rw [← cuspidalThresholdFwd_hypersurface R]
  exact AlgHom.congr_fun (cuspidalThresholdInv_comp_fwd R) _

/-- Over every commutative ring $R$, the explicit $R$-algebra isomorphism
$R[X_0, Y, Z_0, Z_1] / (X_0 Y + Z_0^2 - Z_1^3 + X_0) \simeq_R
R[W_0, W_1, W_2, W_3] / (W_0 W_1 + W_2^2 - W_3^3)$ sending
$(X_0, Y, Z_0, Z_1) \mapsto (W_0, W_1 - 1, W_2, W_3)$ with inverse
$(W_0, W_1, W_2, W_3) \mapsto (X_0, Y + 1, Z_0, Z_1)$. -/
noncomputable def quotientMonomialLinearHypersurfaceCuspidalAlgEquiv (R : Type*) [CommRing R] :
    (MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R ⧸
        Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0}) ≃ₐ[R]
      (MvPolynomial (Fin 4) R ⧸ Ideal.span {cuspidalConePoly R}) :=
  let I :=
    Ideal.span {monomialLinearHypersurface (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0}
  let J := Ideal.span {cuspidalConePoly R}
  let fwdAmb : MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R →ₐ[R] MvPolynomial (Fin 4) R :=
    aeval (Sum.elim (fun _ ↦ X 0) (Sum.elim (fun _ ↦ X 1 - 1) ![X 2, X 3]))
  let invAmb : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R :=
    aeval ![X (Sum.inl 0), X (Sum.inr (Sum.inl ())) + 1,
      X (Sum.inr (Sum.inr 0)), X (Sum.inr (Sum.inr 1))]
  let fwd : (MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R ⧸ I) →ₐ[R] (MvPolynomial (Fin 4) R ⧸ J) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R J).comp fwdAmb) fun a ha ↦ by
      rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      rw [map_mul, AlgHom.comp_apply, show fwdAmb _ = cuspidalConePoly R from
        cuspidalThresholdFwd_hypersurface R, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul]
  let inv : (MvPolynomial (Fin 4) R ⧸ J) →ₐ[R] (MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R ⧸ I) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ R I).comp invAmb) fun a ha ↦ by
      rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      rw [map_mul, AlgHom.comp_apply, show invAmb _ = _ from cuspidalThresholdInv_conePoly R,
        Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul]
  AlgEquiv.ofAlgHom fwd inv
    (by
      ext x; obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congr_arg (Ideal.Quotient.mk J)
        (AlgHom.congr_fun (cuspidalThresholdFwd_comp_inv R) Q))
    (by
      ext x; obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congr_arg (Ideal.Quotient.mk I)
        (AlgHom.congr_fun (cuspidalThresholdInv_comp_fwd R) P))

/-- Definitional evaluation of `MvPolynomial.quotientMonomialLinearHypersurfaceCuspidalAlgEquiv`
on residue classes. -/
theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_def (R : Type*) [CommRing R]
    (P : MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R) :
    quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R
        (Ideal.Quotient.mk
          (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
          P) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R})
        (aeval (Sum.elim (fun _ ↦ X 0) (Sum.elim (fun _ ↦ X 1 - 1) ![X 2, X 3])) P) := rfl

/-- Definitional evaluation of
`(MvPolynomial.quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R).symm` on residue classes. -/
theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_def (R : Type*) [CommRing R]
    (Q : MvPolynomial (Fin 4) R) :
    (quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R).symm
        (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) Q) =
      Ideal.Quotient.mk
        (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
        (aeval ![X (Sum.inl 0), X (Sum.inr (Sum.inl ())) + 1,
          X (Sum.inr (Sum.inr 0)), X (Sum.inr (Sum.inr 1))] Q) := rfl

/-- Evaluation of `quotientMonomialLinearHypersurfaceCuspidalAlgEquiv` on $\overline{X_0}$. -/
@[simp, grind =] theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_mk_X_inl
    {R : Type*} [CommRing R] :
    quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R
        (Ideal.Quotient.mk
          (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
          (X (Sum.inl 0))) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0) := by
  simp [quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_def]

/-- Evaluation of `quotientMonomialLinearHypersurfaceCuspidalAlgEquiv` on $\overline{Y}$. -/
@[simp, grind =] theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_mk_X_inr_inl
    {R : Type*} [CommRing R] :
    quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R
        (Ideal.Quotient.mk
          (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
          (X (Sum.inr (Sum.inl ())))) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1) - 1 := by
  simp [quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_def]

/-- Evaluation of `quotientMonomialLinearHypersurfaceCuspidalAlgEquiv` on $\overline{Z_0}$. -/
@[simp, grind =] theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_mk_X_inr_inr_zero
    {R : Type*} [CommRing R] :
    quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R
        (Ideal.Quotient.mk
          (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
          (X (Sum.inr (Sum.inr 0)))) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2) := by
  simp [quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_def]

/-- Evaluation of `quotientMonomialLinearHypersurfaceCuspidalAlgEquiv` on $\overline{Z_1}$. -/
@[simp, grind =] theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_mk_X_inr_inr_one
    {R : Type*} [CommRing R] :
    quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R
        (Ideal.Quotient.mk
          (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
          (X (Sum.inr (Sum.inr 1)))) =
      Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3) := by
  simp [quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_def]

/-- Inverse of `quotientMonomialLinearHypersurfaceCuspidalAlgEquiv` on $\overline{W_0}$. -/
@[simp, grind =] theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_mk_X_zero
    {R : Type*} [CommRing R] :
    (quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R).symm
        (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 0)) =
      Ideal.Quotient.mk
        (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
        (X (Sum.inl 0)) := by
  simp [quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_def]

/-- Inverse of `quotientMonomialLinearHypersurfaceCuspidalAlgEquiv` on $\overline{W_1}$. -/
@[simp, grind =] theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_mk_X_one
    {R : Type*} [CommRing R] :
    (quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R).symm
        (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 1)) =
      Ideal.Quotient.mk
        (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
        (X (Sum.inr (Sum.inl ()))) + 1 := by
  simp [quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_def]

/-- Inverse of `quotientMonomialLinearHypersurfaceCuspidalAlgEquiv` on $\overline{W_2}$. -/
@[simp, grind =] theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_mk_X_two
    {R : Type*} [CommRing R] :
    (quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R).symm
        (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 2)) =
      Ideal.Quotient.mk
        (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
        (X (Sum.inr (Sum.inr 0))) := by
  simp [quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_def]

/-- Inverse of `quotientMonomialLinearHypersurfaceCuspidalAlgEquiv` on $\overline{W_3}$. -/
@[simp, grind =] theorem quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_mk_X_three
    {R : Type*} [CommRing R] :
    (quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R).symm
        (Ideal.Quotient.mk (Ideal.span {cuspidalConePoly R}) (X 3)) =
      Ideal.Quotient.mk
        (Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0})
        (X (Sum.inr (Sum.inr 1))) := by
  simp [quotientMonomialLinearHypersurfaceCuspidalAlgEquiv_symm_def]

/-- Over every integral domain $R$ of arbitrary characteristic, the $m = 1, r_0 = 1, a_0 = 1$
cuspidal monomial linear hypersurface quotient
$R[X_0, Y, Z_0, Z_1] / (X_0 Y + Z_0^2 - Z_1^3 + X_0)$ is unconditionally Makar–Limanov trivial
over $R$. -/
theorem isMakarLimanovTrivial_quotient_monomialLinearHypersurface_one_cuspidalCubic
    (R : Type*) [CommRing R] [IsDomain R] :
    Algebra.IsMakarLimanovTrivial R
      (MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R ⧸
        Ideal.span {monomialLinearHypersurface (fun _ ↦ 1) (fun _ ↦ 1) (cuspidalCubic R) 0}) :=
  (quotientMonomialLinearHypersurfaceCuspidalAlgEquiv R).isMakarLimanovTrivial_iff.mpr
    (isMakarLimanovTrivial_quotient_cuspidalConePoly R)

/-- Over every field $K$ (finite or infinite, of characteristic zero or positive characteristic),
there exist $m = 1$, $i_0 = 0$, $r = 1$, $a = 1$, and $f = Z_0^2 - Z_1^3$ satisfying
$\forall i,\, 1 \le r_i$, $\forall i,\, a_i \neq 0$, `Irreducible f`, and Makar–Limanov triviality
of $K[X_0, Y, Z_0, Z_1] / (G_{r,a,f,i_0})$, while $f$ is not linearizable over $K$. -/
theorem exists_counterexample_rigidity_threshold_one (K : Type*) [Field K] :
    ∃ (m : ℕ) (i₀ : Fin m) (r : Fin m → ℕ) (a : Fin m → Polynomial K)
      (f : MvPolynomial (Fin 2) K),
      (∀ i, 1 ≤ r i) ∧ (∀ i, a i ≠ 0) ∧ Irreducible f ∧
      Algebra.IsMakarLimanovTrivial K
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface r a f i₀}) ∧
      ¬ IsLinearizable f :=
  ⟨1, 0, fun _ ↦ 1, fun _ ↦ 1, cuspidalCubic K, fun _ ↦ le_rfl, fun _ ↦ one_ne_zero,
    irreducible_cuspidalCubic,
    isMakarLimanovTrivial_quotient_monomialLinearHypersurface_one_cuspidalCubic K,
    not_isLinearizable_cuspidalCubic⟩

/-- Over every field $K$ (finite or infinite, of characteristic zero or positive characteristic),
there exist $m = 1$, $i_0 = 0$, $r = 1$, $a = 1$, and $f = Z_0^2 - Z_1^3$ satisfying
$\forall i,\, 1 \le r_i$, $\forall i,\, a_i \neq 0$, `Irreducible f`, and Makar–Limanov triviality
of $K[X_0, Y, Z_0, Z_1] / (G_{r,a,f,i_0})$, while $f$ is not coprime linearizable over $K$. -/
theorem exists_counterexample_rigidity_threshold_one_not_isCoprimeLinearizable
    (K : Type*) [Field K] :
    ∃ (m : ℕ) (i₀ : Fin m) (r : Fin m → ℕ) (a : Fin m → Polynomial K)
      (f : MvPolynomial (Fin 2) K),
      (∀ i, 1 ≤ r i) ∧ (∀ i, a i ≠ 0) ∧ Irreducible f ∧
      Algebra.IsMakarLimanovTrivial K
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
          Ideal.span {monomialLinearHypersurface r a f i₀}) ∧
      ¬ IsCoprimeLinearizable f :=
  ⟨1, 0, fun _ ↦ 1, fun _ ↦ 1, cuspidalCubic K, fun _ ↦ le_rfl, fun _ ↦ one_ne_zero,
    irreducible_cuspidalCubic,
    isMakarLimanovTrivial_quotient_monomialLinearHypersurface_one_cuspidalCubic K,
    not_isCoprimeLinearizable_cuspidalCubic⟩

/-- Over every field $K$ (finite or infinite, of characteristic zero or positive characteristic),
weakening the exponent hypothesis $\forall i,\, 2 \le r_i$ in linearizability rigidity for
monomial linear hypersurfaces to $\forall i,\, 1 \le r_i$ is false. -/
theorem not_forall_isLinearizable_of_one_le_exp (K : Type*) [Field K] :
    ¬ ∀ (m : ℕ) (i₀ : Fin m) (r : Fin m → ℕ) (a : Fin m → Polynomial K)
        (f : MvPolynomial (Fin 2) K),
        (∀ i, 1 ≤ r i) → (∀ i, a i ≠ 0) → Irreducible f →
        Algebra.IsMakarLimanovTrivial K
          (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
            Ideal.span {monomialLinearHypersurface r a f i₀}) →
        IsLinearizable f := by
  intro h
  rcases exists_counterexample_rigidity_threshold_one K with
    ⟨m, i₀, r, a, f, hr, ha, hf, hML, hnot⟩
  exact hnot (h m i₀ r a f hr ha hf hML)
end ThresholdOneSharpness

end MvPolynomial
