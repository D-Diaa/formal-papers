module

public import TauCeti.NumberTheory.ModularForms.LevelOne.GradedRing
public import TauCeti.NumberTheory.ModularForms.SturmBound

import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

/-!
# Eisenstein Monomial Bases and Sturm Determination at Level One

Every level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ ($k \in \mathbb{N}$) is a
uniquely determined $\mathbb{C}$-linear combination of the Eisenstein monomials $E_4^a E_6^b$
indexed by the finite set `ModularForm.monomialBasisFinset k` of pairs $(a, b) \in \mathbb{N}^2$
satisfying $4a + 6b = k$, yielding the explicit basis `ModularForm.eisensteinBasis k`.
Multiplying by the modular discriminant $\Delta = (E_4^3 - E_6^2)/1728$ transports this monomial
basis to the cusp-form basis `CuspForm.eisensteinBasis k` of $S_k(\mathrm{SL}_2(\mathbb{Z}))$
indexed by `CuspForm.cuspExponentFinset k` ($\emptyset$ when $k < 12$, and pairs with
$4a + 6b = k - 12$ when $12 \le k$), gives the injective polynomial lift
`CuspForm.toMvPolynomial k`, and establishes finite Sturm determination of level-one cusp forms
from the first $k / 12 + 1$ $q$-expansion coefficients.

## Main declarations

- `ModularForm.monomialBasisFinset`, `ModularForm.mem_monomialBasisFinset_iff`,
  `ModularForm.monomialBasisFinset_eq_empty_of_odd`, `ModularForm.monomialBasisFinset_two_eq_empty`:
  exponent index finset for weight-$k$ Eisenstein monomials and low/odd-weight vanishing.
- `ModularForm.eisensteinMonomial`, `ModularForm.coe_eisensteinMonomial`,
  `ModularForm.eisensteinBasis`, `ModularForm.coe_eisensteinBasis_apply`,
  `ModularForm.eisensteinBasis_repr_sum`: weight-$(4a + 6b)$ Eisenstein monomials and the canonical
  $\mathbb{C}$-basis of $M_k(\mathrm{SL}_2(\mathbb{Z}))$.
- `CuspForm.cuspExponentFinset`, `CuspForm.mem_cuspExponentFinset_iff`,
  `CuspForm.cuspEisensteinAtom`, `CuspForm.coe_cuspEisensteinAtom`,
  `CuspForm.coe_cuspEisensteinAtom_eq_E₄_E₆`, `CuspForm.eisensteinBasis`,
  `CuspForm.coe_eisensteinBasis_apply`, `CuspForm.card_cuspExponentFinset_eq_finrank`:
  cusp exponent finset, $\Delta E_4^a E_6^b$ atoms, canonical $\mathbb{C}$-basis of
  $S_k(\mathrm{SL}_2(\mathbb{Z}))$, and basis cardinality formula.
- `CuspForm.toMvPolynomial`, `CuspForm.evalE₄E₆_toMvPolynomial`, `CuspForm.eval_toMvPolynomial`,
  `CuspForm.toMvPolynomial_injective`: injective $\mathbb{C}$-linear polynomial lift
  $S_k(\mathrm{SL}_2(\mathbb{Z})) \hookrightarrow \mathbb{C}[X_0, X_1]$.
- `CuspForm.eq_of_qExpansion_coeff_eq_upTo_sturm`, `CuspForm.sturm_coeffs_injective_levelOne`:
  level-one Sturm uniqueness and injectivity of the first $k / 12 + 1$ $q$-expansion coefficients.
-/

public noncomputable section

open UpperHalfPlane EisensteinSeries
open scoped MatrixGroups ModularForm DirectSum

namespace ModularForm

/-! ### 1. Eisenstein Monomial Index Sets and Monomials -/

/-- Finite set of exponent pairs `(a, b) : ℕ × ℕ` satisfying `4 * a + 6 * b = k`. -/
def monomialBasisFinset (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k / 4 + 1) ×ˢ Finset.range (k / 6 + 1)).filter fun ab ↦ 4 * ab.1 + 6 * ab.2 = k

/-- Explicit definition of `ModularForm.monomialBasisFinset`. -/
theorem monomialBasisFinset_def (k : ℕ) :
    monomialBasisFinset k =
      (Finset.range (k / 4 + 1) ×ˢ Finset.range (k / 6 + 1)).filter
        fun ab ↦ 4 * ab.1 + 6 * ab.2 = k := by
  rw [monomialBasisFinset]

/-- Membership criterion for `ModularForm.monomialBasisFinset`. -/
@[simp, grind =]
theorem mem_monomialBasisFinset_iff {k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ monomialBasisFinset k ↔ 4 * ab.1 + 6 * ab.2 = k := by
  simp only [monomialBasisFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

/-- At weight `0`, the only Eisenstein monomial exponent pair is `(0, 0)`. -/
theorem monomialBasisFinset_zero : monomialBasisFinset 0 = {(0, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_monomialBasisFinset_iff, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- For any odd weight `k`, `monomialBasisFinset k` is empty. -/
theorem monomialBasisFinset_eq_empty_of_odd {k : ℕ} (hk : Odd k) :
    monomialBasisFinset k = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_monomialBasisFinset_iff, Finset.notMem_empty, iff_false]
  rcases hk with ⟨m, rfl⟩
  omega

/-- At weight `2`, `monomialBasisFinset 2` is empty. -/
theorem monomialBasisFinset_two_eq_empty : monomialBasisFinset 2 = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_monomialBasisFinset_iff, Finset.notMem_empty, iff_false]
  omega

/-- The level-one modular form `E₄ ^ ab.1 * E₆ ^ ab.2` of weight `4 * ab.1 + 6 * ab.2`. -/
def eisensteinMonomial (ab : ℕ × ℕ) : ModularForm 𝒮ℒ (4 * ab.1 + 6 * ab.2 : ℕ) :=
  ModularForm.mcast (by push_cast; ring) ((E₄.pow ab.1).mul (E₆.pow ab.2))

/-- Explicit definition of `ModularForm.eisensteinMonomial`. -/
theorem eisensteinMonomial_def (ab : ℕ × ℕ) :
    eisensteinMonomial ab =
      ModularForm.mcast (by push_cast; ring) ((E₄.pow ab.1).mul (E₆.pow ab.2)) := by
  rw [eisensteinMonomial]

/-- Pointwise evaluation of `ModularForm.eisensteinMonomial`. -/
@[simp, grind =]
theorem coe_eisensteinMonomial (ab : ℕ × ℕ) (z : ℍ) :
    eisensteinMonomial ab z = E₄ z ^ ab.1 * E₆ z ^ ab.2 := by
  simp [eisensteinMonomial]

/-- Evaluation of the monomial `X₀^a * X₁^b` under `ModularForm.evalE₄E₆` lands purely in degree
`4 * a + 6 * b` with component `ModularForm.eisensteinMonomial (a, b)`. -/
theorem evalE₄E₆_X_zero_pow_mul_X_one_pow (a b : ℕ) :
    evalE₄E₆ (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      DirectSum.of (ModularForm 𝒮ℒ) ((4 * a + 6 * b : ℕ) : ℤ) (eisensteinMonomial (a, b)) := by
  rw [map_mul, map_pow, map_pow, evalE₄E₆_X_zero, evalE₄E₆_X_one,
    ModularForm.directSum_of_pow, ModularForm.directSum_of_pow, DirectSum.of_mul_of]
  have hdeg : (a : ℤ) * 4 + (b : ℤ) * 6 = ((4 * a + 6 * b : ℕ) : ℤ) := by omega
  refine DirectSum.of_eq_of_gradedMonoid_eq (ModularForm.gradedMonoid_eq_of_cast hdeg ?_)
  change ModularForm.mcast hdeg ((E₄.pow a).mul (E₆.pow b)) = eisensteinMonomial (a, b)
  ext z
  rw [coe_eisensteinMonomial]
  simp

/-! ### 2. Eisenstein Monomial Basis for `ModularForm 𝒮ℒ k` -/

private def pairEquiv : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ where
  toFun d := (d 0, d 1)
  invFun ab := Finsupp.single 0 ab.1 + Finsupp.single 1 ab.2
  left_inv d := by
    ext i
    fin_cases i <;> simp
  right_inv ab := by
    ext <;> simp

private lemma pairEquiv_symm_apply_zero (ab : ℕ × ℕ) : pairEquiv.symm ab 0 = ab.1 := by
  simp [pairEquiv]

private lemma pairEquiv_symm_apply_one (ab : ℕ × ℕ) : pairEquiv.symm ab 1 = ab.2 := by
  simp [pairEquiv]

private lemma weight_4_6_eq (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (![4, 6] : Fin 2 → ℕ) d = 4 * d 0 + 6 * d 1 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_two, mul_comm]

private lemma X_zero_pow_mul_X_one_pow_eq_monomial (a b : ℕ) :
    (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (pairEquiv.symm (a, b)) 1 := by
  rw [MvPolynomial.monomial_fin_two, pairEquiv_symm_apply_zero, pairEquiv_symm_apply_one,
    map_one, one_mul]

private lemma evalE₄E₆_X_pow_mul_eq_of {a b m : ℕ} (hm : 4 * a + 6 * b = m) :
    evalE₄E₆ (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      DirectSum.of (ModularForm 𝒮ℒ) (m : ℤ)
        (ModularForm.mcast (by exact_mod_cast hm) (eisensteinMonomial (a, b))) := by
  rw [evalE₄E₆_X_zero_pow_mul_X_one_pow]
  have hkm : ((4 * a + 6 * b : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hm
  exact DirectSum.of_eq_of_gradedMonoid_eq (ModularForm.gradedMonoid_eq_of_cast hkm rfl)

private lemma evalE₄E₆_eq_of_isWeightedHomogeneous {m : ℕ} (q : MvPolynomial (Fin 2) ℂ)
    (hq : MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) q m) :
    evalE₄E₆ q = DirectSum.of (ModularForm 𝒮ℒ) (m : ℤ) ((evalE₄E₆ q) (m : ℤ)) := by
  have hex : ∃ y : ModularForm 𝒮ℒ (m : ℤ),
      evalE₄E₆ q = DirectSum.of (ModularForm 𝒮ℒ) (m : ℤ) y := by
    have hterm : ∀ d ∈ q.support, ∃ y : ModularForm 𝒮ℒ (m : ℤ),
        evalE₄E₆ (MvPolynomial.monomial d (q.coeff d)) =
          DirectSum.of (ModularForm 𝒮ℒ) (m : ℤ) y := by
      intro d hd
      have hwd : 4 * d 0 + 6 * d 1 = m := by
        rw [← weight_4_6_eq d]
        exact hq (MvPolynomial.mem_support_iff.mp hd)
      refine ⟨q.coeff d • ModularForm.mcast (by exact_mod_cast hwd) (eisensteinMonomial (d 0, d 1)),
        ?_⟩
      rw [MvPolynomial.monomial_fin_two, mul_assoc, ← MvPolynomial.smul_eq_C_mul,
        map_smul, evalE₄E₆_X_pow_mul_eq_of hwd, ← DirectSum.of_smul]
    choose y hy using hterm
    refine ⟨∑ d ∈ q.support.attach, y d.1 d.2, ?_⟩
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
    rw [map_sum, map_sum, ← Finset.sum_attach q.support]
    exact Finset.sum_congr rfl fun d _ ↦ hy d.1 d.2
  obtain ⟨y, hy⟩ := hex
  rw [hy, DirectSum.of_eq_same]

private lemma weightedHomogeneousComponent_eq_self_of_eval {k : ℕ}
    (p : MvPolynomial (Fin 2) ℂ) (f : ModularForm 𝒮ℒ k)
    (hp : evalE₄E₆ p = DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) f) :
    p = MvPolynomial.weightedHomogeneousComponent (![4, 6] : Fin 2 → ℕ) k p := by
  classical
  let comp := fun m : ℕ ↦ MvPolynomial.weightedHomogeneousComponent (![4, 6] : Fin 2 → ℕ) m p
  let S : Finset ℕ :=
    insert k (MvPolynomial.weightedHomogeneousComponent_finsupp (w := ![4, 6]) p).toFinset
  have hp_sum : p = ∑ m ∈ S, comp m := by
    have hsub : Function.support comp ⊆ (S : Set ℕ) := fun m hm ↦
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        ((MvPolynomial.weightedHomogeneousComponent_finsupp (w := ![4, 6]) p).mem_toFinset.mpr
          hm))
    rw [← MvPolynomial.sum_weightedHomogeneousComponent (![4, 6] : Fin 2 → ℕ) p,
      finsum_eq_sum_of_support_subset _ hsub]
  have hev_sum : evalE₄E₆ p =
      ∑ m ∈ S, DirectSum.of (ModularForm 𝒮ℒ) (m : ℤ) ((evalE₄E₆ (comp m)) (m : ℤ)) := by
    conv_lhs => rw [hp_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ evalE₄E₆_eq_of_isWeightedHomogeneous (comp m)
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous m p)
  have hcomp_k : (evalE₄E₆ (comp k)) (k : ℤ) = f := by
    have h1 := congrArg (fun x : DirectSum ℤ (ModularForm 𝒮ℒ) ↦ x (k : ℤ)) hev_sum
    rw [hp, DirectSum.of_eq_same, DirectSum.sum_apply, Finset.sum_eq_single k] at h1
    · rw [DirectSum.of_eq_same] at h1
      exact h1.symm
    · intro m _ hmk
      exact DirectSum.of_eq_of_ne _ _ _ (by exact_mod_cast hmk.symm)
    · intro hkS
      exact absurd (Finset.mem_insert_self k _) hkS
  symm
  apply TauCeti.ModularForm.evalE₄E₆_injective
  rw [evalE₄E₆_eq_of_isWeightedHomogeneous (comp k)
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k p), hcomp_k, hp]

private def monomialAtom (k : ℕ) (ab : monomialBasisFinset k) : ModularForm 𝒮ℒ k :=
  ModularForm.mcast (by exact_mod_cast mem_monomialBasisFinset_iff.mp ab.2)
    (eisensteinMonomial ab.1)

private lemma linearIndependent_monomialAtom (k : ℕ) :
    LinearIndependent ℂ (monomialAtom k) := by
  classical
  refine linearIndependent_iff'.mpr fun s c hc ab₀ hab₀ ↦ ?_
  have hds : ∑ ab ∈ s, c ab • DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) (monomialAtom k ab) = 0 := by
    have h0 := congrArg (DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ)) hc
    simpa only [map_sum, DirectSum.of_smul, map_zero] using h0
  have hev : evalE₄E₆ (∑ ab ∈ s,
      c ab • (MvPolynomial.X (0 : Fin 2) ^ ab.1.1 * MvPolynomial.X (1 : Fin 2) ^ ab.1.2)) =
      evalE₄E₆ 0 := by
    rw [map_zero, map_sum, ← hds]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [map_smul, evalE₄E₆_X_pow_mul_eq_of (mem_monomialBasisFinset_iff.mp ab.2)]
    rfl
  have hpoly : (∑ ab ∈ s,
      c ab • (MvPolynomial.X (0 : Fin 2) ^ ab.1.1 * MvPolynomial.X (1 : Fin 2) ^ ab.1.2) :
        MvPolynomial (Fin 2) ℂ) = 0 :=
    TauCeti.ModularForm.evalE₄E₆_injective hev
  have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff (pairEquiv.symm ab₀.1)) hpoly
  simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    X_zero_pow_mul_X_one_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul] at hcoeff
  rw [Finset.sum_eq_single ab₀] at hcoeff
  · simpa using hcoeff
  · intro ab _ hab_ne
    have hne : pairEquiv.symm ab.1 ≠ pairEquiv.symm ab₀.1 := fun h ↦
      hab_ne (Subtype.ext (pairEquiv.symm.injective h))
    simp [hne]
  · intro hnot
    exact absurd hab₀ hnot

private lemma top_le_span_monomialAtom (k : ℕ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (monomialAtom k)) := by
  classical
  rintro f -
  let p : MvPolynomial (Fin 2) ℂ :=
    TauCeti.ModularForm.mvPolynomialEquivModularForms.symm (DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) f)
  have hp_eval : evalE₄E₆ p = DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) f := by
    rw [← TauCeti.ModularForm.mvPolynomialEquivModularForms_apply]
    exact TauCeti.ModularForm.mvPolynomialEquivModularForms.apply_symm_apply _
  have hp_wh : MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) p k := by
    rw [weightedHomogeneousComponent_eq_self_of_eval p f hp_eval]
    exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k p
  let c : monomialBasisFinset k → ℂ := fun ab ↦ p.coeff (pairEquiv.symm ab.1)
  have hp_decomp : p = ∑ ab : monomialBasisFinset k,
      c ab • (MvPolynomial.X (0 : Fin 2) ^ ab.1.1 * MvPolynomial.X (1 : Fin 2) ^ ab.1.2) := by
    ext d
    simp only [c, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
      X_zero_pow_mul_X_one_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hd : pairEquiv d ∈ monomialBasisFinset k
    · rw [Finset.sum_eq_single ⟨pairEquiv d, hd⟩]
      · simp
      · intro ab _ hab
        rw [ite_eq_right]
        intro heq
        exact hab (Subtype.ext (by
          calc ab.1 = pairEquiv (pairEquiv.symm ab.1) := (pairEquiv.apply_symm_apply ab.1).symm
            _ = pairEquiv d := congrArg pairEquiv heq))
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · refine hp_wh.coeff_eq_zero d ?_
        rw [weight_4_6_eq]
        intro hwk
        exact hd (mem_monomialBasisFinset_iff.mpr hwk)
      · intro ab _
        rw [ite_eq_right]
        intro heq
        apply hd
        have hab_eq : ab.1 = pairEquiv d := by
          calc ab.1 = pairEquiv (pairEquiv.symm ab.1) := (pairEquiv.apply_symm_apply ab.1).symm
            _ = pairEquiv d := congrArg pairEquiv heq
        rw [← hab_eq]
        exact ab.2
  have hf_eq : f = ∑ ab : monomialBasisFinset k, c ab • monomialAtom k ab := by
    have hev_eq : DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) (∑ ab : monomialBasisFinset k,
        c ab • monomialAtom k ab) = DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) f := by
      rw [← hp_eval]
      conv_rhs => rw [hp_decomp]
      simp only [map_sum, map_smul, DirectSum.of_smul]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [evalE₄E₆_X_pow_mul_eq_of (mem_monomialBasisFinset_iff.mp ab.2)]
      rfl
    exact (DirectSum.of_injective (β := ModularForm 𝒮ℒ) (k : ℤ) hev_eq).symm
  rw [hf_eq]
  exact Submodule.sum_mem _ fun ab _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab, rfl⟩)

/-- **Eisenstein monomial basis of $M_k(\mathrm{SL}_2(\mathbb{Z}))$**: for every $k \in \mathbb{N}$,
the Eisenstein monomials $E_4^a E_6^b$ with $4a + 6b = k$ form a $\mathbb{C}$-basis of
`ModularForm 𝒮ℒ k`. -/
def eisensteinBasis (k : ℕ) : Module.Basis (monomialBasisFinset k) ℂ (ModularForm 𝒮ℒ k) :=
  Module.Basis.mk (linearIndependent_monomialAtom k) (top_le_span_monomialAtom k)

/-- Each vector of `ModularForm.eisensteinBasis k` is the weight-cast Eisenstein monomial
$E_4^a E_6^b$. -/
@[simp]
theorem coe_eisensteinBasis_apply (k : ℕ) (ab : monomialBasisFinset k) :
    eisensteinBasis k ab =
      ModularForm.mcast (by exact_mod_cast mem_monomialBasisFinset_iff.mp ab.2)
        (eisensteinMonomial ab.1) := by
  rw [eisensteinBasis, Module.Basis.coe_mk]
  rfl

/-- Expansion of any level-one modular form of weight `k : ℕ` in the Eisenstein monomial basis. -/
theorem eisensteinBasis_repr_sum (k : ℕ) (f : ModularForm 𝒮ℒ k) :
    ∑ ab : monomialBasisFinset k, (eisensteinBasis k).repr f ab • eisensteinBasis k ab = f :=
  (eisensteinBasis k).sum_repr f

/-- Pointwise expansion of any level-one modular form of weight `k : ℕ` as a unique linear
combination of the Eisenstein monomials $E_4^a E_6^b$. -/
theorem eisensteinBasis_repr_sum_apply (k : ℕ) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    f z = ∑ ab : monomialBasisFinset k,
      (eisensteinBasis k).repr f ab * (E₄ z ^ ab.1.1 * E₆ z ^ ab.1.2) := by
  conv_lhs => rw [← eisensteinBasis_repr_sum k f]
  simp only [sum_apply, smul_apply, smul_eq_mul, coe_eisensteinBasis_apply, ModularForm.mcast_apply,
    coe_eisensteinMonomial]

/-- The cardinality of `ModularForm.monomialBasisFinset k` equals
`Module.finrank ℂ (ModularForm 𝒮ℒ k)`. -/
theorem card_monomialBasisFinset_eq_finrank (k : ℕ) :
    (monomialBasisFinset k).card = Module.finrank ℂ (ModularForm 𝒮ℒ k) := by
  rw [Module.finrank_eq_card_basis (eisensteinBasis k), Fintype.card_coe]

/-- Every Eisenstein monomial $E_4^a E_6^b$ is nonzero. -/
theorem eisensteinMonomial_ne_zero (ab : ℕ × ℕ) : eisensteinMonomial ab ≠ 0 := by
  intro h0
  have hne := (eisensteinBasis (4 * ab.1 + 6 * ab.2)).ne_zero
    ⟨ab, mem_monomialBasisFinset_iff.mpr rfl⟩
  apply hne
  rw [coe_eisensteinBasis_apply, h0]
  ext z
  simp

end ModularForm

namespace CuspForm

/-! ### 3. Cusp Exponent Finsets, $\Delta E_4^a E_6^b$ Atoms, and Basis of `CuspForm 𝒮ℒ k` -/

/-- Finite set of Eisenstein exponent pairs `(a, b) : ℕ × ℕ` for cusp forms of weight `k : ℕ`,
consisting of pairs with `4 * a + 6 * b = k - 12` when `12 ≤ k` and `∅` otherwise. -/
def cuspExponentFinset (k : ℕ) : Finset (ℕ × ℕ) :=
  if 12 ≤ k then ModularForm.monomialBasisFinset (k - 12) else ∅

/-- Explicit definition of `CuspForm.cuspExponentFinset`. -/
theorem cuspExponentFinset_def (k : ℕ) :
    cuspExponentFinset k =
      if 12 ≤ k then ModularForm.monomialBasisFinset (k - 12) else ∅ := by
  rw [cuspExponentFinset]

/-- Membership criterion for `CuspForm.cuspExponentFinset`. -/
@[simp, grind =]
theorem mem_cuspExponentFinset_iff {k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ cuspExponentFinset k ↔ 12 ≤ k ∧ 4 * ab.1 + 6 * ab.2 = k - 12 := by
  by_cases hk : 12 ≤ k <;> simp [cuspExponentFinset, hk]

/-- For `k < 12`, `cuspExponentFinset k` is empty. -/
theorem cuspExponentFinset_eq_empty_of_lt {k : ℕ} (hk : k < 12) :
    cuspExponentFinset k = ∅ := by
  simp [cuspExponentFinset, show ¬ 12 ≤ k by omega]

/-- For odd weight `k`, `cuspExponentFinset k` is empty. -/
theorem cuspExponentFinset_eq_empty_of_odd {k : ℕ} (hk : Odd k) :
    cuspExponentFinset k = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_cuspExponentFinset_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hk12, hab⟩
  rcases hk with ⟨m, rfl⟩
  omega

/-- At weight `12`, `cuspExponentFinset 12` equals `{(0, 0)}`. -/
theorem cuspExponentFinset_twelve : cuspExponentFinset 12 = {(0, 0)} := by
  simp [cuspExponentFinset, ModularForm.monomialBasisFinset_zero]

/-- At weight `14`, `cuspExponentFinset 14` is empty. -/
theorem cuspExponentFinset_fourteen_eq_empty : cuspExponentFinset 14 = ∅ := by
  simp [cuspExponentFinset, ModularForm.monomialBasisFinset_two_eq_empty]

/-- The level-one cusp form atom $\Delta E_4^a E_6^b$ of weight `k : ℕ` for
`ab : cuspExponentFinset k`. -/
def cuspEisensteinAtom (k : ℕ) (ab : cuspExponentFinset k) : CuspForm 𝒮ℒ k :=
  CuspForm.discriminantEquiv.symm
    (ModularForm.mcast
      (show ((4 * ab.1.1 + 6 * ab.1.2 : ℕ) : ℤ) = (k : ℤ) - 12 by
        have h := mem_cuspExponentFinset_iff.mp ab.2
        omega)
      (ModularForm.eisensteinMonomial ab.1))

/-- Explicit definition of `CuspForm.cuspEisensteinAtom`. -/
theorem cuspEisensteinAtom_def (k : ℕ) (ab : cuspExponentFinset k) :
    cuspEisensteinAtom k ab =
      CuspForm.discriminantEquiv.symm
        (ModularForm.mcast
          (show ((4 * ab.1.1 + 6 * ab.1.2 : ℕ) : ℤ) = (k : ℤ) - 12 by
            have h := mem_cuspExponentFinset_iff.mp ab.2
            omega)
          (ModularForm.eisensteinMonomial ab.1)) := by
  rw [cuspEisensteinAtom]

/-- Pointwise evaluation of `CuspForm.cuspEisensteinAtom` as `Δ * E₄^a * E₆^b`. -/
@[simp, grind =]
theorem coe_cuspEisensteinAtom (k : ℕ) (ab : cuspExponentFinset k) (z : ℍ) :
    cuspEisensteinAtom k ab z =
      discriminant z * ModularForm.E₄ z ^ ab.1.1 * ModularForm.E₆ z ^ ab.1.2 := by
  change CuspForm.ofMulDiscriminant _ z = _
  rw [CuspForm.ofMulDiscriminant_apply, ModularForm.mcast_apply,
    ModularForm.coe_eisensteinMonomial, ← CuspForm.coe_discriminant, mul_assoc]

/-- Pointwise evaluation of `CuspForm.cuspEisensteinAtom` purely in terms of $E_4$ and $E_6$. -/
theorem coe_cuspEisensteinAtom_eq_E₄_E₆ (k : ℕ) (ab : cuspExponentFinset k) (z : ℍ) :
    cuspEisensteinAtom k ab z =
      ((ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) / 1728) *
        ModularForm.E₄ z ^ ab.1.1 * ModularForm.E₆ z ^ ab.1.2 := by
  rw [coe_cuspEisensteinAtom, CuspForm.coe_discriminant,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]

private def mcastLinearEquiv {a b : ℤ} (h : a = b) :
    ModularForm 𝒮ℒ a ≃ₗ[ℂ] ModularForm 𝒮ℒ b where
  toFun := ModularForm.mcast h
  invFun := ModularForm.mcast h.symm
  left_inv _ := ModularForm.ext fun _ ↦ rfl
  right_inv _ := ModularForm.ext fun _ ↦ rfl
  map_add' _ _ := ModularForm.ext fun _ ↦ rfl
  map_smul' _ _ := ModularForm.ext fun _ ↦ rfl

private lemma coe_mcastLinearEquiv {a b : ℤ} (h : a = b) (f : ModularForm 𝒮ℒ a) (z : ℍ) :
    mcastLinearEquiv h f z = f z :=
  rfl

/-- **Eisenstein monomial basis of $S_k(\mathrm{SL}_2(\mathbb{Z}))$**: for every $k \in \mathbb{N}$,
the cusp atoms $\Delta E_4^a E_6^b$ indexed by `CuspForm.cuspExponentFinset k` form a
$\mathbb{C}$-basis of `CuspForm 𝒮ℒ k`. -/
def eisensteinBasis (k : ℕ) : Module.Basis (cuspExponentFinset k) ℂ (CuspForm 𝒮ℒ k) :=
  if hk : 12 ≤ k then
    let eIdx : ModularForm.monomialBasisFinset (k - 12) ≃ cuspExponentFinset k :=
      Equiv.subtypeEquivRight fun ab ↦ by simp [hk]
    let eMod : ModularForm 𝒮ℒ ((k - 12 : ℕ) : ℤ) ≃ₗ[ℂ] CuspForm 𝒮ℒ (k : ℤ) :=
      (mcastLinearEquiv (by omega)).trans CuspForm.discriminantEquiv.symm
    ((ModularForm.eisensteinBasis (k - 12)).map eMod).reindex eIdx
  else
    have : Subsingleton (CuspForm 𝒮ℒ k) :=
      ⟨fun f g ↦ by
        have h0 := rank_zero_iff_forall_zero.mp
          (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := (k : ℤ)) (by omega))
        exact (h0 f).trans (h0 g).symm⟩
    have : IsEmpty (cuspExponentFinset k) :=
      ⟨fun ab ↦ hk (mem_cuspExponentFinset_iff.mp ab.2).1⟩
    Module.Basis.empty (CuspForm 𝒮ℒ k)

/-- Each vector of `CuspForm.eisensteinBasis k` is `CuspForm.cuspEisensteinAtom k ab`. -/
@[simp]
theorem coe_eisensteinBasis_apply (k : ℕ) (ab : cuspExponentFinset k) :
    eisensteinBasis k ab = cuspEisensteinAtom k ab := by
  by_cases hk : 12 ≤ k
  · ext z
    rw [eisensteinBasis]
    split_ifs
    simp only [Module.Basis.coe_reindex, Function.comp_apply, Module.Basis.map_apply,
      LinearEquiv.trans_apply, coe_cuspEisensteinAtom]
    change CuspForm.ofMulDiscriminant _ z = _
    rw [CuspForm.ofMulDiscriminant_apply, coe_mcastLinearEquiv,
      ModularForm.coe_eisensteinBasis_apply, ModularForm.mcast_apply,
      ModularForm.coe_eisensteinMonomial, mul_assoc]
    rfl
  · exact absurd (mem_cuspExponentFinset_iff.mp ab.2).1 hk

/-- Expansion of any level-one cusp form of weight `k : ℕ` in the cusp Eisenstein basis. -/
theorem eisensteinBasis_repr_sum (k : ℕ) (f : CuspForm 𝒮ℒ k) :
    ∑ ab : cuspExponentFinset k, (eisensteinBasis k).repr f ab • eisensteinBasis k ab = f :=
  (eisensteinBasis k).sum_repr f

/-- The cardinality of `CuspForm.cuspExponentFinset k` equals `Module.finrank ℂ (CuspForm 𝒮ℒ k)`. -/
theorem card_cuspExponentFinset_eq_finrank (k : ℕ) :
    (cuspExponentFinset k).card = Module.finrank ℂ (CuspForm 𝒮ℒ k) := by
  rw [Module.finrank_eq_card_basis (eisensteinBasis k), Fintype.card_coe]

/-- Every cusp Eisenstein atom $\Delta E_4^a E_6^b$ is nonzero. -/
theorem cuspEisensteinAtom_ne_zero (k : ℕ) (ab : cuspExponentFinset k) :
    cuspEisensteinAtom k ab ≠ 0 := by
  rw [← coe_eisensteinBasis_apply]
  exact (eisensteinBasis k).ne_zero ab

/-! ### 4. Polynomial Lift and Sturm Determination for Level-One Cusp Forms -/

/-- The canonical $\mathbb{C}$-linear embedding `CuspForm 𝒮ℒ k →ₗ[ℂ] MvPolynomial (Fin 2) ℂ`
sending a cusp form to the unique polynomial in `(X₀, X₁)` evaluating to it at `(E₄, E₆)`. -/
def toMvPolynomial (k : ℕ) : CuspForm 𝒮ℒ k →ₗ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun f :=
    TauCeti.ModularForm.mvPolynomialEquivModularForms.symm
      (DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) (CuspForm.toModularFormₗ f))
  map_add' f g := by
    simp only [map_add]
  map_smul' c f := by
    simp only [map_smul, DirectSum.of_smul, RingHom.id_apply]

/-- Applying `ModularForm.evalE₄E₆` to `CuspForm.toMvPolynomial k f` recovers `f` in grade `k`. -/
theorem evalE₄E₆_toMvPolynomial (k : ℕ) (f : CuspForm 𝒮ℒ k) :
    ModularForm.evalE₄E₆ (toMvPolynomial k f) =
      DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) (CuspForm.toModularFormₗ f) := by
  rw [toMvPolynomial, LinearMap.coe_mk, AddHom.coe_mk,
    ← TauCeti.ModularForm.mvPolynomialEquivModularForms_apply]
  exact TauCeti.ModularForm.mvPolynomialEquivModularForms.apply_symm_apply _

private def evalDirectSumAt (z : ℍ) : DirectSum ℤ (ModularForm 𝒮ℒ) →ₐ[ℂ] ℂ :=
  DirectSum.toAlgebra ℂ _
    (fun _ ↦ { toFun := fun g ↦ g z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
    rfl (fun _ _ ↦ rfl)

private lemma evalDirectSumAt_of (z : ℍ) (k : ℤ) (g : ModularForm 𝒮ℒ k) :
    evalDirectSumAt z (DirectSum.of (ModularForm 𝒮ℒ) k g) = g z :=
  DirectSum.toSemiring_of _ rfl (fun _ _ ↦ rfl) k g

/-- Evaluating `CuspForm.toMvPolynomial k f` at `![ModularForm.E₄ z, ModularForm.E₆ z]` recovers
`f z`. -/
@[simp]
theorem eval_toMvPolynomial (k : ℕ) (f : CuspForm 𝒮ℒ k) (z : ℍ) :
    MvPolynomial.eval ![ModularForm.E₄ z, ModularForm.E₆ z] (toMvPolynomial k f) = f z := by
  have hAlg : (evalDirectSumAt z).comp ModularForm.evalE₄E₆ =
      MvPolynomial.aeval ![ModularForm.E₄ z, ModularForm.E₆ z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [evalDirectSumAt_of]
  have hpt := AlgHom.congr_fun hAlg (toMvPolynomial k f)
  simp only [AlgHom.comp_apply, evalE₄E₆_toMvPolynomial, evalDirectSumAt_of,
    CuspForm.toModularFormₗ_apply] at hpt
  exact hpt.symm

/-- `CuspForm.toMvPolynomial k` is injective for every `k : ℕ`. -/
theorem toMvPolynomial_injective (k : ℕ) : Function.Injective (toMvPolynomial k) := by
  intro f g hfg
  apply CuspForm.toModularFormₗ_injective
  apply DirectSum.of_injective (β := ModularForm 𝒮ℒ) (k : ℤ)
  rw [← evalE₄E₆_toMvPolynomial k f, ← evalE₄E₆_toMvPolynomial k g, hfg]

/-- `CuspForm.toMvPolynomial k f` is weighted homogeneous of degree `k` for weights `(4, 6)`. -/
theorem isWeightedHomogeneous_toMvPolynomial (k : ℕ) (f : CuspForm 𝒮ℒ k) :
    MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) (toMvPolynomial k f) k := by
  have hev : ModularForm.evalE₄E₆ (toMvPolynomial k f) =
      DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) (CuspForm.toModularFormₗ f) :=
    evalE₄E₆_toMvPolynomial k f
  rw [ModularForm.weightedHomogeneousComponent_eq_self_of_eval _ (CuspForm.toModularFormₗ f) hev]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k _

/-- `CuspForm.toMvPolynomial k` sends the cusp atom `Δ E₄^a E₆^b` to
`((1 / 1728 : ℂ) • (X₀^3 - X₁^2)) * X₀^a * X₁^b`. -/
theorem toMvPolynomial_cuspEisensteinAtom (k : ℕ) (ab : cuspExponentFinset k) :
    toMvPolynomial k (cuspEisensteinAtom k ab) =
      ((1 / 1728 : ℂ) • (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2)) *
        (MvPolynomial.X 0 ^ ab.1.1 * MvPolynomial.X 1 ^ ab.1.2) := by
  apply TauCeti.ModularForm.evalE₄E₆_injective
  rw [evalE₄E₆_toMvPolynomial, map_mul, map_smul, map_sub, map_pow, map_pow,
    ModularForm.evalE₄E₆_X_zero, ModularForm.evalE₄E₆_X_one,
    ← ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq_graded,
    ModularForm.evalE₄E₆_X_zero_pow_mul_X_one_pow, DirectSum.of_mul_of]
  have hdeg : (k : ℤ) = (12 : ℤ) + ((4 * ab.1.1 + 6 * ab.1.2 : ℕ) : ℤ) := by
    have h := mem_cuspExponentFinset_iff.mp ab.2
    omega
  refine DirectSum.of_eq_of_gradedMonoid_eq (ModularForm.gradedMonoid_eq_of_cast hdeg ?_)
  change ModularForm.mcast hdeg (CuspForm.toModularFormₗ (cuspEisensteinAtom k ab)) =
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12).mul (ModularForm.eisensteinMonomial ab.1)
  ext z
  rw [ModularForm.mcast_apply, CuspForm.toModularFormₗ_apply, coe_cuspEisensteinAtom,
    ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_eisensteinMonomial, mul_assoc]
  rfl

/-- At level one, `ModularForm.sturmLength 𝒮ℒ k` equals `k / 12 + 1`. -/
theorem _root_.ModularForm.sturmLength_SL2Z (k : ℕ) :
    ModularForm.sturmLength 𝒮ℒ k = k / 12 + 1 := by
  have hsub : (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ = ⊤ := by
    ext x
    simp
  have hcard : Nat.card (𝒮ℒ ⧸ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) = 1 := by
    rw [hsub, Nat.card_eq_one_iff_unique]
    exact ⟨QuotientGroup.subsingleton_quotient_top, inferInstance⟩
  rw [ModularForm.sturmLength_def, hcard]
  simp

/-- **Sturm determination for level-one cusp forms**: two cusp forms of weight `k : ℕ` for
`SL(2, ℤ)` whose `q`-expansions at `∞` agree on all indices `i ≤ k / 12` are equal. -/
theorem eq_of_qExpansion_coeff_eq_upTo_sturm {k : ℕ} {f g : CuspForm 𝒮ℒ k}
    (h : ∀ i ≤ k / 12, (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) : f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply sub_eq_zero.mp
  refine ModularForm.sturm_bound_levelOne_nat (k := k) (f := CuspForm.toModularFormₗ (f - g)) ?_
  refine lt_of_lt_of_le
    (show (↑(k / 12) : ℕ∞) < ↑(k / 12 + 1) by exact_mod_cast Nat.lt_succ_self (k / 12)) ?_
  refine PowerSeries.nat_le_order _ _ fun i hi ↦ ?_
  have hsub : (⇑(CuspForm.toModularFormₗ (f - g)) : ℍ → ℂ) = ⇑f - ⇑g := rfl
  rw [hsub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, sub_eq_zero]
  exact h i (Nat.lt_succ_iff.mp hi)

/-- **Sturm injectivity for level-one cusp forms**: the map recording the first `k / 12 + 1`
`q`-expansion coefficients of a weight-`k` cusp form for `SL(2, ℤ)` is injective. -/
theorem sturm_coeffs_injective_levelOne (k : ℕ) :
    Function.Injective
      (fun f : CuspForm 𝒮ℒ k ↦ fun i : Fin (k / 12 + 1) ↦ (qExpansion 1 f).coeff i) :=
  fun _ _ hfg ↦ eq_of_qExpansion_coeff_eq_upTo_sturm fun i hi ↦
    congrFun hfg ⟨i, Nat.lt_succ_of_le hi⟩

end CuspForm

end
