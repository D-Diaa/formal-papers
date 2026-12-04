module

public import PaperLib.Topology.Instances.AddCircle
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.WittVector.Frobenius

import Mathlib.RingTheory.WittVector.Compare

/-!
# Bökstedt, Nygaard--Witt, and Periodic Graded Algebras and Circle Quotients

Under standard Lean axioms, graded algebra underlying Bökstedt periodicity, the Nygaard--Witt
algebra
$W(k)[u, v]/(uv - p)$, the periodic Laurent ring $W(k)[\sigma^{\pm 1}]$, the exact
$\mathbb{F}_p$-computation of $\varphi - \mathrm{can}$ driving $\mathrm{TC}_*(\mathbb{F}_p)$, and
the cyclic circle-group quotient $\mathbb{T} / C_n \simeq_{\mathrm{top}} \mathbb{T}$ on canonical
`Mathlib` and `PaperLib` carriers.

## Main declarations

In `namespace NygaardWitt`:
- **Bökstedt graded ring $k[\mu]$ ($|\mu| = 2$)**: `NygaardWitt.bokstedtGradedSubmodule`,
  `NygaardWitt.bokstedtEvenLinearEquiv`, `NygaardWitt.instGradedMonoidBokstedtGradedSubmodule`,
  `NygaardWitt.isInternal_bokstedtGradedSubmodule`, `NygaardWitt.instNontrivialBokstedtEvenZMod`.
- **Nygaard--Witt algebra $W(k)[u, v]/(uv - p)$ ($|u| = 2$, $|v| = -2$)**:
  `NygaardWitt.nygaardRelIdeal`, `NygaardWitt.NygaardWittAlg`, `NygaardWitt.nygaardGenU`,
  `NygaardWitt.nygaardGenV`, `NygaardWitt.nygaardGenU_mul_nygaardGenV`,
  `NygaardWitt.nygaardCanonicalAlgHom`, `NygaardWitt.nygaardFrobeniusRingHom`,
  `NygaardWitt.nygaardGradedSubmodule`, `NygaardWitt.nygaardEvenGen`,
  `NygaardWitt.instGradedMonoidNygaardGradedSubmodule`, `NygaardWitt.nygaardEvenLinearEquiv`,
  `NygaardWitt.isInternal_nygaardGradedSubmodule`, `NygaardWitt.instNontrivialNygaardEvenZMod`,
  `NygaardWitt.nontrivial_nygaardWittAlg_zmod`.
- **Periodic Laurent ring $W(k)[\sigma^{\pm 1}]$ ($|\sigma| = 2$)**:
  `NygaardWitt.periodicGradedSubmodule`, `NygaardWitt.periodicEvenLinearEquiv`,
  `NygaardWitt.instGradedMonoidPeriodicGradedSubmodule`,
  `NygaardWitt.isInternal_periodicGradedSubmodule`, `NygaardWitt.instNontrivialPeriodicEvenZMod`.
- **Exact $\mathbb{F}_p$-computation of $\varphi - \mathrm{can}$**:
  `NygaardWitt.isUnit_one_sub_pow_padicInt`, `NygaardWitt.isUnit_pow_sub_one_padicInt`,
  `NygaardWitt.frobenius_sub_canonical_nygaardEvenGen_zmod`,
  `NygaardWitt.isUnit_wittVector_factor_zmod`, `NygaardWitt.nygaardDiffHomZMod`,
  `NygaardWitt.nygaardDiffHomZMod_zero`, `NygaardWitt.nygaardDiffHomZMod_odd`,
  `NygaardWitt.bijective_nygaardDiffHomZMod_two_mul`,
  `NygaardWitt.bijective_nygaardDiffHomZMod_of_ne_zero`,
  `NygaardWitt.bijective_nygaardDiffHomZMod_iff`, `NygaardWitt.nygaardDiffLinearEquivZMod`,
  `NygaardWitt.ker_nygaardDiffHomZMod_zero`, `NygaardWitt.range_nygaardDiffHomZMod_zero`,
  `NygaardWitt.ker_nygaardDiffHomZMod_of_ne_zero`,
  `NygaardWitt.range_nygaardDiffHomZMod_of_ne_zero`.
- **Circle-group cyclic quotient $\mathbb{T} / C_n \simeq_+ \mathbb{T}$**:
  `AddCircle.quotientTorsionContinuousAddEquiv`, `AddCircle.quotientTorsionAddEquiv`,
  `AddCircle.instNontrivialTorsionAddSubgroup`, `AddCircle.instNontrivialQuotientTorsion`,
  `AddCircle.torsionAddSubgroup_one`, `AddCircle.torsionAddSubgroup_zero_period`,
  `AddCircle.not_injective_mk_torsionAddSubgroup`.
-/

public section

noncomputable section

namespace NygaardWitt

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

private lemma isInternal_of_proj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : ℤ → Submodule R M) (proj : ∀ i : ℤ, M →+ A i)
    (h_same : ∀ (i : ℤ) (x : A i), proj i x.1 = x)
    (h_ne : ∀ {i j : ℤ}, j ≠ i → ∀ x : A j, proj i x.1 = 0)
    (h_top : (⨆ i : ℤ, A i) = ⊤) :
    DirectSum.IsInternal A := by
  have hcomp : ∀ (i : ℤ) (d : DirectSum ℤ fun j ↦ A j),
      proj i (DirectSum.coeAddMonoidHom A d) = d i := by
    intro i d
    refine DirectSum.induction_on d (by simp) (fun j x ↦ ?_) (fun u v hu hv ↦ by
      rw [map_add, map_add, hu, hv, DirectSum.add_apply])
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hji : j = i
    · subst hji; rw [h_same, DirectSum.of_eq_same]
    · rw [h_ne hji, DirectSum.of_eq_of_ne (β := fun j ↦ A j) j i x (Ne.symm hji)]
  refine ⟨fun d₁ d₂ hd ↦ DirectSum.ext fun i ↦ by rw [← hcomp i d₁, ← hcomp i d₂, hd], ?_⟩
  intro m
  have hm : m ∈ ⨆ i : ℤ, A i := h_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction A (motive := fun x ↦ x ∈ Set.range (DirectSum.coeAddMonoidHom A))
    hm (fun i x hx ↦
      ⟨DirectSum.of (fun j ↦ A j) i ⟨x, hx⟩, DirectSum.coeAddMonoidHom_of A i ⟨x, hx⟩⟩)
    ⟨0, map_zero _⟩ fun x y ⟨dx, hdx⟩ ⟨dy, hdy⟩ ↦ ⟨dx + dy, by rw [map_add, hdx, hdy]⟩

private lemma isInternal_of_even_proj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : ℤ → Submodule R M) (proj : ∀ i : ℤ, M →+ A i)
    (hodd : ∀ j : ℤ, A (2 * j + 1) = ⊥)
    (hodd_proj : ∀ (j : ℤ) (x : M), (proj (2 * j + 1) x : M) = 0)
    (heven_same : ∀ (m : ℤ) (x : A (2 * m)), (proj (2 * m) x.1 : M) = x.1)
    (heven_ne : ∀ {m j : ℤ}, j ≠ 2 * m → ∀ x : A j, (proj (2 * m) x.1 : M) = 0)
    (h_top : (⨆ i : ℤ, A i) = ⊤) :
    DirectSum.IsInternal A := by
  refine isInternal_of_proj A proj (fun i ⟨x, hx⟩ ↦ Subtype.ext ?_)
    (fun {i j} hji ⟨x, hx⟩ ↦ Subtype.ext ?_) h_top
  · rcases Int.even_or_odd' i with ⟨m, rfl | rfl⟩
    · exact heven_same m ⟨x, hx⟩
    · rw [hodd m, Submodule.mem_bot] at hx; subst hx; exact hodd_proj m 0
  · rcases Int.even_or_odd' i with ⟨m, rfl | rfl⟩
    · exact heven_ne hji ⟨x, hx⟩
    · exact hodd_proj m x

private def mkGradedProj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : ℤ → Submodule R M) (P : ℤ → Prop) [DecidablePred P]
    (c : ℤ → M → R) (hc0 : ∀ i, c i 0 = 0) (hc_add : ∀ i x y, c i (x + y) = c i x + c i y)
    (g : ℤ → M) (hg : ∀ i, P i → g i ∈ A i) (i : ℤ) : M →+ A i where
  toFun x := if h : P i then ⟨c i x • g i, Submodule.smul_mem _ _ (hg i h)⟩ else 0
  map_zero' := by ext1; split_ifs <;> simp [hc0]
  map_add' x y := by ext1; split_ifs <;> simp [hc_add, add_smul]

private lemma mul_mem_iSup_of_gradedMonoid {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (G : ℤ → Submodule R A) [SetLike.GradedMonoid G] {x y : A}
    (hx : x ∈ ⨆ i : ℤ, G i) (hy : y ∈ ⨆ i : ℤ, G i) : x * y ∈ ⨆ i : ℤ, G i := by
  refine Submodule.iSup_induction G (motive := fun u ↦ u * y ∈ ⨆ k : ℤ, G k) hx
    (fun i u hu ↦ ?_) (by rw [zero_mul]; exact zero_mem _)
    (fun u₁ u₂ hu₁ hu₂ ↦ by rw [add_mul]; exact add_mem hu₁ hu₂)
  refine Submodule.iSup_induction G (motive := fun v ↦ u * v ∈ ⨆ k : ℤ, G k) hy
    (fun j v hv ↦ Submodule.mem_iSup_of_mem (i + j) (SetLike.mul_mem_graded hu hv))
    (by rw [mul_zero]; exact zero_mem _)
    (fun v₁ v₂ hv₁ hv₂ ↦ by rw [mul_add]; exact add_mem hv₁ hv₂)

private lemma coeff_smul_T {R : Type*} [CommRing R] (c : R) (m : ℤ) :
    (c • LaurentPolynomial.T m : LaurentPolynomial R).coeff m = c := by
  rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_eq_same

private lemma coeff_smul_T_of_ne {R : Type*} [CommRing R] (c : R) {m m' : ℤ} (hne : m' ≠ m) :
    (c • LaurentPolynomial.T m' : LaurentPolynomial R).coeff m = 0 := by
  rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_eq_of_ne (Ne.symm hne)

end PrivateHelpers

/-! ### Bökstedt Graded Polynomial Ring $k[\mu]$ ($|\mu| = 2$) -/

section BokstedtGraded

variable (k : Type*) [CommRing k]

/-- Degree-$n$ graded $k$-submodule of the Bökstedt polynomial ring $k[\mu]$ ($|\mu| = 2$),
spanned by $\mu^m$ when $n = 2m$ ($m \in \mathbb{N}$) and equal to $\bot$ otherwise. -/
def bokstedtGradedSubmodule (n : ℤ) : Submodule k (Polynomial k) :=
  Submodule.span k {f : Polynomial k | ∃ m : ℕ, n = 2 * (m : ℤ) ∧ f = Polynomial.X ^ m}

/-- Unfolding lemma for `NygaardWitt.bokstedtGradedSubmodule`. -/
lemma bokstedtGradedSubmodule_def (n : ℤ) :
    bokstedtGradedSubmodule k n =
      Submodule.span k {f : Polynomial k | ∃ m : ℕ, n = 2 * (m : ℤ) ∧ f = Polynomial.X ^ m} := by
  rfl

/-- In non-negative even degree $2m$, `bokstedtGradedSubmodule k (2 * m)` is spanned by $\mu^m$. -/
lemma bokstedtGradedSubmodule_two_mul_nat (m : ℕ) :
    bokstedtGradedSubmodule k (2 * (m : ℤ)) = Submodule.span k {Polynomial.X ^ m} := by
  apply congrArg (Submodule.span k)
  ext f
  exact ⟨fun ⟨m', hm, hf⟩ ↦ by
      obtain rfl : m' = m := by omega
      exact Set.mem_singleton_iff.mpr hf,
    fun hf ↦ ⟨m, rfl, Set.mem_singleton_iff.mp hf⟩⟩

/-- `bokstedtGradedSubmodule k n` vanishes in negative degrees $n < 0$. -/
lemma bokstedtGradedSubmodule_eq_bot_of_neg {n : ℤ} (hn : n < 0) :
    bokstedtGradedSubmodule k n = ⊥ := by
  rw [bokstedtGradedSubmodule, Submodule.span_eq_bot]
  rintro f ⟨m, hm, -⟩; omega

/-- `bokstedtGradedSubmodule k` vanishes in every odd degree `2 * j + 1`. -/
@[simp, grind =]
lemma bokstedtGradedSubmodule_eq_bot_of_odd (j : ℤ) :
    bokstedtGradedSubmodule k (2 * j + 1) = ⊥ := by
  rw [bokstedtGradedSubmodule, Submodule.span_eq_bot]
  rintro f ⟨m, hm, -⟩; omega

/-- Graded-monoid structure on `bokstedtGradedSubmodule k` inside $k[\mu]$. -/
instance instGradedMonoidBokstedtGradedSubmodule :
    SetLike.GradedMonoid (bokstedtGradedSubmodule k) where
  one_mem := by
    rw [show (0 : ℤ) = 2 * (0 : ℕ) by omega, bokstedtGradedSubmodule_two_mul_nat]
    exact Submodule.subset_span (by simp)
  mul_mem i j _ _ hx hy := by
    have hmul : bokstedtGradedSubmodule k i * bokstedtGradedSubmodule k j ≤
        bokstedtGradedSubmodule k (i + j) := by
      rw [bokstedtGradedSubmodule, bokstedtGradedSubmodule, bokstedtGradedSubmodule,
        Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨m₁, rfl, rfl⟩, _, ⟨m₂, rfl, rfl⟩, rfl⟩
      exact ⟨m₁ + m₂, by omega, (pow_add _ m₁ m₂).symm⟩
    exact hmul (Submodule.mul_mem_mul hx hy)

/-- Canonical $k$-linear isomorphism $k \simeq_k (k[\mu])_{2m}$ sending $c \mapsto c \cdot \mu^m$
with inverse extracting the degree-$m$ polynomial coefficient. -/
def bokstedtEvenLinearEquiv (m : ℕ) :
    k ≃ₗ[k] bokstedtGradedSubmodule k (2 * (m : ℤ)) where
  toFun c := ⟨c • Polynomial.X ^ m, by
    rw [bokstedtGradedSubmodule_two_mul_nat]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' r a := Subtype.ext (mul_smul r a _)
  invFun x := x.1.coeff m
  left_inv c := by simp
  right_inv := fun ⟨f, hf⟩ ↦ by
    rw [bokstedtGradedSubmodule_two_mul_nat, Submodule.mem_span_singleton] at hf
    rcases hf with ⟨c, rfl⟩; ext1; simp

/-- Coercion of `bokstedtEvenLinearEquiv k m c` to `Polynomial k` is `c • X ^ m`. -/
@[simp, grind =]
lemma bokstedtEvenLinearEquiv_apply_coe (m : ℕ) (c : k) :
    (bokstedtEvenLinearEquiv k m c : Polynomial k) = c • Polynomial.X ^ m := by rfl

/-- The inverse of `bokstedtEvenLinearEquiv k m` extracts the degree-`m` coefficient. -/
@[simp, grind =]
lemma bokstedtEvenLinearEquiv_symm_apply (m : ℕ) (x : bokstedtGradedSubmodule k (2 * (m : ℤ))) :
    (bokstedtEvenLinearEquiv k m).symm x = x.1.coeff m := by rfl

/-- Additive projection $k[\mu] \to_+ (k[\mu])_i$ onto the $i$-th graded Bökstedt piece. -/
def bokstedtGradedProj (i : ℤ) : Polynomial k →+ bokstedtGradedSubmodule k i :=
  mkGradedProj (bokstedtGradedSubmodule k) (fun j ↦ 0 ≤ j ∧ j % 2 = 0)
    (fun j f ↦ f.coeff (j / 2).toNat) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun j ↦ Polynomial.X ^ (j / 2).toNat)
    (fun j hj ↦ Submodule.subset_span ⟨(j / 2).toNat, by omega, rfl⟩) i

/-- Coercion of `bokstedtGradedProj k i f` to `Polynomial k`, extracting the degree-`(i / 2)`
term when `i` is nonnegative and even, and `0` otherwise. -/
@[simp, grind =]
lemma bokstedtGradedProj_apply_coe (i : ℤ) (f : Polynomial k) :
    (bokstedtGradedProj k i f : Polynomial k) =
      if 0 ≤ i ∧ i % 2 = 0 then f.coeff (i / 2).toNat • Polynomial.X ^ (i / 2).toNat else 0 := by
  dsimp [bokstedtGradedProj, mkGradedProj]
  split_ifs <;> rfl

/-- Internal direct-sum decomposition $k[\mu] \cong \bigoplus_{n \in \mathbb{Z}} (k[\mu])_n$. -/
theorem isInternal_bokstedtGradedSubmodule : DirectSum.IsInternal (bokstedtGradedSubmodule k) := by
  refine isInternal_of_even_proj (bokstedtGradedSubmodule k) (bokstedtGradedProj k)
    (bokstedtGradedSubmodule_eq_bot_of_odd k) (fun _ _ ↦ by simp)
    (fun m ⟨f, hf⟩ ↦ ?_) (fun {m j} hjm ⟨f, hf⟩ ↦ ?_) ?_
  · by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      have h1 : 0 ≤ 2 * (m : ℤ) := by omega
      have h2 : (2 * (m : ℤ)) % 2 = 0 := by omega
      have hd : ((2 * (m : ℤ)) / 2).toNat = m := by omega
      simp only [bokstedtGradedProj_apply_coe, h1, h2, and_self, ↓reduceIte, hd]
      exact congrArg Subtype.val ((bokstedtEvenLinearEquiv k m).apply_symm_apply ⟨f, hf⟩)
    · rw [bokstedtGradedSubmodule_eq_bot_of_neg k (by omega), Submodule.mem_bot] at hf
      subst hf; simp
  · by_cases hm : 0 ≤ m
    · have hcoeff : f.coeff m.toNat = 0 := by
        rw [bokstedtGradedSubmodule] at hf
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun r _ _ ha ↦ by simp [ha]) hf
        rintro _ ⟨m', rfl, rfl⟩; simp [show m.toNat ≠ m' by omega]
      simp [hm, hcoeff]
    · simp [hm]
  · rw [eq_top_iff]
    rintro f -
    refine Polynomial.induction_on' f (fun _ _ hp hq ↦ add_mem hp hq) fun m c ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, ← Algebra.smul_def]
    exact Submodule.mem_iSup_of_mem (2 * (m : ℤ)) (by
      rw [bokstedtGradedSubmodule_two_mul_nat]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl))

end BokstedtGraded

/-- Non-triviality of every non-negative even Bökstedt graded piece
$((\mathbb{Z}/p\mathbb{Z})[\mu])_{2m}$. -/
scoped instance instNontrivialBokstedtEvenZMod (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Nontrivial (bokstedtGradedSubmodule (ZMod p) (2 * (m : ℤ))) :=
  (bokstedtEvenLinearEquiv (ZMod p) m).symm.toEquiv.nontrivial

/-! ### Nygaard--Witt Algebra $W(k)[u, v]/(uv - p)$ ($|u| = 2$, $|v| = -2$) -/

section NygaardWittAlgebra

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]

/-- Defining relation ideal $(X_0 X_1 - p) \subset W(k)[X_0, X_1]$ of the Nygaard--Witt algebra
$W(k)[u, v]/(uv - p)$. -/
def nygaardRelIdeal : Ideal (MvPolynomial (Fin 2) (WittVector p k)) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (p : WittVector p k)}

/-- Unfolding lemma for `NygaardWitt.nygaardRelIdeal`. -/
lemma nygaardRelIdeal_def :
    nygaardRelIdeal p k =
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (p : WittVector p k)} := by
  rfl

/-- Membership in `nygaardRelIdeal p k` is equivalent to divisibility by $X_0 X_1 - p$. -/
@[simp]
lemma mem_nygaardRelIdeal_iff (f : MvPolynomial (Fin 2) (WittVector p k)) :
    f ∈ nygaardRelIdeal p k ↔
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (p : WittVector p k) ∣ f :=
  Ideal.mem_span_singleton

/-- The Nygaard--Witt $W(k)$-algebra $W(k)[u, v]/(uv - p)$ modeling
$\mathrm{TC}^-_*(k)$ for a perfect $\mathbb{F}_p$-algebra $k$. -/
abbrev NygaardWittAlg : Type _ :=
  MvPolynomial (Fin 2) (WittVector p k) ⧸ nygaardRelIdeal p k

/-- Degree-$2$ generator $u \in W(k)[u, v]/(uv - p)$. -/
def nygaardGenU : NygaardWittAlg p k :=
  Ideal.Quotient.mk (nygaardRelIdeal p k) (MvPolynomial.X 0)

/-- Degree-$(-2)$ generator $v \in W(k)[u, v]/(uv - p)$. -/
def nygaardGenV : NygaardWittAlg p k :=
  Ideal.Quotient.mk (nygaardRelIdeal p k) (MvPolynomial.X 1)

/-- Unfolding lemma for `NygaardWitt.nygaardGenU`. -/
lemma nygaardGenU_def :
    nygaardGenU p k = Ideal.Quotient.mk (nygaardRelIdeal p k) (MvPolynomial.X 0) := by rfl

/-- Unfolding lemma for `NygaardWitt.nygaardGenV`. -/
lemma nygaardGenV_def :
    nygaardGenV p k = Ideal.Quotient.mk (nygaardRelIdeal p k) (MvPolynomial.X 1) := by rfl

/-- Defining relation $u \cdot v = p$ in `NygaardWittAlg p k`. -/
@[simp, grind =]
lemma nygaardGenU_mul_nygaardGenV :
    nygaardGenU p k * nygaardGenV p k = (p : NygaardWittAlg p k) := by
  rw [nygaardGenU, nygaardGenV, ← map_mul, ← sub_eq_zero]
  have hp : (p : NygaardWittAlg p k) =
      Ideal.Quotient.mk (nygaardRelIdeal p k) (MvPolynomial.C (p : WittVector p k)) := by simp
  rw [hp, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Equal powers of $u$ and $v$ multiply to $p^b$ in `NygaardWittAlg p k`. -/
lemma nygaardGenU_pow_mul_nygaardGenV_pow (b : ℕ) :
    nygaardGenU p k ^ b * nygaardGenV p k ^ b = (p : NygaardWittAlg p k) ^ b := by
  rw [← mul_pow, nygaardGenU_mul_nygaardGenV]

/-- Canonical $W(k)$-algebra homomorphism $\mathrm{can}_p : W(k)[u, v]/(uv - p) \to
W(k)[\sigma, \sigma^{-1}]$ sending $u \mapsto p\sigma$ and $v \mapsto \sigma^{-1}$. -/
def nygaardCanonicalAlgHom :
    NygaardWittAlg p k →ₐ[WittVector p k] LaurentPolynomial (WittVector p k) :=
  Ideal.Quotient.liftₐ (nygaardRelIdeal p k)
    (MvPolynomial.aeval ![(p : WittVector p k) • LaurentPolynomial.T 1,
      LaurentPolynomial.T (-1)]) fun _ hf ↦ by
      rcases (mem_nygaardRelIdeal_iff p k _).mp hf with ⟨_, rfl⟩
      simp [Algebra.smul_def]

/-- The canonical map sends the generator $u$ to $p \cdot T^1$. -/
@[simp, grind =]
lemma nygaardCanonicalAlgHom_nygaardGenU :
    nygaardCanonicalAlgHom p k (nygaardGenU p k) =
      (p : WittVector p k) • LaurentPolynomial.T 1 := by
  change MvPolynomial.aeval ![(p : WittVector p k) • LaurentPolynomial.T 1,
    LaurentPolynomial.T (-1)] (MvPolynomial.X 0) = _
  simp

/-- The canonical map sends the generator $v$ to $T^{-1}$. -/
@[simp, grind =]
lemma nygaardCanonicalAlgHom_nygaardGenV :
    nygaardCanonicalAlgHom p k (nygaardGenV p k) = LaurentPolynomial.T (-1) := by
  change MvPolynomial.aeval ![(p : WittVector p k) • LaurentPolynomial.T 1,
    LaurentPolynomial.T (-1)] (MvPolynomial.X 1) = _
  simp

/-- Cyclotomic Frobenius ring homomorphism $\varphi_p^{h\mathbb{T}} : W(k)[u, v]/(uv - p) \to
W(k)[\sigma, \sigma^{-1}]$, $\phi_W$-semilinear over $W(k)$ and sending $u \mapsto \sigma$ and
$v \mapsto p\sigma^{-1}$. -/
def nygaardFrobeniusRingHom :
    NygaardWittAlg p k →+* LaurentPolynomial (WittVector p k) :=
  Ideal.Quotient.lift (nygaardRelIdeal p k)
    (MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp WittVector.frobenius)
      ![LaurentPolynomial.T 1, (p : WittVector p k) • LaurentPolynomial.T (-1)]) fun _ hf ↦ by
      rcases (mem_nygaardRelIdeal_iff p k _).mp hf with ⟨_, rfl⟩
      simp [Algebra.smul_def]

/-- On scalars from $W(k)$, `nygaardFrobeniusRingHom p k` acts as the Witt Frobenius. -/
@[simp, grind =]
lemma nygaardFrobeniusRingHom_algebraMap (c : WittVector p k) :
    nygaardFrobeniusRingHom p k (algebraMap (WittVector p k) (NygaardWittAlg p k) c) =
      LaurentPolynomial.C (WittVector.frobenius c) := by
  rw [IsScalarTower.algebraMap_apply (WittVector p k) (MvPolynomial (Fin 2) (WittVector p k)),
    MvPolynomial.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
  simp [nygaardFrobeniusRingHom]

/-- `nygaardFrobeniusRingHom p k` is semilinear over $W(k)$ with respect to
`WittVector.frobenius`. -/
@[simp, grind =]
lemma nygaardFrobeniusRingHom_smul (c : WittVector p k) (x : NygaardWittAlg p k) :
    nygaardFrobeniusRingHom p k (c • x) =
      WittVector.frobenius c • nygaardFrobeniusRingHom p k x := by
  rw [Algebra.smul_def, map_mul, nygaardFrobeniusRingHom_algebraMap, Algebra.smul_def,
    LaurentPolynomial.C_eq_algebraMap]

/-- The cyclotomic Frobenius sends the generator $u$ to $T^1$. -/
@[simp, grind =]
lemma nygaardFrobeniusRingHom_nygaardGenU :
    nygaardFrobeniusRingHom p k (nygaardGenU p k) = LaurentPolynomial.T 1 := by
  simp [nygaardFrobeniusRingHom, nygaardGenU]

/-- The cyclotomic Frobenius sends the generator $v$ to $p \cdot T^{-1}$. -/
@[simp, grind =]
lemma nygaardFrobeniusRingHom_nygaardGenV :
    nygaardFrobeniusRingHom p k (nygaardGenV p k) =
      (p : WittVector p k) • LaurentPolynomial.T (-1) := by
  simp [nygaardFrobeniusRingHom, nygaardGenV]

/-- Degree-$n$ graded $W(k)$-submodule of $W(k)[u, v]/(uv - p)$ ($|u| = 2$, $|v| = -2$),
spanned by all monomials $u^a v^b$ with $2a - 2b = n$. -/
def nygaardGradedSubmodule (n : ℤ) : Submodule (WittVector p k) (NygaardWittAlg p k) :=
  Submodule.span (WittVector p k)
    {x : NygaardWittAlg p k | ∃ a b : ℕ, n = 2 * (a : ℤ) - 2 * (b : ℤ) ∧
      x = nygaardGenU p k ^ a * nygaardGenV p k ^ b}

/-- Unfolding lemma for `NygaardWitt.nygaardGradedSubmodule`. -/
lemma nygaardGradedSubmodule_def (n : ℤ) :
    nygaardGradedSubmodule p k n =
      Submodule.span (WittVector p k)
        {x : NygaardWittAlg p k | ∃ a b : ℕ, n = 2 * (a : ℤ) - 2 * (b : ℤ) ∧
          x = nygaardGenU p k ^ a * nygaardGenV p k ^ b} := by rfl

/-- `nygaardGradedSubmodule p k` vanishes in every odd degree `2 * j + 1`. -/
@[simp, grind =]
lemma nygaardGradedSubmodule_eq_bot_of_odd (j : ℤ) :
    nygaardGradedSubmodule p k (2 * j + 1) = ⊥ := by
  rw [nygaardGradedSubmodule, Submodule.span_eq_bot]
  rintro x ⟨a, b, hab, -⟩; omega

/-- Canonical basis generator of $(W(k)[u, v]/(uv - p))_{2m}$: $u^m$ for $m \ge 0$ and $v^{-m}$
for $m < 0$. -/
def nygaardEvenGen (m : ℤ) : NygaardWittAlg p k :=
  if 0 ≤ m then nygaardGenU p k ^ m.toNat else nygaardGenV p k ^ (-m).toNat

/-- Unfolding lemma for `NygaardWitt.nygaardEvenGen`. -/
lemma nygaardEvenGen_def (m : ℤ) :
    nygaardEvenGen p k m =
      if 0 ≤ m then nygaardGenU p k ^ m.toNat else nygaardGenV p k ^ (-m).toNat := by rfl

/-- The degree-$0$ even Nygaard--Witt generator `nygaardEvenGen p k 0` equals `1`. -/
@[simp, grind =]
lemma nygaardEvenGen_zero : nygaardEvenGen p k 0 = 1 := by simp [nygaardEvenGen]

/-- Action of `nygaardFrobeniusRingHom p k` on `nygaardEvenGen p k m`: $T^m$ for $m \ge 0$ and
$p^{-m} \cdot T^m$ for $m < 0$. -/
@[simp, grind =]
lemma nygaardFrobeniusRingHom_nygaardEvenGen (m : ℤ) :
    nygaardFrobeniusRingHom p k (nygaardEvenGen p k m) =
      if 0 ≤ m then LaurentPolynomial.T m
      else (p : WittVector p k) ^ (-m).toNat • LaurentPolynomial.T m := by
  by_cases hm : 0 ≤ m
  · have hmZ : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
    simp only [nygaardEvenGen, hm, ↓reduceIte, map_pow, nygaardFrobeniusRingHom_nygaardGenU,
      LaurentPolynomial.T_pow, mul_one, hmZ]
  · have hmZ : ((-m).toNat : ℤ) * (-1) = m := by omega
    simp only [nygaardEvenGen, hm, ↓reduceIte, map_pow, nygaardFrobeniusRingHom_nygaardGenV,
      smul_pow, LaurentPolynomial.T_pow, hmZ]

/-- Action of `nygaardCanonicalAlgHom p k` on `nygaardEvenGen p k m`: $p^m \cdot T^m$ for
$m \ge 0$ and $T^m$ for $m < 0$. -/
@[simp, grind =]
lemma nygaardCanonicalAlgHom_nygaardEvenGen (m : ℤ) :
    nygaardCanonicalAlgHom p k (nygaardEvenGen p k m) =
      if 0 ≤ m then (p : WittVector p k) ^ m.toNat • LaurentPolynomial.T m
      else LaurentPolynomial.T m := by
  by_cases hm : 0 ≤ m
  · have hmZ : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
    simp only [nygaardEvenGen, hm, ↓reduceIte, map_pow, nygaardCanonicalAlgHom_nygaardGenU,
      smul_pow, LaurentPolynomial.T_pow, mul_one, hmZ]
  · have hmZ : ((-m).toNat : ℤ) * (-1) = m := by omega
    simp only [nygaardEvenGen, hm, ↓reduceIte, map_pow, nygaardCanonicalAlgHom_nygaardGenV,
      LaurentPolynomial.T_pow, hmZ]

/-- Every even piece `nygaardGradedSubmodule p k (2 * m)` is spanned by `nygaardEvenGen p k m`. -/
lemma nygaardGradedSubmodule_two_mul (m : ℤ) :
    nygaardGradedSubmodule p k (2 * m) =
      Submodule.span (WittVector p k) {nygaardEvenGen p k m} := by
  have hsmul (r : ℕ) (y : NygaardWittAlg p k) :
      (p : NygaardWittAlg p k) ^ r * y = ((p : WittVector p k) ^ r) • y := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  apply le_antisymm
  · rw [nygaardGradedSubmodule, Submodule.span_le]
    rintro x ⟨a, b, hab, rfl⟩
    by_cases hm : 0 ≤ m
    · obtain rfl : a = b + m.toNat := by omega
      rw [pow_add, mul_right_comm, nygaardGenU_pow_mul_nygaardGenV_pow, nygaardEvenGen,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h, hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · obtain rfl : b = a + (-m).toNat := by omega
      rw [pow_add, ← mul_assoc, nygaardGenU_pow_mul_nygaardGenV_pow, nygaardEvenGen,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm, hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    apply Submodule.subset_span
    by_cases hm : 0 ≤ m
    · exact ⟨m.toNat, 0, by omega, by simp [nygaardEvenGen, hm]⟩
    · exact ⟨0, (-m).toNat, by omega, by simp [nygaardEvenGen, hm]⟩

/-- Graded-monoid structure on `nygaardGradedSubmodule p k` inside $W(k)[u, v]/(uv - p)$. -/
instance instGradedMonoidNygaardGradedSubmodule :
    SetLike.GradedMonoid (nygaardGradedSubmodule p k) where
  one_mem := by
    rw [show (0 : ℤ) = 2 * 0 by omega, nygaardGradedSubmodule_two_mul]
    exact Submodule.subset_span (by simp)
  mul_mem i j _ _ hx hy := by
    have hmul : nygaardGradedSubmodule p k i * nygaardGradedSubmodule p k j ≤
        nygaardGradedSubmodule p k (i + j) := by
      rw [nygaardGradedSubmodule, nygaardGradedSubmodule, nygaardGradedSubmodule,
        Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨a₁, b₁, rfl, rfl⟩, _, ⟨a₂, b₂, rfl, rfl⟩, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by omega, by ring⟩
    exact hmul (Submodule.mul_mem_mul hx hy)

private lemma coeff_nygaardFrobenius_of_mem_ne {j m : ℤ} (hjm : j ≠ 2 * m)
    {x : NygaardWittAlg p k} (hx : x ∈ nygaardGradedSubmodule p k j) :
    (nygaardFrobeniusRingHom p k x).coeff m = 0 := by
  rcases Int.even_or_odd' j with ⟨m', rfl | rfl⟩
  · rw [nygaardGradedSubmodule_two_mul, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    by_cases hm' : 0 ≤ m' <;>
    · simp only [nygaardFrobeniusRingHom_smul, nygaardFrobeniusRingHom_nygaardEvenGen, hm',
        ↓reduceIte, smul_smul]
      exact coeff_smul_T_of_ne _ (by omega)
  · rw [nygaardGradedSubmodule_eq_bot_of_odd, Submodule.mem_bot] at hx
    rw [hx, map_zero]; rfl

private lemma coeff_nygaardCanonical_of_mem_ne {j m : ℤ} (hjm : j ≠ 2 * m)
    {x : NygaardWittAlg p k} (hx : x ∈ nygaardGradedSubmodule p k j) :
    (nygaardCanonicalAlgHom p k x).coeff m = 0 := by
  rcases Int.even_or_odd' j with ⟨m', rfl | rfl⟩
  · rw [nygaardGradedSubmodule_two_mul, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    by_cases hm' : 0 ≤ m' <;>
    · simp only [map_smul, nygaardCanonicalAlgHom_nygaardEvenGen, hm', ↓reduceIte, smul_smul]
      exact coeff_smul_T_of_ne _ (by omega)
  · rw [nygaardGradedSubmodule_eq_bot_of_odd, Submodule.mem_bot] at hx
    rw [hx, map_zero]; rfl

section PerfectRing

variable [CharP k p] [PerfectRing k p]

/-- Canonical $W(k)$-linear isomorphism $W(k) \simeq_{W(k)} (W(k)[u, v]/(uv - p))_{2m}$ for a
perfect $\mathbb{F}_p$-algebra $k$, sending $c \mapsto c \cdot u^m$ ($m \ge 0$) or
$c \mapsto c \cdot v^{-m}$ ($m < 0$). -/
def nygaardEvenLinearEquiv (m : ℤ) :
    WittVector p k ≃ₗ[WittVector p k] nygaardGradedSubmodule p k (2 * m) where
  toFun c := ⟨c • nygaardEvenGen p k m, by
    rw [nygaardGradedSubmodule_two_mul]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' r a := Subtype.ext (mul_smul r a _)
  invFun x :=
    if 0 ≤ m then
      (WittVector.frobeniusEquiv p k).symm ((nygaardFrobeniusRingHom p k x.1).coeff m)
    else (nygaardCanonicalAlgHom p k x.1).coeff m
  left_inv c := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, nygaardFrobeniusRingHom_smul,
        nygaardFrobeniusRingHom_nygaardEvenGen, coeff_smul_T]
      exact (WittVector.frobeniusEquiv p k).symm_apply_apply c
    · simp only [hm, ↓reduceIte, map_smul, nygaardCanonicalAlgHom_nygaardEvenGen, coeff_smul_T]
  right_inv := fun ⟨x, hx⟩ ↦ by
    rw [nygaardGradedSubmodule_two_mul, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    ext1
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, nygaardFrobeniusRingHom_smul,
        nygaardFrobeniusRingHom_nygaardEvenGen, coeff_smul_T]
      rw [show (WittVector.frobeniusEquiv p k).symm (WittVector.frobenius c) = c from
        (WittVector.frobeniusEquiv p k).symm_apply_apply c]
    · simp only [hm, ↓reduceIte, map_smul, nygaardCanonicalAlgHom_nygaardEvenGen, coeff_smul_T]

/-- Coercion of `nygaardEvenLinearEquiv p k m c` to `NygaardWittAlg p k` is
`c • nygaardEvenGen p k m`. -/
@[simp, grind =]
lemma nygaardEvenLinearEquiv_apply_coe (m : ℤ) (c : WittVector p k) :
    (nygaardEvenLinearEquiv p k m c : NygaardWittAlg p k) = c • nygaardEvenGen p k m := by rfl

/-- The inverse of `nygaardEvenLinearEquiv p k m` extracts the degree-`m` coefficient via
`nygaardFrobeniusRingHom` (inverted by Witt Frobenius) for `0 ≤ m` and via
`nygaardCanonicalAlgHom` for `m < 0`. -/
@[simp, grind =]
lemma nygaardEvenLinearEquiv_symm_apply (m : ℤ) (x : nygaardGradedSubmodule p k (2 * m)) :
    (nygaardEvenLinearEquiv p k m).symm x =
      if 0 ≤ m then
        (WittVector.frobeniusEquiv p k).symm ((nygaardFrobeniusRingHom p k x.1).coeff m)
      else (nygaardCanonicalAlgHom p k x.1).coeff m := by rfl

/-- Additive projection $W(k)[u, v]/(uv - p) \to_+ (W(k)[u, v]/(uv - p))_i$ onto the $i$-th
Nygaard--Witt graded piece for a perfect $\mathbb{F}_p$-algebra $k$. -/
def nygaardGradedProj (i : ℤ) : NygaardWittAlg p k →+ nygaardGradedSubmodule p k i :=
  mkGradedProj (nygaardGradedSubmodule p k) (fun j ↦ j % 2 = 0)
    (fun j x ↦ if 0 ≤ j / 2 then
      (WittVector.frobeniusEquiv p k).symm ((nygaardFrobeniusRingHom p k x).coeff (j / 2))
    else (nygaardCanonicalAlgHom p k x).coeff (j / 2))
    (fun j ↦ by split_ifs <;> simp)
    (fun j x y ↦ by split_ifs <;> simp [map_add])
    (fun j ↦ nygaardEvenGen p k (j / 2))
    (fun j hj ↦ by
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, j = 2 * m := ⟨j / 2, by omega⟩
      rw [show (2 * m) / 2 = m by omega, nygaardGradedSubmodule_two_mul]
      exact Submodule.subset_span rfl) i

/-- Coercion of `nygaardGradedProj p k i x` to `NygaardWittAlg p k`, projecting onto degree `i`
when `i` is even and vanishing when `i` is odd. -/
@[simp, grind =]
lemma nygaardGradedProj_apply_coe (i : ℤ) (x : NygaardWittAlg p k) :
    (nygaardGradedProj p k i x : NygaardWittAlg p k) =
      if i % 2 = 0 then
        (if 0 ≤ i / 2 then
          (WittVector.frobeniusEquiv p k).symm ((nygaardFrobeniusRingHom p k x).coeff (i / 2))
        else
          (nygaardCanonicalAlgHom p k x).coeff (i / 2)) • nygaardEvenGen p k (i / 2)
      else 0 := by
  dsimp [nygaardGradedProj, mkGradedProj]
  split_ifs <;> rfl

/-- Internal direct-sum decomposition
$W(k)[u, v]/(uv - p) \cong \bigoplus_{n \in \mathbb{Z}} (W(k)[u, v]/(uv - p))_n$ for a perfect
$\mathbb{F}_p$-algebra $k$. -/
theorem isInternal_nygaardGradedSubmodule : DirectSum.IsInternal (nygaardGradedSubmodule p k) := by
  refine isInternal_of_even_proj (nygaardGradedSubmodule p k) (nygaardGradedProj p k)
    (nygaardGradedSubmodule_eq_bot_of_odd p k) (fun _ _ ↦ by simp)
    (fun m ⟨x, hx⟩ ↦ ?_) (fun {m j} hjm ⟨x, hx⟩ ↦ ?_) ?_
  · simp only [nygaardGradedProj_apply_coe, show (2 * m) % 2 = 0 by omega, ↓reduceIte,
      show (2 * m) / 2 = m by omega]
    exact congrArg Subtype.val ((nygaardEvenLinearEquiv p k m).apply_symm_apply ⟨x, hx⟩)
  · simp only [nygaardGradedProj_apply_coe, show (2 * m) % 2 = 0 by omega, ↓reduceIte,
      show (2 * m) / 2 = m by omega]
    by_cases hm0 : 0 ≤ m
    · simp only [hm0, ↓reduceIte, coeff_nygaardFrobenius_of_mem_ne p k hjm hx, map_zero, zero_smul]
    · simp only [hm0, ↓reduceIte, coeff_nygaardCanonical_of_mem_ne p k hjm hx, zero_smul]
  · rw [eq_top_iff]
    rintro q -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine MvPolynomial.induction_on
      (motive := fun r ↦
        Ideal.Quotient.mk (nygaardRelIdeal p k) r ∈ ⨆ n : ℤ, nygaardGradedSubmodule p k n)
      f (fun a ↦ ?_) (fun _ _ hp hq ↦ by rw [map_add]; exact add_mem hp hq)
      fun g idx hg ↦ ?_
    · have ha : Ideal.Quotient.mk (nygaardRelIdeal p k) (MvPolynomial.C a) =
          algebraMap (WittVector p k) (NygaardWittAlg p k) a := by
        rw [IsScalarTower.algebraMap_apply (WittVector p k)
          (MvPolynomial (Fin 2) (WittVector p k)), MvPolynomial.algebraMap_eq,
          Ideal.Quotient.algebraMap_eq]
      rw [ha]
      exact Submodule.mem_iSup_of_mem 0
        (SetLike.algebraMap_mem_graded (nygaardGradedSubmodule p k) a)
    · rw [map_mul]
      refine mul_mem_iSup_of_gradedMonoid (nygaardGradedSubmodule p k) hg ?_
      fin_cases idx
      · exact Submodule.mem_iSup_of_mem 2
          (Submodule.subset_span ⟨1, 0, by omega, by simp [nygaardGenU]⟩)
      · exact Submodule.mem_iSup_of_mem (-2)
          (Submodule.subset_span ⟨0, 1, by omega, by simp [nygaardGenV]⟩)

end PerfectRing

end NygaardWittAlgebra

/-- Non-triviality of every even Nygaard--Witt graded piece
$(W(\mathbb{F}_p)[u, v]/(uv - p))_{2m}$. -/
scoped instance instNontrivialNygaardEvenZMod (p : ℕ) [Fact p.Prime] (m : ℤ) :
    Nontrivial (nygaardGradedSubmodule p (ZMod p) (2 * m)) := by
  have : Nontrivial (WittVector p (ZMod p)) := (WittVector.equiv p).toEquiv.nontrivial
  exact (nygaardEvenLinearEquiv p (ZMod p) m).symm.toEquiv.nontrivial

/-- Non-triviality of the Nygaard--Witt algebra $W(\mathbb{F}_p)[u, v]/(uv - p)$. -/
theorem nontrivial_nygaardWittAlg_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (NygaardWittAlg p (ZMod p)) := by
  obtain ⟨x, y, hne⟩ := exists_pair_ne (nygaardGradedSubmodule p (ZMod p) (2 * 0))
  exact ⟨x.1, y.1, fun h ↦ hne (Subtype.ext h)⟩

/-! ### Periodic Graded Laurent Ring $W(k)[\sigma^{\pm 1}]$ ($|\sigma| = 2$) -/

section PeriodicLaurent

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]

/-- Degree-$n$ graded $W(k)$-submodule of $W(k)[\sigma, \sigma^{-1}]$ ($|\sigma| = 2$), spanned by
$\sigma^m$ when $n = 2m$ ($m \in \mathbb{Z}$) and equal to $\bot$ when $n$ is odd. -/
def periodicGradedSubmodule (n : ℤ) :
    Submodule (WittVector p k) (LaurentPolynomial (WittVector p k)) :=
  Submodule.span (WittVector p k)
    {x : LaurentPolynomial (WittVector p k) | ∃ m : ℤ, n = 2 * m ∧ x = LaurentPolynomial.T m}

/-- Unfolding lemma for `NygaardWitt.periodicGradedSubmodule`. -/
lemma periodicGradedSubmodule_def (n : ℤ) :
    periodicGradedSubmodule p k n =
      Submodule.span (WittVector p k)
        {x : LaurentPolynomial (WittVector p k) | ∃ m : ℤ, n = 2 * m ∧ x = LaurentPolynomial.T m} :=
  by rfl

/-- Every even piece `periodicGradedSubmodule p k (2 * m)` is spanned by $T^m$. -/
lemma periodicGradedSubmodule_two_mul (m : ℤ) :
    periodicGradedSubmodule p k (2 * m) =
      Submodule.span (WittVector p k) {LaurentPolynomial.T m} := by
  apply congrArg (Submodule.span (WittVector p k))
  ext x
  refine ⟨fun ⟨m', hm, hx⟩ ↦ ?_, fun hx ↦ ⟨m, rfl, Set.mem_singleton_iff.mp hx⟩⟩
  obtain rfl : m' = m := by omega
  exact Set.mem_singleton_iff.mpr hx

/-- `periodicGradedSubmodule p k` vanishes in every odd degree `2 * j + 1`. -/
@[simp, grind =]
lemma periodicGradedSubmodule_eq_bot_of_odd (j : ℤ) :
    periodicGradedSubmodule p k (2 * j + 1) = ⊥ := by
  rw [periodicGradedSubmodule, Submodule.span_eq_bot]
  rintro x ⟨m, hm, -⟩; omega

/-- Graded-monoid structure on `periodicGradedSubmodule p k` inside
$W(k)[\sigma, \sigma^{-1}]$. -/
instance instGradedMonoidPeriodicGradedSubmodule :
    SetLike.GradedMonoid (periodicGradedSubmodule p k) where
  one_mem := by
    rw [show (0 : ℤ) = 2 * 0 by omega, periodicGradedSubmodule_two_mul]
    exact Submodule.subset_span (by simp)
  mul_mem i j _ _ hx hy := by
    have hmul : periodicGradedSubmodule p k i * periodicGradedSubmodule p k j ≤
        periodicGradedSubmodule p k (i + j) := by
      rw [periodicGradedSubmodule, periodicGradedSubmodule, periodicGradedSubmodule,
        Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨m₁, rfl, rfl⟩, _, ⟨m₂, rfl, rfl⟩, rfl⟩
      exact ⟨m₁ + m₂, by omega, (LaurentPolynomial.T_add m₁ m₂).symm⟩
    exact hmul (Submodule.mul_mem_mul hx hy)

/-- Canonical $W(k)$-linear isomorphism $W(k) \simeq_{W(k)} (W(k)[\sigma, \sigma^{-1}])_{2m}$
sending $c \mapsto c \cdot \sigma^m$ with inverse extracting the degree-$m$ Laurent coefficient. -/
def periodicEvenLinearEquiv (m : ℤ) :
    WittVector p k ≃ₗ[WittVector p k] periodicGradedSubmodule p k (2 * m) where
  toFun c := ⟨c • LaurentPolynomial.T m, by
    rw [periodicGradedSubmodule_two_mul]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' r a := Subtype.ext (mul_smul r a _)
  invFun x := x.1.coeff m
  left_inv c := coeff_smul_T c m
  right_inv := fun ⟨x, hx⟩ ↦ by
    rw [periodicGradedSubmodule_two_mul, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩; ext1; simp

/-- Coercion of `periodicEvenLinearEquiv p k m c` to `LaurentPolynomial (WittVector p k)` is
`c • LaurentPolynomial.T m`. -/
@[simp, grind =]
lemma periodicEvenLinearEquiv_apply_coe (m : ℤ) (c : WittVector p k) :
    (periodicEvenLinearEquiv p k m c : LaurentPolynomial (WittVector p k)) =
      c • LaurentPolynomial.T m := by rfl

/-- The inverse of `periodicEvenLinearEquiv p k m` extracts the degree-`m` Laurent coefficient. -/
@[simp, grind =]
lemma periodicEvenLinearEquiv_symm_apply (m : ℤ) (x : periodicGradedSubmodule p k (2 * m)) :
    (periodicEvenLinearEquiv p k m).symm x = x.1.coeff m := by rfl

/-- Additive projection $W(k)[\sigma, \sigma^{-1}] \to_+ (W(k)[\sigma, \sigma^{-1}])_i$ onto the
$i$-th periodic graded piece. -/
def periodicGradedProj (i : ℤ) :
    LaurentPolynomial (WittVector p k) →+ periodicGradedSubmodule p k i :=
  mkGradedProj (periodicGradedSubmodule p k) (fun j ↦ j % 2 = 0)
    (fun j f ↦ f.coeff (j / 2)) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun j ↦ LaurentPolynomial.T (j / 2))
    (fun j hj ↦ Submodule.subset_span ⟨j / 2, by omega, rfl⟩) i

/-- Coercion of `periodicGradedProj p k i f` to `LaurentPolynomial (WittVector p k)`, extracting
the degree-`(i / 2)` term when `i` is even and vanishing when `i` is odd. -/
@[simp, grind =]
lemma periodicGradedProj_apply_coe (i : ℤ) (f : LaurentPolynomial (WittVector p k)) :
    (periodicGradedProj p k i f : LaurentPolynomial (WittVector p k)) =
      if i % 2 = 0 then f.coeff (i / 2) • LaurentPolynomial.T (i / 2) else 0 := by
  dsimp [periodicGradedProj, mkGradedProj]
  split_ifs <;> rfl

/-- Internal direct-sum decomposition
$W(k)[\sigma, \sigma^{-1}] \cong \bigoplus_{n \in \mathbb{Z}} (W(k)[\sigma, \sigma^{-1}])_n$. -/
theorem isInternal_periodicGradedSubmodule :
    DirectSum.IsInternal (periodicGradedSubmodule p k) := by
  refine isInternal_of_even_proj (periodicGradedSubmodule p k) (periodicGradedProj p k)
    (periodicGradedSubmodule_eq_bot_of_odd p k) (fun _ _ ↦ by simp)
    (fun m ⟨f, hf⟩ ↦ ?_) (fun {m j} hjm ⟨f, hf⟩ ↦ ?_) ?_
  · simp only [periodicGradedProj_apply_coe, show (2 * m) % 2 = 0 by omega, ↓reduceIte,
      show (2 * m) / 2 = m by omega]
    exact congrArg Subtype.val ((periodicEvenLinearEquiv p k m).apply_symm_apply ⟨f, hf⟩)
  · have hcoeff : f.coeff m = 0 := by
      rcases Int.even_or_odd' j with ⟨m', rfl | rfl⟩
      · rw [periodicGradedSubmodule_two_mul, Submodule.mem_span_singleton] at hf
        rcases hf with ⟨c, rfl⟩
        exact coeff_smul_T_of_ne c (by omega)
      · rw [periodicGradedSubmodule_eq_bot_of_odd, Submodule.mem_bot] at hf
        subst hf; rfl
    simp [show (2 * m) % 2 = 0 by omega, show (2 * m) / 2 = m by omega, hcoeff]
  · rw [eq_top_iff]
    rintro f -
    refine LaurentPolynomial.induction_on f
      (fun a ↦ ?_) (fun hp hq ↦ add_mem hp hq)
      (fun n a hn ↦ ?_) (fun n a hn ↦ ?_)
    · rw [LaurentPolynomial.C_eq_algebraMap]
      exact Submodule.mem_iSup_of_mem 0
        (SetLike.algebraMap_mem_graded (periodicGradedSubmodule p k) a)
    · rw [LaurentPolynomial.T_add, ← mul_assoc]
      exact mul_mem_iSup_of_gradedMonoid (periodicGradedSubmodule p k) hn
        (Submodule.mem_iSup_of_mem 2 (Submodule.subset_span ⟨1, rfl, rfl⟩))
    · rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc]
      exact mul_mem_iSup_of_gradedMonoid (periodicGradedSubmodule p k) hn
        (Submodule.mem_iSup_of_mem (-2) (Submodule.subset_span ⟨-1, rfl, rfl⟩))

end PeriodicLaurent

/-- Non-triviality of every even periodic graded piece
$(W(\mathbb{F}_p)[\sigma, \sigma^{-1}])_{2m}$. -/
scoped instance instNontrivialPeriodicEvenZMod (p : ℕ) [Fact p.Prime] (m : ℤ) :
    Nontrivial (periodicGradedSubmodule p (ZMod p) (2 * m)) := by
  have : Nontrivial (WittVector p (ZMod p)) := (WittVector.equiv p).toEquiv.nontrivial
  exact (periodicEvenLinearEquiv p (ZMod p) m).symm.toEquiv.nontrivial

/-! ### Exact $\mathbb{F}_p$-Computation of $\varphi - \mathrm{can}$ -/

section ZModDifferenceOperator

variable (p : ℕ) [Fact p.Prime]

/-- For every prime $p$ and integer $m \ge 1$, $1 - p^m$ is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_one_sub_pow_padicInt {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (1 - (p : ℤ_[p]) ^ m) := by
  by_contra hnu
  rw [PadicInt.not_isUnit_iff] at hnu
  have hp : ‖(p : ℤ_[p]) ^ m‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_pow_self (p : ℤ_[p]) (by omega))
  have h1 := PadicInt.norm_lt_one_add hnu hp
  simp at h1

/-- For every prime $p$ and integer $r \ge 1$, $p^r - 1$ is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_pow_sub_one_padicInt {r : ℕ} (hr : 1 ≤ r) :
    IsUnit ((p : ℤ_[p]) ^ r - 1) := by
  rw [show (p : ℤ_[p]) ^ r - 1 = -(1 - (p : ℤ_[p]) ^ r) by ring]
  exact (isUnit_one_sub_pow_padicInt p hr).neg

/-- Explicit Laurent formula for $(\varphi_p^{h\mathbb{T}} - \mathrm{can}_p)$ on even-degree
Nygaard--Witt generators over $k = \mathbb{F}_p$. -/
theorem frobenius_sub_canonical_nygaardEvenGen_zmod (m : ℤ) (c : WittVector p (ZMod p)) :
    nygaardFrobeniusRingHom p (ZMod p) (c • nygaardEvenGen p (ZMod p) m) -
      nygaardCanonicalAlgHom p (ZMod p) (c • nygaardEvenGen p (ZMod p) m) =
      (if 0 ≤ m then (1 - (p : WittVector p (ZMod p)) ^ m.toNat) * c
        else ((p : WittVector p (ZMod p)) ^ (-m).toNat - 1) * c) • LaurentPolynomial.T m := by
  by_cases hm : 0 ≤ m <;>
  · simp only [nygaardFrobeniusRingHom_smul, WittVector.frobenius_zmodp, map_smul,
      nygaardFrobeniusRingHom_nygaardEvenGen, nygaardCanonicalAlgHom_nygaardEvenGen, hm,
      ↓reduceIte, smul_smul, ← sub_smul]
    congr 1; ring

/-- For every prime $p$ and non-zero integer $m \ne 0$, the multiplier of
$\varphi_p^{h\mathbb{T}} - \mathrm{can}_p$ in even degree $2m$ over $\mathbb{F}_p$ is a unit in
$W(\mathbb{F}_p) \cong \mathbb{Z}_p$. -/
theorem isUnit_wittVector_factor_zmod {m : ℤ} (hm : m ≠ 0) :
    IsUnit (if 0 ≤ m then (1 - (p : WittVector p (ZMod p)) ^ m.toNat)
      else ((p : WittVector p (ZMod p)) ^ (-m).toNat - 1)) := by
  by_cases h0 : 0 ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    simpa [map_sub, map_pow, map_natCast] using
      (WittVector.equiv p).symm.toRingHom.isUnit_map (isUnit_one_sub_pow_padicInt p (by omega))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    simpa [map_sub, map_pow, map_natCast] using
      (WittVector.equiv p).symm.toRingHom.isUnit_map (isUnit_pow_sub_one_padicInt p (by omega))

/-- Over $k = \mathbb{F}_p$, $\varphi_p^{h\mathbb{T}} - \mathrm{can}_p$ preserves every graded
degree $n \in \mathbb{Z}$. -/
lemma nygaardFrobenius_sub_canonical_mem_periodic (n : ℤ) {x : NygaardWittAlg p (ZMod p)}
    (hx : x ∈ nygaardGradedSubmodule p (ZMod p) n) :
    nygaardFrobeniusRingHom p (ZMod p) x - nygaardCanonicalAlgHom p (ZMod p) x ∈
      periodicGradedSubmodule p (ZMod p) n := by
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [nygaardGradedSubmodule_two_mul, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [frobenius_sub_canonical_nygaardEvenGen_zmod, periodicGradedSubmodule_two_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [nygaardGradedSubmodule_eq_bot_of_odd, Submodule.mem_bot] at hx
    subst hx; simp

/-- Degree-$n$ difference operator $(\varphi_p^{h\mathbb{T}} - \mathrm{can}_p)_n$ from
$(W(\mathbb{F}_p)[u, v]/(uv - p))_n$ to $(W(\mathbb{F}_p)[\sigma^{\pm 1}])_n$, whose kernel and
cokernel compute $\mathrm{TC}_*(\mathbb{F}_p)$. -/
def nygaardDiffHomZMod (n : ℤ) :
    nygaardGradedSubmodule p (ZMod p) n →ₗ[WittVector p (ZMod p)]
      periodicGradedSubmodule p (ZMod p) n where
  toFun x := ⟨nygaardFrobeniusRingHom p (ZMod p) x.1 - nygaardCanonicalAlgHom p (ZMod p) x.1,
    nygaardFrobenius_sub_canonical_mem_periodic p n x.2⟩
  map_add' x y := Subtype.ext (by simp only [Submodule.coe_add, map_add]; ring)
  map_smul' c x := Subtype.ext (by
    simp only [SetLike.val_smul, nygaardFrobeniusRingHom_smul, WittVector.frobenius_zmodp,
      map_smul, RingHom.id_apply, smul_sub])

/-- Coercion of `nygaardDiffHomZMod p n x` to `LaurentPolynomial (WittVector p (ZMod p))` is
$\varphi(x) - \mathrm{can}(x)$. -/
@[simp, grind =]
lemma nygaardDiffHomZMod_apply_coe (n : ℤ) (x : nygaardGradedSubmodule p (ZMod p) n) :
    (nygaardDiffHomZMod p n x : LaurentPolynomial (WittVector p (ZMod p))) =
      nygaardFrobeniusRingHom p (ZMod p) x.1 - nygaardCanonicalAlgHom p (ZMod p) x.1 := by rfl

/-- Evaluation of `nygaardDiffHomZMod p (2 * m)` in the canonical rank-$1$ even bases. -/
lemma nygaardDiffHomZMod_two_mul_apply_evenLinearEquiv (m : ℤ) (c : WittVector p (ZMod p)) :
    nygaardDiffHomZMod p (2 * m) (nygaardEvenLinearEquiv p (ZMod p) m c) =
      periodicEvenLinearEquiv p (ZMod p) m
        ((if 0 ≤ m then 1 - (p : WittVector p (ZMod p)) ^ m.toNat
          else (p : WittVector p (ZMod p)) ^ (-m).toNat - 1) * c) := by
  ext1
  rw [nygaardDiffHomZMod_apply_coe, nygaardEvenLinearEquiv_apply_coe,
    periodicEvenLinearEquiv_apply_coe, frobenius_sub_canonical_nygaardEvenGen_zmod]
  split_ifs <;> rfl

/-- In degree $0$, $\varphi_p^{h\mathbb{T}} - \mathrm{can}_p$ vanishes identically. -/
@[simp, grind =]
theorem nygaardDiffHomZMod_zero : nygaardDiffHomZMod p 0 = 0 := by
  ext1 ⟨x, hx⟩
  have hx' : x ∈ nygaardGradedSubmodule p (ZMod p) (2 * 0) := by simpa using hx
  rw [nygaardGradedSubmodule_two_mul, Submodule.mem_span_singleton] at hx'
  rcases hx' with ⟨c, rfl⟩
  ext1; simp

/-- In every odd degree $2j + 1$, `nygaardDiffHomZMod p (2 * j + 1)` vanishes identically. -/
@[simp, grind =]
theorem nygaardDiffHomZMod_odd (j : ℤ) : nygaardDiffHomZMod p (2 * j + 1) = 0 := by
  ext1 ⟨x, hx⟩
  rw [nygaardGradedSubmodule_eq_bot_of_odd, Submodule.mem_bot] at hx
  ext1; simp [hx]

/-- In every nonzero even degree $2m \ne 0$, `nygaardDiffHomZMod p (2 * m)` is bijective. -/
theorem bijective_nygaardDiffHomZMod_two_mul {m : ℤ} (hm : m ≠ 0) :
    Function.Bijective (nygaardDiffHomZMod p (2 * m)) := by
  obtain ⟨u, hu⟩ := isUnit_wittVector_factor_zmod p hm
  set eN := nygaardEvenLinearEquiv p (ZMod p) m
  set eP := periodicEvenLinearEquiv p (ZMod p) m
  have hcomp : ∀ c : WittVector p (ZMod p),
      nygaardDiffHomZMod p (2 * m) (eN c) = eP ((u : WittVector p (ZMod p)) * c) := fun c ↦ by
    simpa [hu] using nygaardDiffHomZMod_two_mul_apply_evenLinearEquiv p m c
  refine ⟨fun x y hxy ↦ eN.symm.injective (u.isUnit.mul_left_cancel (eP.injective ?_)),
    fun y ↦ ⟨eN ((u⁻¹ : (WittVector p (ZMod p))ˣ) * eP.symm y), by
      rw [hcomp, ← mul_assoc, Units.mul_inv, one_mul, eP.apply_symm_apply]⟩⟩
  rw [← hcomp, ← hcomp, eN.apply_symm_apply, eN.apply_symm_apply, hxy]

/-- For every nonzero integer degree $n \ne 0$, `nygaardDiffHomZMod p n` is bijective. -/
theorem bijective_nygaardDiffHomZMod_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    Function.Bijective (nygaardDiffHomZMod p n) := by
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact bijective_nygaardDiffHomZMod_two_mul p (by omega)
  · refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ _ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨0, ?_⟩⟩
    · rw [nygaardGradedSubmodule_eq_bot_of_odd, Submodule.mem_bot] at hx hy
      exact Subtype.ext (hx.trans hy.symm)
    · rw [periodicGradedSubmodule_eq_bot_of_odd, Submodule.mem_bot] at hy
      exact Subtype.ext (by simp [hy])

/-- `nygaardDiffHomZMod p n` is bijective if and only if $n \ne 0$. -/
theorem bijective_nygaardDiffHomZMod_iff (n : ℤ) :
    Function.Bijective (nygaardDiffHomZMod p n) ↔ n ≠ 0 := by
  refine ⟨fun hbij hn0 ↦ ?_, bijective_nygaardDiffHomZMod_of_ne_zero p⟩
  subst hn0
  obtain ⟨x, y, hne⟩ := exists_pair_ne (nygaardGradedSubmodule p (ZMod p) (2 * 0))
  exact hne (hbij.1 (by simp [nygaardDiffHomZMod_zero]))

/-- $W(\mathbb{F}_p)$-linear isomorphism `nygaardDiffHomZMod p n` in every nonzero degree
$n \ne 0$. -/
def nygaardDiffLinearEquivZMod {n : ℤ} (hn : n ≠ 0) :
    nygaardGradedSubmodule p (ZMod p) n ≃ₗ[WittVector p (ZMod p)]
      periodicGradedSubmodule p (ZMod p) n :=
  LinearEquiv.ofBijective (nygaardDiffHomZMod p n) (bijective_nygaardDiffHomZMod_of_ne_zero p hn)

/-- Evaluation of `nygaardDiffLinearEquivZMod p hn` agrees with `nygaardDiffHomZMod p n`. -/
@[simp, grind =]
lemma nygaardDiffLinearEquivZMod_apply {n : ℤ} (hn : n ≠ 0)
    (x : nygaardGradedSubmodule p (ZMod p) n) :
    nygaardDiffLinearEquivZMod p hn x = nygaardDiffHomZMod p n x := by rfl

/-- In degree $0$, the kernel of `nygaardDiffHomZMod p 0` is $\top$ ($\simeq \mathbb{Z}_p$). -/
theorem ker_nygaardDiffHomZMod_zero : LinearMap.ker (nygaardDiffHomZMod p 0) = ⊤ := by
  rw [nygaardDiffHomZMod_zero, LinearMap.ker_zero]

/-- In degree $0$, the range of `nygaardDiffHomZMod p 0` is $\bot$ (giving cokernel
$\simeq \mathbb{Z}_p$). -/
theorem range_nygaardDiffHomZMod_zero : LinearMap.range (nygaardDiffHomZMod p 0) = ⊥ := by
  rw [nygaardDiffHomZMod_zero, LinearMap.range_zero]

/-- In every nonzero degree $n \ne 0$, `nygaardDiffHomZMod p n` has trivial kernel. -/
theorem ker_nygaardDiffHomZMod_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    LinearMap.ker (nygaardDiffHomZMod p n) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (bijective_nygaardDiffHomZMod_of_ne_zero p hn).1

/-- In every nonzero degree $n \ne 0$, `nygaardDiffHomZMod p n` is surjective. -/
theorem range_nygaardDiffHomZMod_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    LinearMap.range (nygaardDiffHomZMod p n) = ⊤ :=
  LinearMap.range_eq_top.mpr (bijective_nygaardDiffHomZMod_of_ne_zero p hn).2

end ZModDifferenceOperator

end NygaardWitt

/-! ### Circle-Group Cyclic Quotient $\mathbb{T} / C_n \simeq_+ \mathbb{T}$ -/

namespace AddCircle

private lemma ker_zsmul_natCast (T : ℝ) (n : ℕ) :
    (zsmulContinuousAddMonoidHom T (n : ℤ)).toAddMonoidHom.ker = torsionAddSubgroup T n := by
  ext x; simp [natCast_zsmul]

private lemma surjective_zsmul_natCast (T : ℝ) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (zsmulContinuousAddMonoidHom T (n : ℤ)) := by
  intro y
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨((t / n : ℝ) : AddCircle T), ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [zsmulContinuousAddMonoidHom_apply, natCast_zsmul, ← coe_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ t hnR]

private def quotientTorsionRawEquiv (T : ℝ) (n : ℕ) (hn : 0 < n) :
    (AddCircle T ⧸ torsionAddSubgroup T n) ≃+ AddCircle T :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_zsmul_natCast T n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (zsmulContinuousAddMonoidHom T (n : ℤ)).toAddMonoidHom
      (surjective_zsmul_natCast T hn))

private lemma quotientTorsionRawEquiv_mk (T : ℝ) (n : ℕ) (hn : 0 < n) (x : AddCircle T) :
    quotientTorsionRawEquiv T n hn (QuotientAddGroup.mk x) = n • x := by
  change (zsmulContinuousAddMonoidHom T (n : ℤ)) x = n • x
  rw [zsmulContinuousAddMonoidHom_apply, natCast_zsmul]

/-- For positive period `T > 0` and `n > 0`, multiplication by `n` induces a topological additive
group isomorphism `(AddCircle T ⧸ torsionAddSubgroup T n) ≃ₜ+ AddCircle T` ($\mathbb{T} / C_n
\simeq_{\mathrm{top}} \mathbb{T}$). -/
def quotientTorsionContinuousAddEquiv (T : ℝ) (hT : 0 < T) (n : ℕ) (hn : 0 < n) :
    (AddCircle T ⧸ torsionAddSubgroup T n) ≃ₜ+ AddCircle T := by
  have : Fact (0 < T) := ⟨hT⟩
  let e := quotientTorsionRawEquiv T n hn
  have hcont : Continuous e := by
    refine (QuotientAddGroup.isQuotientMap_mk (torsionAddSubgroup T n)).continuous_iff.mpr ?_
    have hcomp : (⇑e ∘ QuotientAddGroup.mk) = ⇑(zsmulContinuousAddMonoidHom T (n : ℤ)) := by
      funext x
      simp only [Function.comp_apply, e, quotientTorsionRawEquiv_mk,
        zsmulContinuousAddMonoidHom_apply, natCast_zsmul]
    rw [hcomp]
    exact (zsmulContinuousAddMonoidHom T (n : ℤ)).continuous_toFun
  exact ContinuousAddEquiv.mk e hcont
    (hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_invFun

/-- On a coset `QuotientAddGroup.mk x`, `quotientTorsionContinuousAddEquiv T hT n hn` acts as
multiplication by `n`. -/
@[simp, grind =]
theorem quotientTorsionContinuousAddEquiv_mk (T : ℝ) (hT : 0 < T) (n : ℕ) (hn : 0 < n)
    (x : AddCircle T) :
    quotientTorsionContinuousAddEquiv T hT n hn (QuotientAddGroup.mk x) = n • x :=
  quotientTorsionRawEquiv_mk T n hn x

/-- On the image of `t : ℝ` in `AddCircle T`, the inverse of
`quotientTorsionContinuousAddEquiv T hT n hn` sends `t` to the coset of `t / n`. -/
@[simp, grind =]
theorem quotientTorsionContinuousAddEquiv_symm_coe (T : ℝ) (hT : 0 < T) (n : ℕ) (hn : 0 < n)
    (t : ℝ) :
    (quotientTorsionContinuousAddEquiv T hT n hn).symm (t : AddCircle T) =
      QuotientAddGroup.mk ((t / n : ℝ) : AddCircle T) := by
  apply (quotientTorsionContinuousAddEquiv T hT n hn).injective
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ContinuousAddEquiv.apply_symm_apply, quotientTorsionContinuousAddEquiv_mk, ← coe_nsmul,
    nsmul_eq_mul, mul_div_cancel₀ t hnR]

/-- For positive period `T > 0` and `n > 0`, the canonical additive group isomorphism
`(AddCircle T ⧸ torsionAddSubgroup T n) ≃+ AddCircle T` ($\mathbb{T} / C_n \simeq_+ \mathbb{T}$)
sending `[x]` to `n • x`. -/
def quotientTorsionAddEquiv (T : ℝ) (hT : 0 < T) (n : ℕ) (hn : 0 < n) :
    (AddCircle T ⧸ torsionAddSubgroup T n) ≃+ AddCircle T :=
  (quotientTorsionContinuousAddEquiv T hT n hn).toAddEquiv

/-- On a coset `QuotientAddGroup.mk x`, `quotientTorsionAddEquiv T hT n hn` acts as
multiplication by `n`. -/
@[simp, grind =]
theorem quotientTorsionAddEquiv_mk (T : ℝ) (hT : 0 < T) (n : ℕ) (hn : 0 < n) (x : AddCircle T) :
    quotientTorsionAddEquiv T hT n hn (QuotientAddGroup.mk x) = n • x :=
  quotientTorsionContinuousAddEquiv_mk T hT n hn x

/-- On the image of `t : ℝ` in `AddCircle T`, the inverse of `quotientTorsionAddEquiv T hT n hn`
sends `t` to the coset of `t / n`. -/
@[simp, grind =]
theorem quotientTorsionAddEquiv_symm_coe (T : ℝ) (hT : 0 < T) (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (quotientTorsionAddEquiv T hT n hn).symm (t : AddCircle T) =
      QuotientAddGroup.mk ((t / n : ℝ) : AddCircle T) :=
  quotientTorsionContinuousAddEquiv_symm_coe T hT n hn t

/-- For `T > 0` and `1 < n`, the `n`-torsion subgroup `C_n ⊂ AddCircle T` is nontrivial. -/
instance instNontrivialTorsionAddSubgroup (T : ℝ) [Fact (0 < T)] (n : ℕ) [Fact (1 < n)] :
    Nontrivial (torsionAddSubgroup T n) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one Fact.out)⟩
  exact (zmodAddEquivTorsion T n).injective.nontrivial

/-- For `T > 0` and `n ≠ 0`, the quotient `AddCircle T ⧸ torsionAddSubgroup T n` is nontrivial. -/
instance instNontrivialQuotientTorsion (T : ℝ) [hp : Fact (0 < T)] (n : ℕ) [NeZero n] :
    Nontrivial (AddCircle T ⧸ torsionAddSubgroup T n) := by
  have hnt : Nontrivial (AddCircle T) := (zmodAddMonoidHom_injective (p := T) 2).nontrivial
  exact (quotientTorsionAddEquiv T hp.out n (NeZero.pos n)).symm.injective.nontrivial

/-- The `1`-torsion subgroup of `AddCircle T` is trivial. -/
@[simp, grind =]
theorem torsionAddSubgroup_one (T : ℝ) : torsionAddSubgroup T 1 = ⊥ := by
  ext x; simp

/-- At degenerate period `T = 0`, `AddCircle 0` has no nontrivial `n`-torsion for `n > 0`,
witnessing sharpness of `0 < T` for identifying `torsionAddSubgroup T n` with `C_n`. -/
theorem torsionAddSubgroup_zero_period {n : ℕ} (hn : 0 < n) :
    torsionAddSubgroup 0 n = ⊥ := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [mem_torsionAddSubgroup_iff, ← coe_nsmul, nsmul_eq_mul, coe_eq_zero_iff,
    AddSubgroup.mem_bot, coe_eq_zero_iff]
  simp [eq_comm, hn.ne']

/-- For `T > 0` and `2 ≤ n`, the canonical quotient projection
`AddCircle T →+ AddCircle T ⧸ torsionAddSubgroup T n` is not injective, separated by the
nonzero `n`-torsion point `T / n`. -/
theorem not_injective_mk_torsionAddSubgroup (T : ℝ) (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Injective (QuotientAddGroup.mk' (torsionAddSubgroup T n)) := by
  have : Fact (0 < T) := ⟨hT⟩
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have hx_ne : zmodAddMonoidHom T n 1 ≠ 0 := by simpa using h1
  have hx_mem : zmodAddMonoidHom T n 1 ∈ torsionAddSubgroup T n :=
    range_zmodAddMonoidHom T n ▸ ⟨1, rfl⟩
  intro hinj
  have hmk : QuotientAddGroup.mk' (torsionAddSubgroup T n) (zmodAddMonoidHom T n 1) =
      QuotientAddGroup.mk' (torsionAddSubgroup T n) 0 := by
    rw [map_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hx_mem
  exact hx_ne (hinj hmk)

end AddCircle

end
