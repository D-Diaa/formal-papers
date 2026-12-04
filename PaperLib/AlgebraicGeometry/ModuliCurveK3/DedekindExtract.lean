module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.DedekindCert
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Extraction of Dedekind Ramification Certificates

Given a Dedekind domain `R` which is a finite free `Ω[X]`-algebra with nonzero trace discriminant
over an algebraically closed field `Ω`, this file extracts the finite algebraic ramification
certificate consumed by `AlgebraicGeometry.isDedekindDomain_and_unramified_of_cert`:

* `AlgebraicGeometry.ramification_span_of_basis_span`: extends a basis-level spanning witness
  modulo `(X - α) R` to all elements of `R`.
* `AlgebraicGeometry.exists_split_pow_factorization`: splits any nonzero polynomial over an
  algebraically closed field as `C c₀ * ∏ (X - C (a r)) ^ d r`.
* `AlgebraicGeometry.exists_dedekind_ramification_cert`: extracts the factored discriminant and,
  at each root `a r`, the finite witnesses `(eRam, ε, π, sEl, wEl, zEl, qEl, uEl, cBase, qBase)`.
-/

@[expose] public section

universe u

open scoped Polynomial

namespace AlgebraicGeometry

section DedekindExtract

/-- Any spanning decomposition of the `k[X]`-basis elements `e i` modulo `(X - α) R` extends to
every element `y : R`, matching the `hspan` hypothesis of
`AlgebraicGeometry.isDedekindDomain_and_unramified_of_cert`. -/
theorem ramification_span_of_basis_span {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R]
    {m t : ℕ} (e : Module.Basis (Fin m) (Polynomial k) R) (α : k)
    (eRam : Fin t → ℕ) (ε π : Fin t → R)
    (cBase : Fin m → (j : Fin t) → Fin (eRam j) → k) (qBase : Fin m → R)
    (hbase : ∀ i : Fin m,
      e i = (∑ j : Fin t, ∑ l : Fin (eRam j),
        algebraMap k R (cBase i j l) * (ε j * π j ^ l.1)) +
        algebraMap (Polynomial k) R (Polynomial.X - Polynomial.C α) * qBase i) :
    ∀ y : R, ∃ (c : (j : Fin t) → Fin (eRam j) → k) (q : R),
      y = (∑ j : Fin t, ∑ l : Fin (eRam j),
        algebraMap k R (c j l) * (ε j * π j ^ l.1)) +
        algebraMap (Polynomial k) R (Polynomial.X - Polynomial.C α) * q := by
  intro y
  have hdiv : ∀ i : Fin m, ∃ p : Polynomial k,
      e.repr y i - Polynomial.C ((e.repr y i).eval α) = (Polynomial.X - Polynomial.C α) * p := by
    intro i
    have hd : Polynomial.X - Polynomial.C α ∣ e.repr y i - Polynomial.C ((e.repr y i).eval α) := by
      rw [Polynomial.dvd_iff_isRoot]; simp [Polynomial.IsRoot]
    exact hd
  choose p hp using hdiv
  let c : (j : Fin t) → Fin (eRam j) → k :=
    fun j l ↦ ∑ i : Fin m, (e.repr y i).eval α * cBase i j l
  let q : R := ∑ i : Fin m,
    (algebraMap (Polynomial k) R (p i) * e i +
      algebraMap k R ((e.repr y i).eval α) * qBase i)
  refine ⟨c, q, ?_⟩
  have hy : y = ∑ i : Fin m, algebraMap (Polynomial k) R (e.repr y i) * e i := by
    conv_lhs => rw [← e.sum_repr y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def]
  have hterm : ∀ i : Fin m,
      algebraMap (Polynomial k) R (e.repr y i) * e i =
        (∑ j : Fin t, ∑ l : Fin (eRam j),
          algebraMap k R ((e.repr y i).eval α * cBase i j l) * (ε j * π j ^ l.1)) +
          algebraMap (Polynomial k) R (Polynomial.X - Polynomial.C α) *
            (algebraMap (Polynomial k) R (p i) * e i +
              algebraMap k R ((e.repr y i).eval α) * qBase i) := fun i ↦ by
    have hsplit : e.repr y i =
        Polynomial.C ((e.repr y i).eval α) + (Polynomial.X - Polynomial.C α) * p i := by
      linear_combination hp i
    have hC : algebraMap (Polynomial k) R (Polynomial.C ((e.repr y i).eval α)) =
        algebraMap k R ((e.repr y i).eval α) := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    have hsum :
        (∑ j : Fin t, algebraMap k R ((e.repr y i).eval α) *
          ∑ l : Fin (eRam j), algebraMap k R (cBase i j l) * (ε j * π j ^ l.1)) =
        ∑ j : Fin t, ∑ l : Fin (eRam j),
          algebraMap k R ((e.repr y i).eval α * cBase i j l) * (ε j * π j ^ l.1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, mul_assoc]
    calc algebraMap (Polynomial k) R (e.repr y i) * e i
        = algebraMap k R ((e.repr y i).eval α) * e i +
            algebraMap (Polynomial k) R (Polynomial.X - Polynomial.C α) *
              (algebraMap (Polynomial k) R (p i) * e i) := by
          conv_lhs => rw [hsplit]
          rw [map_add, map_mul, hC, add_mul, mul_assoc]
      _ = (∑ j : Fin t, ∑ l : Fin (eRam j),
            algebraMap k R ((e.repr y i).eval α * cBase i j l) * (ε j * π j ^ l.1)) +
            algebraMap k R ((e.repr y i).eval α) *
              (algebraMap (Polynomial k) R (Polynomial.X - Polynomial.C α) * qBase i) +
            algebraMap (Polynomial k) R (Polynomial.X - Polynomial.C α) *
              (algebraMap (Polynomial k) R (p i) * e i) := by
          conv_lhs => arg 1; arg 2; rw [hbase i]
          rw [mul_add, Finset.mul_sum, hsum]
      _ = (∑ j : Fin t, ∑ l : Fin (eRam j),
            algebraMap k R ((e.repr y i).eval α * cBase i j l) * (ε j * π j ^ l.1)) +
            algebraMap (Polynomial k) R (Polynomial.X - Polynomial.C α) *
              (algebraMap (Polynomial k) R (p i) * e i +
                algebraMap k R ((e.repr y i).eval α) * qBase i) := by
          rw [add_assoc]; congr 1; ring
  rw [hy]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [c, map_sum, Finset.sum_mul]

/-- A nonzero polynomial over an algebraically closed field factors as a nonzero constant times a
product of powers of linear factors `(X - C (a r)) ^ d r`. -/
theorem exists_split_pow_factorization {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (f : Polynomial Ω) (hf : f ≠ 0) :
    ∃ (c₀ : Ω) (s : ℕ) (a : Fin s → Ω) (d : Fin s → ℕ),
      c₀ ≠ 0 ∧
      f = Polynomial.C c₀ * ∏ r : Fin s, (Polynomial.X - Polynomial.C (a r)) ^ d r := by
  classical
  have hprod := (IsAlgClosed.splits f).eq_prod_roots
  let rt : Finset Ω := f.roots.toFinset
  let eFin : Fin rt.card ≃ rt := (Fintype.equivFinOfCardEq (Fintype.card_coe rt)).symm
  refine ⟨f.leadingCoeff, rt.card, fun r ↦ (eFin r).1, fun r ↦ f.roots.count (eFin r).1,
    Polynomial.leadingCoeff_ne_zero.mpr hf, ?_⟩
  conv_lhs => rw [hprod]
  congr 1
  have h1 : (f.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod =
      ∏ α ∈ rt, (Polynomial.X - Polynomial.C α) ^ (f.roots.count α) := by
    have h2 : f.roots = ∑ α ∈ rt, Multiset.replicate (f.roots.count α) α := by
      ext α
      rw [Multiset.count_sum']
      by_cases hα : α ∈ rt
      · rw [Finset.sum_eq_single α
          (fun β _ hne ↦ by simp [Multiset.count_replicate, hne])
          (fun hnot ↦ absurd hα hnot)]
        simp
      · rw [Finset.sum_eq_zero fun β hβ ↦ by
          have hne : β ≠ α := fun h ↦ hα (h ▸ hβ)
          simp [Multiset.count_replicate, hne]]
        exact Multiset.count_eq_zero.mpr fun hm ↦ hα (Multiset.mem_toFinset.mpr hm)
    conv_lhs => rw [h2]
    have hmap : ∀ (s : Finset Ω) (g : Ω → Multiset Ω),
        ((∑ α ∈ s, g α).map fun α ↦ Polynomial.X - Polynomial.C α).prod =
          ∏ α ∈ s, ((g α).map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, Finset.prod_insert ha, ih]
    rw [hmap]
    refine Finset.prod_congr rfl fun α _ ↦ by rw [Multiset.map_replicate, Multiset.prod_replicate]
  rw [h1, ← Finset.prod_coe_sort rt]
  exact (Equiv.prod_comp eFin
    fun x : rt ↦ (Polynomial.X - Polynomial.C x.1) ^ f.roots.count x.1).symm

/-- Private helper: product equals infimum for a finite family of pairwise coprime ideals. -/
private theorem prod_eq_iInf_of_pairwise_coprime {R : Type u} [CommRing R] {t : ℕ}
    (J : Fin t → Ideal R) (hcop : Pairwise (Function.onFun IsCoprime J)) :
    ∏ j : Fin t, J j = ⨅ j : Fin t, J j := by
  have hmul_inf : ∀ A B : Ideal R, IsCoprime A B → A * B = A ⊓ B := fun A B hAB ↦ by
    refine le_antisymm Ideal.mul_le_inf fun x ⟨hxA, hxB⟩ ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (show (1 : R) ∈ A ⊔ B by rw [Ideal.isCoprime_iff_sup_eq.mp hAB]; trivial)
    have h1 : x = a * x + x * b := by linear_combination -x * hab
    rw [h1]
    exact (A * B).add_mem (Ideal.mul_mem_mul ha hxB) (Ideal.mul_mem_mul hxA hb)
  have haux : ∀ s : Finset (Fin t), (∏ j ∈ s, J j) = s.inf J := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.inf_insert, ih]
      refine hmul_inf (J a) (s.inf J) ?_
      rw [← ih]
      exact IsCoprime.prod_right fun b hb ↦ hcop (fun h ↦ ha (h ▸ hb))
  rw [haux Finset.univ, Finset.inf_eq_iInf]
  exact iInf_congr fun j ↦ by simp

/-- **Dedekind ramification certificate extraction**: for a Dedekind domain `R` which is a finite
free `Ω[X]`-algebra with nonzero trace discriminant over an algebraically closed field `Ω`,
produces the factored discriminant `C c₀ * ∏ (X - C (a r)) ^ d r` and the finite ramification
certificate at each root `a r` (with basis-level spanning witness `cBase, qBase`). -/
theorem exists_dedekind_ramification_cert {Ω R : Type u} [Field Ω] [IsAlgClosed Ω]
    [CommRing R] [IsDedekindDomain R] [Algebra Ω R] [Algebra (Polynomial Ω) R]
    [IsScalarTower Ω (Polynomial Ω) R]
    {m : ℕ} (e : Module.Basis (Fin m) (Polynomial Ω) R)
    (hD_ne : (Matrix.of fun i j : Fin m ↦ Algebra.trace (Polynomial Ω) R (e i * e j)).det ≠ 0) :
    ∃ (c₀ : Ω) (s : ℕ) (a : Fin s → Ω) (d : Fin s → ℕ),
      c₀ ≠ 0 ∧
      (Matrix.of fun i j : Fin m ↦ Algebra.trace (Polynomial Ω) R (e i * e j)).det =
        Polynomial.C c₀ * ∏ r : Fin s, (Polynomial.X - Polynomial.C (a r)) ^ d r ∧
      ∀ r : Fin s,
        ∃ (t : ℕ) (eRam : Fin t → ℕ) (ε π sEl wEl zEl qEl : Fin t → R) (uEl : Fin t → Ω)
          (cBase : Fin m → (j : Fin t) → Fin (eRam j) → Ω) (qBase : Fin m → R),
          (∀ j : Fin t, 1 ≤ eRam j) ∧
          (∀ j : Fin t, uEl j ≠ 0) ∧
          (∃ q : R, ∑ j : Fin t, ε j - 1 =
            algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (a r)) * q) ∧
          (∀ j₁ j₂ : Fin t, j₁ ≠ j₂ →
            ∃ q : R, ε j₁ * ε j₂ =
              algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (a r)) * q) ∧
          (∀ j : Fin t,
            ∃ q : R, π j ^ eRam j =
              algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (a r)) * q) ∧
          (∀ j : Fin t,
            sEl j * algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (a r)) =
              wEl j * π j ^ eRam j) ∧
          (∀ j : Fin t,
            sEl j * ε j = algebraMap Ω R (uEl j) * ε j + π j * zEl j +
              algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (a r)) * qEl j) ∧
          (∀ i : Fin m,
            e i = (∑ j : Fin t, ∑ l : Fin (eRam j),
              algebraMap Ω R (cBase i j l) * (ε j * π j ^ l.1)) +
              algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (a r)) * qBase i) := by
  classical
  obtain ⟨c₀, s, a, d, hc₀, hD⟩ := exists_split_pow_factorization _ hD_ne
  refine ⟨c₀, s, a, d, hc₀, hD, fun r ↦ ?_⟩
  let xα : R := algebraMap (Polynomial Ω) R (Polynomial.X - Polynomial.C (a r))
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hR0 : Subsingleton R := by
      refine ⟨fun x y ↦ ?_⟩
      rw [← e.sum_repr x, ← e.sum_repr y]; simp
    exact zero_ne_one (Subsingleton.elim (0 : R) 1)
  have hinj : Function.Injective (algebraMap (Polynomial Ω) R) := by
    intro p q hpq
    have h0 : (p - q) • e ⟨0, hm_pos⟩ = 0 := by
      rw [Algebra.smul_def, map_sub, hpq, sub_self, zero_mul]
    have h1 := congrArg (fun z : R ↦ e.repr z ⟨0, hm_pos⟩) h0
    simp only [LinearEquiv.map_smul, map_zero, Finsupp.coe_smul, Finsupp.coe_zero,
      Pi.smul_apply, Pi.zero_apply, e.repr_self, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at h1
    exact sub_eq_zero.mp h1
  have hxα_ne : xα ≠ 0 := by
    intro h0
    exact Polynomial.X_sub_C_ne_zero (a r) (hinj (h0.trans (map_zero _).symm))
  let I : Ideal R := Ideal.span {xα}
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    exact hxα_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  let F : Multiset (Ideal R) := UniqueFactorizationMonoid.normalizedFactors I
  let S_p : Finset (Ideal R) := F.toFinset
  let eF : Fin S_p.card ≃ S_p := (Fintype.equivFinOfCardEq (Fintype.card_coe S_p)).symm
  let t : ℕ := S_p.card
  let P : Fin t → Ideal R := fun j ↦ (eF j).1
  let eRam : Fin t → ℕ := fun j ↦ F.count (P j)
  have hP_irr : ∀ j : Fin t, Irreducible (P j) := fun j ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor (P j)
      (Multiset.mem_toFinset.mp (eF j).2)
  have hP_prime : ∀ j : Fin t, (P j).IsPrime := fun j ↦
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor (P j)
      (Multiset.mem_toFinset.mp (eF j).2))
  have hP_ne_bot : ∀ j : Fin t, P j ≠ ⊥ := fun j ↦ (hP_irr j).ne_zero
  have hP_max : ∀ j : Fin t, (P j).IsMaximal := fun j ↦
    (hP_prime j).isMaximal (hP_ne_bot j)
  have hP_inj : Function.Injective P := fun j₁ j₂ h ↦ eF.injective (Subtype.ext h)
  have heRam : ∀ j : Fin t, 1 ≤ eRam j := fun j ↦
    Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (eF j).2))
  have hI_eq_prod : I = ∏ j : Fin t, P j ^ eRam j := by
    rw [← Ideal.prod_normalizedFactors_eq_self hI_ne]
    change F.prod = _
    have hF_sum : F = ∑ Q ∈ S_p, Multiset.replicate (F.count Q) Q := by
      ext Q
      rw [Multiset.count_sum']
      by_cases hQ : Q ∈ S_p
      · rw [Finset.sum_eq_single Q
          (fun Q' _ hne ↦ by simp [Multiset.count_replicate, hne])
          (fun hnot ↦ absurd hQ hnot)]
        simp
      · rw [Finset.sum_eq_zero fun Q' hQ' ↦ by
          have hne : Q' ≠ Q := fun h ↦ hQ (h ▸ hQ')
          simp [Multiset.count_replicate, hne]]
        exact Multiset.count_eq_zero.mpr fun hm ↦ hQ (Multiset.mem_toFinset.mpr hm)
    have h1 : F.prod = ∏ Q ∈ S_p, Q ^ F.count Q := by
      conv_lhs => rw [hF_sum]
      rw [Multiset.prod_sum]
      exact Finset.prod_congr rfl fun Q _ ↦ Multiset.prod_replicate _ _
    rw [h1, ← Finset.prod_coe_sort S_p]
    exact (Equiv.prod_comp eF fun Q : S_p ↦ Q.1 ^ F.count Q.1).symm
  have hcop_base : Pairwise (Function.onFun IsCoprime P) := fun j₁ j₂ hne ↦
    Ideal.isCoprime_iff_sup_eq.mpr ((hP_max j₁).coprime_of_ne (hP_max j₂) (fun h ↦ hne (hP_inj h)))
  have hcop : Pairwise (Function.onFun IsCoprime fun j : Fin t ↦ P j ^ eRam j) := fun j₁ j₂ hne ↦
    ((hcop_base hne).pow_left).pow_right
  have hI_eq_inf : I = ⨅ j : Fin t, P j ^ eRam j := by
    rw [hI_eq_prod]
    exact prod_eq_iInf_of_pairwise_coprime (fun j ↦ P j ^ eRam j) hcop
  have hmem_I_iff : ∀ y : R, y ∈ I ↔ ∀ j : Fin t, y ∈ P j ^ eRam j := fun y ↦ by
    rw [hI_eq_inf, Ideal.mem_iInf]
  -- Residue field surjectivity `Ω → R ⧸ P j`.
  have hres_surj : ∀ (j : Fin t) (y : R), ∃ c : Ω, y - algebraMap Ω R c ∈ P j := by
    intro j y
    have _ : (P j).IsMaximal := hP_max j
    have _ : Field (R ⧸ P j) := Ideal.Quotient.field (P j)
    have hX_mem : xα ∈ P j := by
      have h1 : xα ∈ P j ^ eRam j := (hmem_I_iff xα).mp (Ideal.subset_span rfl) j
      exact Ideal.pow_le_self (by have := heRam j; omega) h1
    have hspan_top : Submodule.span Ω (Set.range fun i : Fin m ↦ Ideal.Quotient.mk (P j) (e i)) =
        ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← e.sum_repr w, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hd : Polynomial.X - Polynomial.C (a r) ∣
          e.repr w i - Polynomial.C ((e.repr w i).eval (a r)) := by
        rw [Polynomial.dvd_iff_isRoot]; simp [Polynomial.IsRoot]
      obtain ⟨p, hp⟩ := hd
      have heq : Ideal.Quotient.mk (P j) (e.repr w i • e i) =
          ((e.repr w i).eval (a r)) • Ideal.Quotient.mk (P j) (e i) := by
        rw [Algebra.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk (P j) (algebraMap (Polynomial Ω) R (e.repr w i) * e i) =
          Ideal.Quotient.mk (P j) (algebraMap Ω R ((e.repr w i).eval (a r))) *
            Ideal.Quotient.mk (P j) (e i)
        rw [← (Ideal.Quotient.mk (P j)).map_mul, Ideal.Quotient.eq, ← sub_mul,
          IsScalarTower.algebraMap_apply Ω (Polynomial Ω) R, Polynomial.algebraMap_eq,
          ← map_sub, hp, map_mul, mul_assoc]
        exact (P j).mul_mem_right _ hX_mem
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hfg : (⊤ : Submodule Ω (R ⧸ P j)).FG := by
      rw [← hspan_top]; exact Submodule.fg_span (Set.finite_range _)
    have _ : Module.Finite Ω (R ⧸ P j) := Module.finite_def.mpr hfg
    have _ : Algebra.IsIntegral Ω (R ⧸ P j) := Algebra.IsIntegral.of_finite Ω (R ⧸ P j)
    let z : R ⧸ P j := Ideal.Quotient.mk (P j) y
    have hsplit := IsAlgClosed.splits (minpoly Ω z)
    have hdeg_pos : 0 < (minpoly Ω z).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := Ω) z)
    have hne : (minpoly Ω z).roots ≠ 0 := by
      intro h0
      have hcard := hsplit.natDegree_eq_card_roots
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨c, hc_mem⟩ := Multiset.exists_mem_of_ne_zero hne
    have hroot : (minpoly Ω z).IsRoot c := (Polynomial.mem_roots (minpoly.ne_zero
      (Algebra.IsIntegral.isIntegral (R := Ω) z))).mp hc_mem
    have hdvd : Polynomial.X - Polynomial.C c ∣ minpoly Ω z := Polynomial.dvd_iff_isRoot.mpr hroot
    have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := Ω) z)
    have hlin : Associated (Polynomial.X - Polynomial.C c) (minpoly Ω z) :=
      (Polynomial.irreducible_X_sub_C c).associated_of_dvd hirr hdvd
    obtain ⟨u, hu⟩ := hlin
    have hev : Polynomial.aeval z (minpoly Ω z) = 0 := minpoly.aeval Ω z
    rw [← hu, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hev
    have hu_ne : Polynomial.aeval z (u : Polynomial Ω) ≠ 0 := by
      have hu_unit : IsUnit (Polynomial.aeval z (u : Polynomial Ω)) := u.isUnit.map _
      exact hu_unit.ne_zero
    have hz_eq : z = algebraMap Ω (R ⧸ P j) c :=
      sub_eq_zero.mp ((mul_eq_zero.mp hev).resolve_right hu_ne)
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hz_eq
  -- Step 1: CRT idempotents `ε j`.
  have hex_ε : ∀ j : Fin t, ∃ εj : R,
      εj - 1 ∈ P j ^ eRam j ∧ ∀ j' : Fin t, j' ≠ j → εj ∈ P j' ^ eRam j' := by
    intro j
    obtain ⟨εj, hεj⟩ := Ideal.pi_quotient_surjective hcop
      (fun j' : Fin t ↦ if j' = j then (1 : R ⧸ P j' ^ eRam j') else 0)
    refine ⟨εj, ?_, fun j' hne ↦ ?_⟩
    · have h := hεj j
      simp only [↓reduceIte] at h
      exact Ideal.Quotient.eq.mp h
    · have h := hεj j'
      simp only [hne, ↓reduceIte] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mp h
  choose ε hε1 hε0 using hex_ε
  -- Step 2: Uniformizers `π j ∈ P j \ P j ^ 2` lying in `P j' ^ eRam j'` for `j' ≠ j`.
  have hex_π : ∀ j : Fin t, ∃ πj : R,
      πj ∈ P j ∧ πj ∉ P j ^ 2 ∧ ∀ j' : Fin t, j' ≠ j → πj ∈ P j' ^ eRam j' := by
    intro j
    have hlt : P j ^ 2 < P j := by
      refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq ↦ ?_
      have hcnt := congrArg (fun J : Ideal R ↦
        (UniqueFactorizationMonoid.normalizedFactors J).count (P j)) heq
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (hP_irr j),
        normalize_eq, Multiset.count_singleton_self] at hcnt
      omega
    obtain ⟨p₀, hp₀_in, hp₀_not⟩ := IsConcreteLE.exists_of_lt hlt
    let Jfun : Fin t → Ideal R := fun j' ↦ if j' = j then P j ^ 2 else P j' ^ eRam j'
    have hcopJ : Pairwise (Function.onFun IsCoprime Jfun) := fun j₁ j₂ hne ↦ by
      change IsCoprime (if j₁ = j then P j ^ 2 else P j₁ ^ eRam j₁)
        (if j₂ = j then P j ^ 2 else P j₂ ^ eRam j₂)
      by_cases h1 : j₁ = j
      · have h2 : j₂ ≠ j := fun h ↦ hne (h1.trans h.symm)
        simp only [h1, h2, ↓reduceIte]
        exact ((hcop_base (by rwa [← h1])).pow_left).pow_right
      · by_cases h2 : j₂ = j
        · simp only [h1, h2, ↓reduceIte]
          exact ((hcop_base (by rwa [← h2])).pow_left).pow_right
        · simp only [h1, h2, ↓reduceIte]
          exact ((hcop_base hne).pow_left).pow_right
    obtain ⟨πj, hπj⟩ := Ideal.pi_quotient_surjective hcopJ
      (fun j' : Fin t ↦ if j' = j then
        Ideal.Quotient.mk (Jfun j') p₀ else (0 : R ⧸ Jfun j'))
    refine ⟨πj, ?_, ?_, fun j' hne ↦ ?_⟩
    · have h := hπj j
      simp only [↓reduceIte] at h
      have hdiff : πj - p₀ ∈ Jfun j := Ideal.Quotient.eq.mp h
      simp only [Jfun, ↓reduceIte] at hdiff
      have := (P j).add_mem (Ideal.pow_le_self (by norm_num) hdiff) hp₀_in
      simpa using this
    · intro hmem2
      have h := hπj j
      simp only [↓reduceIte] at h
      have hdiff : πj - p₀ ∈ Jfun j := Ideal.Quotient.eq.mp h
      simp only [Jfun, ↓reduceIte] at hdiff
      have := (P j ^ 2).sub_mem hmem2 hdiff
      exact hp₀_not (by simpa using this)
    · have h := hπj j'
      simp only [hne, ↓reduceIte] at h
      have hmem : πj ∈ Jfun j' := Ideal.Quotient.eq_zero_iff_mem.mp h
      simpa only [Jfun, hne, ↓reduceIte] using hmem
  choose π hπ_in hπ_not2 hπ_other using hex_π
  have hπ_ne : ∀ j : Fin t, π j ≠ 0 := fun j h0 ↦ hπ_not2 j (h0 ▸ (P j ^ 2).zero_mem)
  have hπ_cnt : ∀ j : Fin t,
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π j})).count (P j) = 1 := by
    intro j
    have hsp_ne : Ideal.span {π j} ≠ ⊥ := fun hb ↦
      hπ_ne j (Ideal.mem_bot.mp (hb ▸ Ideal.subset_span rfl))
    have hge1 :
        1 ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π j})).count (P j) := by
      have hdvd : P j ∣ Ideal.span {π j} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hπ_in j))
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (hP_ne_bot j) hsp_ne).mp hdvd
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible (hP_irr j), normalize_eq] at hle
      simpa using Multiset.le_iff_count.mp hle (P j)
    have hlt2 :
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π j})).count (P j) < 2 := by
      by_contra hge2
      push Not at hge2
      have hle : UniqueFactorizationMonoid.normalizedFactors (P j ^ 2) ≤
          UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π j}) := by
        rw [UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible (hP_irr j),
          normalize_eq, Multiset.le_iff_count]
        intro Q
        by_cases hQ : Q = P j
        · subst hQ; simpa using hge2
        · simp [hQ]
      have hdvd2 := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero 2 (hP_ne_bot j)) hsp_ne).mpr hle
      exact hπ_not2 j ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdvd2))
    omega
  -- Step 3: `sEl j ∉ P j` and `wEl j` with `sEl j * xα = wEl j * π j ^ eRam j`.
  have hex_sw : ∀ j : Fin t, ∃ (sj wj : R), sj ∉ P j ∧ sj * xα = wj * π j ^ eRam j := by
    intro j
    let Jπ : Ideal R := Ideal.span {π j ^ eRam j}
    have hJπ_ne : Jπ ≠ ⊥ := fun hb ↦
      pow_ne_zero (eRam j) (hπ_ne j) (Ideal.mem_bot.mp (hb ▸ Ideal.subset_span rfl))
    have hJπ_eq : Jπ = Ideal.span {π j} ^ eRam j := by
      rw [Ideal.span_singleton_pow]
    have hcntJ : (UniqueFactorizationMonoid.normalizedFactors Jπ).count (P j) = eRam j := by
      rw [hJπ_eq, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul, hπ_cnt j]
      simp
    let restF : Multiset (Ideal R) :=
      (UniqueFactorizationMonoid.normalizedFactors Jπ).filter (· ≠ P j)
    let K : Ideal R := restF.prod
    have hK_not_le : ¬ (K ≤ P j) := by
      intro hle
      have h1 : P j ∣ K := Ideal.dvd_iff_le.mpr hle
      have hpr : Prime (P j) := Ideal.prime_of_isPrime (hP_ne_bot j) (hP_prime j)
      have hdvd_m : ∀ M : Multiset (Ideal R), P j ∣ M.prod → ∃ Q ∈ M, P j ∣ Q := by
        intro M
        induction M using Multiset.induction_on with
        | empty =>
          intro h; rw [Multiset.prod_zero] at h
          exact absurd (isUnit_of_dvd_one h) hpr.not_isUnit
        | @cons A M ih =>
          intro h; rw [Multiset.prod_cons] at h
          rcases hpr.dvd_or_dvd h with hA | hM
          · exact ⟨A, Multiset.mem_cons_self _ _, hA⟩
          · obtain ⟨Q, hQ, hPQ⟩ := ih hM
            exact ⟨Q, Multiset.mem_cons_of_mem hQ, hPQ⟩
      obtain ⟨Q, hQ_mem, hPQ⟩ := hdvd_m restF h1
      have hQ_ne : Q ≠ P j := (Multiset.mem_filter.mp hQ_mem).2
      have hQ_irr : Irreducible Q :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor Q
          (Multiset.mem_filter.mp hQ_mem).1
      have hQ_max : Q.IsMaximal :=
        (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor Q
          (Multiset.mem_filter.mp hQ_mem).1)).isMaximal hQ_irr.ne_zero
      exact hQ_ne (hQ_max.eq_of_le (hP_max j).ne_top (Ideal.dvd_iff_le.mp hPQ))
    obtain ⟨sj, hsjK, hsj_not⟩ := IsConcreteLE.not_le_iff_exists.mp hK_not_le
    have hJπ_prod : K * P j ^ eRam j = Jπ := by
      have hsplit : restF + Multiset.replicate (eRam j) (P j) =
          UniqueFactorizationMonoid.normalizedFactors Jπ := by
        ext Q
        rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
        by_cases hQ : Q = P j
        · subst hQ; simp [hcntJ]
        · simp [hQ, Ne.symm hQ]
      calc K * P j ^ eRam j
          = restF.prod * (Multiset.replicate (eRam j) (P j)).prod := by
              rw [Multiset.prod_replicate]
        _ = (restF + Multiset.replicate (eRam j) (P j)).prod := (Multiset.prod_add _ _).symm
        _ = (UniqueFactorizationMonoid.normalizedFactors Jπ).prod := by rw [hsplit]
        _ = Jπ := Ideal.prod_normalizedFactors_eq_self hJπ_ne
    have hsjx_mem : sj * xα ∈ Jπ := by
      rw [← hJπ_prod]
      exact Ideal.mul_mem_mul hsjK ((hmem_I_iff xα).mp (Ideal.subset_span rfl) j)
    rw [Ideal.mem_span_singleton] at hsjx_mem
    obtain ⟨wj, hwj⟩ := hsjx_mem
    exact ⟨sj, wj, hsj_not, by rw [hwj, mul_comm]⟩
  choose sEl wEl hs_not hs_eq using hex_sw
  -- Step 4: `uEl j ≠ 0`, `zEl j`, `qEl j` with `sEl j * ε j ≡ uEl j * ε j + π j * zEl j (mod xα)`.
  have hsup_pow : ∀ (j : Fin t) (l : ℕ),
      P j ^ (l + 1) ⊔ Ideal.span {π j ^ l} = P j ^ l := by
    intro j l
    have hsp_ne : Ideal.span {π j ^ l} ≠ ⊥ := fun hb ↦
      pow_ne_zero l (hπ_ne j) (Ideal.mem_bot.mp (hb ▸ Ideal.subset_span rfl))
    have hcnt :
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π j ^ l})).count (P j) = l := by
      rw [← Ideal.span_singleton_pow, UniqueFactorizationMonoid.normalizedFactors_pow,
        Multiset.count_nsmul, hπ_cnt j]; simp
    rw [Ideal.irreducible_pow_sup hsp_ne (hP_irr j) (l + 1), hcnt,
      Nat.min_eq_left (Nat.le_succ l)]
  have hex_uzq : ∀ j : Fin t, ∃ (uj : Ω) (zj qj : R),
      uj ≠ 0 ∧ sEl j * ε j = algebraMap Ω R uj * ε j + π j * zj + xα * qj := by
    intro j
    obtain ⟨uj, huj⟩ := hres_surj j (sEl j)
    have huj_ne : uj ≠ 0 := by
      intro h0
      rw [h0, map_zero, sub_zero] at huj
      exact hs_not j huj
    have hsup_e : P j ^ eRam j ⊔ Ideal.span {π j} = P j := by
      have hsp_ne : Ideal.span {π j} ≠ ⊥ := fun hb ↦
        hπ_ne j (Ideal.mem_bot.mp (hb ▸ Ideal.subset_span rfl))
      rw [Ideal.irreducible_pow_sup hsp_ne (hP_irr j) (eRam j), hπ_cnt j,
        Nat.min_eq_left (heRam j), pow_one]
    have hmem_sup : sEl j - algebraMap Ω R uj ∈ P j ^ eRam j ⊔ Ideal.span {π j} := by
      rw [hsup_e]; exact huj
    rw [Submodule.mem_sup] at hmem_sup
    obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := hmem_sup
    rw [Ideal.mem_span_singleton] at hb₀
    obtain ⟨z₀, rfl⟩ := hb₀
    have haε_mem : a₀ * ε j ∈ I := by
      rw [hmem_I_iff]
      intro j'
      by_cases hj : j' = j
      · subst hj; exact (P j' ^ eRam j').mul_mem_right (ε j') ha₀
      · exact (P j' ^ eRam j').mul_mem_left a₀ (hε0 j j' hj)
    rw [Ideal.mem_span_singleton] at haε_mem
    obtain ⟨qj, hqj⟩ := haε_mem
    refine ⟨uj, z₀ * ε j, qj, huj_ne, ?_⟩
    have h1 : (sEl j - algebraMap Ω R uj) * ε j = a₀ * ε j + π j * (z₀ * ε j) := by
      rw [← hab]; ring
    rw [hqj] at h1
    linear_combination h1
  choose uEl zEl qEl huEl hs_unit using hex_uzq
  -- Step 5: `cBase` and `qBase` expanding each `e i` in `{ε j * π j ^ l}` modulo `xα`.
  have hex_mod_Pe : ∀ (j : Fin t) (y : R),
      ∃ c : Fin (eRam j) → Ω,
        y - ∑ l : Fin (eRam j), algebraMap Ω R (c l) * π j ^ l.1 ∈ P j ^ eRam j := by
    intro j y
    suffices hstep : ∀ k : ℕ, ∃ c : Fin k → Ω,
        y - ∑ l : Fin k, algebraMap Ω R (c l) * π j ^ l.1 ∈ P j ^ k from hstep (eRam j)
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ k ih =>
      obtain ⟨ck, hck⟩ := ih
      have hmem : y - ∑ l : Fin k, algebraMap Ω R (ck l) * π j ^ l.1 ∈
          P j ^ (k + 1) ⊔ Ideal.span {π j ^ k} := by
        rw [hsup_pow j k]; exact hck
      rw [Submodule.mem_sup] at hmem
      obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := hmem
      rw [Ideal.mem_span_singleton] at hb₀
      obtain ⟨r₀, rfl⟩ := hb₀
      obtain ⟨c_last, hc_last⟩ := hres_surj j r₀
      let c' : Fin (k + 1) → Ω := Fin.snoc ck c_last
      refine ⟨c', ?_⟩
      have hsum : ∑ l : Fin (k + 1), algebraMap Ω R (c' l) * π j ^ l.1 =
          (∑ l : Fin k, algebraMap Ω R (ck l) * π j ^ l.1) +
            algebraMap Ω R c_last * π j ^ k := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [c', Fin.snoc_castSucc]
        · simp [c', Fin.snoc_last]
      rw [hsum]
      have hdiff : y - ((∑ l : Fin k, algebraMap Ω R (ck l) * π j ^ l.1) +
          algebraMap Ω R c_last * π j ^ k) =
          a₀ + (r₀ - algebraMap Ω R c_last) * π j ^ k := by
        linear_combination -hab
      rw [hdiff]
      have h2 : (r₀ - algebraMap Ω R c_last) * π j ^ k ∈ P j ^ (k + 1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul hc_last (Ideal.pow_mem_pow (hπ_in j) k)
      exact (P j ^ (k + 1)).add_mem ha₀ h2
  have hex_base : ∀ i : Fin m,
      ∃ (ci : (j : Fin t) → Fin (eRam j) → Ω) (qi : R),
        e i = (∑ j : Fin t, ∑ l : Fin (eRam j),
          algebraMap Ω R (ci j l) * (ε j * π j ^ l.1)) + xα * qi := by
    intro i
    choose ci hci using fun j : Fin t ↦ hex_mod_Pe j (e i)
    have hdiff_I : e i - ∑ j : Fin t, ∑ l : Fin (eRam j),
        algebraMap Ω R (ci j l) * (ε j * π j ^ l.1) ∈ I := by
      rw [hmem_I_iff]
      intro j₀
      have hother : (∑ j : Fin t, if j = j₀ then (0 : R) else
          ∑ l : Fin (eRam j), algebraMap Ω R (ci j l) * (ε j * π j ^ l.1)) ∈ P j₀ ^ eRam j₀ := by
        refine (P j₀ ^ eRam j₀).sum_mem fun j _ ↦ ?_
        split_ifs with h
        · exact (P j₀ ^ eRam j₀).zero_mem
        · refine (P j₀ ^ eRam j₀).sum_mem fun l _ ↦ ?_
          exact (P j₀ ^ eRam j₀).mul_mem_left _
            ((P j₀ ^ eRam j₀).mul_mem_right _ (hε0 j j₀ (Ne.symm h)))
      have hsplit : (∑ j : Fin t, ∑ l : Fin (eRam j),
          algebraMap Ω R (ci j l) * (ε j * π j ^ l.1)) =
          (∑ l : Fin (eRam j₀), algebraMap Ω R (ci j₀ l) * (ε j₀ * π j₀ ^ l.1)) +
            ∑ j : Fin t, if j = j₀ then (0 : R) else
              ∑ l : Fin (eRam j), algebraMap Ω R (ci j l) * (ε j * π j ^ l.1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        conv_rhs =>
          arg 2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        simp only [↓reduceIte, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      have hself : (∑ l : Fin (eRam j₀), algebraMap Ω R (ci j₀ l) * (ε j₀ * π j₀ ^ l.1)) -
          (∑ l : Fin (eRam j₀), algebraMap Ω R (ci j₀ l) * π j₀ ^ l.1) ∈ P j₀ ^ eRam j₀ := by
        rw [← Finset.sum_sub_distrib]
        refine (P j₀ ^ eRam j₀).sum_mem fun l _ ↦ ?_
        have hfac : algebraMap Ω R (ci j₀ l) * (ε j₀ * π j₀ ^ l.1) -
            algebraMap Ω R (ci j₀ l) * π j₀ ^ l.1 =
            (algebraMap Ω R (ci j₀ l) * π j₀ ^ l.1) * (ε j₀ - 1) := by ring
        rw [hfac]
        exact (P j₀ ^ eRam j₀).mul_mem_left _ (hε1 j₀)
      have hrew : e i - ∑ j : Fin t, ∑ l : Fin (eRam j),
          algebraMap Ω R (ci j l) * (ε j * π j ^ l.1) =
          (e i - ∑ l : Fin (eRam j₀), algebraMap Ω R (ci j₀ l) * π j₀ ^ l.1) -
            ((∑ l : Fin (eRam j₀), algebraMap Ω R (ci j₀ l) * (ε j₀ * π j₀ ^ l.1)) -
              (∑ l : Fin (eRam j₀), algebraMap Ω R (ci j₀ l) * π j₀ ^ l.1)) -
            ∑ j : Fin t, if j = j₀ then (0 : R) else
              ∑ l : Fin (eRam j), algebraMap Ω R (ci j l) * (ε j * π j ^ l.1) := by
        rw [hsplit]; ring
      rw [hrew]
      exact (P j₀ ^ eRam j₀).sub_mem ((P j₀ ^ eRam j₀).sub_mem (hci j₀) hself) hother
    rw [Ideal.mem_span_singleton] at hdiff_I
    obtain ⟨qi, hqi⟩ := hdiff_I
    exact ⟨ci, qi, by linear_combination hqi⟩
  choose cBase qBase hbase using hex_base
  refine ⟨t, eRam, ε, π, sEl, wEl, zEl, qEl, uEl, cBase, qBase, heRam, huEl, ?_, ?_, ?_,
    hs_eq, hs_unit, hbase⟩
  · have hsum1 : ∑ j : Fin t, ε j - 1 ∈ I := by
      rw [hmem_I_iff]
      intro j₀
      have h1 : ∑ j : Fin t, ε j - 1 =
          (ε j₀ - 1) + ∑ j ∈ Finset.univ.erase j₀, ε j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; ring
      rw [h1]
      exact (P j₀ ^ eRam j₀).add_mem (hε1 j₀) ((P j₀ ^ eRam j₀).sum_mem fun j hj ↦
        hε0 j j₀ (Ne.symm (Finset.mem_erase.mp hj).1))
    exact Ideal.mem_span_singleton.mp hsum1
  · intro j₁ j₂ hne
    have hmul : ε j₁ * ε j₂ ∈ I := by
      rw [hmem_I_iff]
      intro j
      by_cases h1 : j = j₁
      · subst h1; exact (P j ^ eRam j).mul_mem_left _ (hε0 j₂ j hne)
      · exact (P j ^ eRam j).mul_mem_right _ (hε0 j₁ j h1)
    exact Ideal.mem_span_singleton.mp hmul
  · intro j
    have hpow : π j ^ eRam j ∈ I := by
      rw [hmem_I_iff]
      intro j'
      by_cases h1 : j' = j
      · subst h1; exact Ideal.pow_mem_pow (hπ_in j') (eRam j')
      · have hpos : 1 ≤ eRam j := heRam j
        have hpow_eq : π j ^ eRam j = π j ^ (eRam j - 1) * π j := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos]
          rw [pow_add, pow_one]
        rw [hpow_eq]
        exact (P j' ^ eRam j').mul_mem_left _ (hπ_other j j' h1)
    exact Ideal.mem_span_singleton.mp hpow

end DedekindExtract

end AlgebraicGeometry
