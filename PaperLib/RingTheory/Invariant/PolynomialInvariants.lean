/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Invariant.ChevalleyShephardTodd
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RepresentationTheory.Pseudoreflection
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.Regular
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.SymmetricAlgebra.RegularLocalRing
import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd

/-!
# The Chevalley–Shephard–Todd Theorem for Polynomial Invariant Rings

Let $K$ be a field and let $G \le \mathrm{GL}_n(K)$ be a finite subgroup acting on
$K[X_0, \dots, X_{n-1}]$ (`MvPolynomial (Fin n) K`) by linear column substitution. Building on
`PaperLib.RingTheory.Invariant.ChevalleyShephardTodd` and the symmetric-algebra regularity and
degree-comparison theory of `TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd`, this
module proves under standard Lean axioms:

1. **Dimension-$1$ finite-group theorem over arbitrary fields**: for any field $K$ (of arbitrary
   characteristic) and finite $G \le \mathrm{GL}_1(K)$, $G$ embeds into $K^\times$ and is cyclic
   of order $m = |G| \ge 1$, so $g_0 = X_0^m$ generates $K[X_0]^G$
   (`Matrix.GeneralLinearGroup.exists_basicInvariants_fin_one`,
   `Matrix.GeneralLinearGroup.chevalley_shephard_todd_fin_one`).
2. **Hypothesis-sharpness counterexamples**: dropping finiteness fails for
   $\top = \mathrm{GL}_1(\mathbb{Q})$, where $\mathbb{Q}[X_0]^\top = \bot \not\simeq
   \mathbb{Q}[X_0]$ (`Matrix.GeneralLinearGroup.fixedPoints_subalgebra_top_fin_one_rat`,
   `Matrix.GeneralLinearGroup.not_nonempty_algEquiv_mvPolynomial_top_fin_one_rat`,
   `Matrix.GeneralLinearGroup.not_exists_basicInvariants_top_fin_one_rat`); dropping
   pseudo-reflection generation fails for $G = \{\pm I_2\} \le \mathrm{GL}_2(\mathbb{Q})$
   (`Matrix.GeneralLinearGroup.not_nonempty_algEquiv_mvPolynomial_negOneSubgroupRat`).
3. **Contragredient representation bridge**: for $\rho : G \to \mathrm{GL}(V)$ and a basis $b$ of
   $V^*$, `Representation.toDualGL` intertwines $\mathrm{Sym}(V^*)^G$ with
   $K[X_0, \dots, X_{n-1}]^{\mathrm{im}(\mathrm{toDualGL})}$
   (`Representation.symmetricAlgebraInvariantsDualAlgEquiv`) and identifies matrix
   pseudo-reflections with codimension-$1$ fixed hyperplanes in $V$
   (`Representation.isPseudoReflection_toDualGL_iff`,
   `Representation.isPseudoReflectionGroup_range_toDualGL_iff`).
4. **Full Chevalley and Shephard–Todd theorems and equivalences**: Chevalley's forward existence
   of $n$ homogeneous basic invariants
   (`Matrix.GeneralLinearGroup.chevalley_exists_homogeneous_basicInvariants_of_invertible`,
   `Matrix.GeneralLinearGroup.chevalley_exists_homogeneous_basicInvariants`), the Shephard–Todd
   converse (`Matrix.GeneralLinearGroup.shephard_todd_isPseudoReflectionGroup`), and the full
   matrix and coordinate-free equivalences
   (`Matrix.GeneralLinearGroup.chevalley_shephard_todd_iff_exists_basicInvariants`,
   `Matrix.GeneralLinearGroup.chevalley_shephard_todd_iff_nonempty_algEquiv`,
   `Matrix.GeneralLinearGroup.chevalley_shephard_todd_iff_exists_algEquiv`,
   `Representation.chevalley_shephard_todd_iff`,
   `Representation.chevalley_shephard_todd_iff_exists_algEquiv`).

## Main declarations

* `Matrix.GeneralLinearGroup.exists_basicInvariants_fin_one`,
  `Matrix.GeneralLinearGroup.chevalley_shephard_todd_fin_one`
* `Matrix.GeneralLinearGroup.fixedPoints_subalgebra_top_fin_one_rat`,
  `Matrix.GeneralLinearGroup.not_nonempty_algEquiv_mvPolynomial_top_fin_one_rat`,
  `Matrix.GeneralLinearGroup.not_exists_basicInvariants_top_fin_one_rat`,
  `Matrix.GeneralLinearGroup.not_nonempty_algEquiv_mvPolynomial_negOneSubgroupRat`
* `Representation.toDualGL`, `Representation.toDualGL_def`, `Representation.coe_toDualGL_apply`,
  `Representation.ker_toDualGL`, `Representation.equivMvPolynomial_symmetricAlgebra_dual`,
  `Representation.symmetricAlgebraInvariantsDualAlgEquiv`,
  `Representation.isPseudoReflection_toDualGL_iff`,
  `Representation.isPseudoReflectionGroup_range_toDualGL_iff`,
  `Representation.isPseudoReflectionGroup_range_toDualGL_iff_of_injective`
* `Matrix.GeneralLinearGroup.chevalley_exists_homogeneous_basicInvariants_of_invertible`,
  `Matrix.GeneralLinearGroup.chevalley_exists_homogeneous_basicInvariants`,
  `Matrix.GeneralLinearGroup.shephard_todd_isPseudoReflectionGroup`,
  `Matrix.GeneralLinearGroup.chevalley_shephard_todd_iff_exists_basicInvariants`,
  `Matrix.GeneralLinearGroup.chevalley_shephard_todd_iff_nonempty_algEquiv`,
  `Matrix.GeneralLinearGroup.chevalley_shephard_todd_iff_exists_algEquiv`,
  `Representation.chevalley_shephard_todd_iff`,
  `Representation.chevalley_shephard_todd_iff_exists_algEquiv`

## Source correspondence

* C. Chevalley, *Invariants of finite groups generated by reflections*, Amer. J. Math. **77**
  (1955), 778–782, Theorem (a).
* G. C. Shephard and J. A. Todd, *Finite unitary reflection groups*, Canad. J. Math. **6** (1954),
  274–304, Theorem 5.1.
* N. Bourbaki, *Groupes et algèbres de Lie*, Ch. V, §5, no. 5, Théorème 4 (1968).
* D. J. Benson, *Polynomial Invariants of Finite Groups*, Cambridge Univ. Press (1993),
  Theorem 7.2.1.
-/

public section

open MvPolynomial

namespace Matrix.GeneralLinearGroup

/-! ### 1. Finite Subgroups in Dimension $n = 1$ over Arbitrary Fields -/

section DimensionOne
variable {K : Type*} [Field K]

private def entryZeroZeroHom (G : Subgroup (Matrix.GeneralLinearGroup (Fin 1) K)) : G →* K where
  toFun g := ((g : Matrix.GeneralLinearGroup (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0
  map_one' := rfl
  map_mul' g₁ g₂ := by
    change (((g₁ : Matrix.GeneralLinearGroup (Fin 1) K) *
      (g₂ : Matrix.GeneralLinearGroup (Fin 1) K) : Matrix.GeneralLinearGroup (Fin 1) K) :
      Matrix (Fin 1) (Fin 1) K) 0 0 = _
    simp [Matrix.mul_apply]

private lemma injective_entryZeroZeroHom (G : Subgroup (Matrix.GeneralLinearGroup (Fin 1) K)) :
    Function.Injective (entryZeroZeroHom G) := by
  intro g₁ g₂ h; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h

private lemma finsupp_fin_one_eq_single (d : Fin 1 →₀ ℕ) : d = Finsupp.single 0 (d 0) := by
  ext; simp

private lemma smul_fin_one_monomial (A : Matrix.GeneralLinearGroup (Fin 1) K) (r : ℕ) (c : K) :
    A • MvPolynomial.monomial (Finsupp.single (0 : Fin 1) r) c =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) r)
        ((((A : Matrix (Fin 1) (Fin 1) K) 0 0) ^ r) * c) := by
  have hmon : MvPolynomial.monomial (Finsupp.single (0 : Fin 1) r) c =
      MvPolynomial.C c * (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ r := by
    rw [MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [hmon, MvPolynomial.generalLinearGroup_smul_def, map_mul, map_pow,
    MvPolynomial.generalLinearAlgHom_C, MvPolynomial.generalLinearAlgHom_X, Fin.sum_univ_one,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_pow, ← map_pow, ← mul_assoc,
    ← MvPolynomial.C_mul, mul_comm c, MvPolynomial.C_mul_X_pow_eq_monomial]

private lemma coeff_smul_fin_one (A : Matrix.GeneralLinearGroup (Fin 1) K)
    (f : MvPolynomial (Fin 1) K) (d : Fin 1 →₀ ℕ) :
    (A • f).coeff d = ((A : Matrix (Fin 1) (Fin 1) K) 0 0) ^ (d 0) * f.coeff d := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [MvPolynomial.generalLinearGroup_smul_def, map_sum, MvPolynomial.coeff_sum]
  have hterm (e : Fin 1 →₀ ℕ) :
      (MvPolynomial.generalLinearAlgHom A (MvPolynomial.monomial e (f.coeff e))).coeff d =
        if e = d then ((A : Matrix (Fin 1) (Fin 1) K) 0 0) ^ (d 0) * f.coeff d else 0 := by
    conv_lhs => rw [finsupp_fin_one_eq_single e, ← MvPolynomial.generalLinearGroup_smul_def,
      smul_fin_one_monomial, ← finsupp_fin_one_eq_single e]
    rw [MvPolynomial.coeff_monomial]; split_ifs with hed <;> [subst hed; skip] <;> rfl
  simp_rw [hterm]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_ite_eq' f.support d]; simp [hd]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero]
    · exact fun e he ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hd (h ▸ he))

private lemma algebraicIndependent_X_pow_fin_one {m : ℕ} (hm : 0 < m) :
    AlgebraicIndependent K (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m) := by
  refine (algebraicIndependent_iff_injective_aeval (R := K)
    (x := fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m)).mpr ?_
  set ψ := MvPolynomial.aeval (R := K)
    (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m)
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hterm (e : Fin 1 →₀ ℕ) (c : K) : ψ (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) (m * e 0)) c := by
    conv_lhs => rw [finsupp_fin_one_eq_single e, ← MvPolynomial.C_mul_X_pow_eq_monomial]
    rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
      ← pow_mul, MvPolynomial.C_mul_X_pow_eq_monomial]
  ext d
  change P.coeff d = 0
  rw [finsupp_fin_one_eq_single d]
  have hcoeff : (ψ P).coeff (Finsupp.single (0 : Fin 1) (m * d 0)) = 0 := by rw [hP]; rfl
  classical
  conv_lhs at hcoeff => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hcoeff_term (e : Fin 1 →₀ ℕ) :
      (ψ (MvPolynomial.monomial e (P.coeff e))).coeff (Finsupp.single (0 : Fin 1) (m * d 0)) =
        if e = Finsupp.single 0 (d 0) then P.coeff (Finsupp.single 0 (d 0)) else 0 := by
    rw [hterm, MvPolynomial.coeff_monomial]
    have heq : Finsupp.single (0 : Fin 1) (m * e 0) = Finsupp.single 0 (m * d 0) ↔
        e = Finsupp.single 0 (d 0) := by
      rw [(Finsupp.single_injective (0 : Fin 1)).eq_iff, mul_eq_mul_left_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by rw [h, Finsupp.single_eq_same])⟩
      rcases h with h0 | hm0; · rw [finsupp_fin_one_eq_single e, h0]
      · omega
    split_ifs with h1 h2 h2
    · rw [h2]
    · exact False.elim (h2 (heq.mp h1))
    · exact False.elim (h1 (heq.mpr h2))
    · rfl
  simp_rw [hcoeff_term] at hcoeff
  by_cases hd : Finsupp.single (0 : Fin 1) (d 0) ∈ P.support
  · rwa [Finset.sum_ite_eq' P.support, ite_eq_left_iff.mpr fun h ↦ False.elim (h hd)] at hcoeff
  · exact MvPolynomial.notMem_support_iff.mp hd

private lemma zpow_smul_eq_of_smul_eq {M α : Type*} [Group M] [MulAction M α]
    {g : M} {x : α} (hg : g • x = x) (k : ℤ) : (g ^ k) • x = x := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, hg]
  | negSucc n =>
    rw [zpow_negSucc, inv_smul_eq_iff]; symm
    induction n with
    | zero => simpa using hg
    | succ n ih => rw [pow_succ', mul_smul, ih, hg]

/-- Over any field $K$ (of arbitrary characteristic), for every finite subgroup
$G \le \mathrm{GL}_1(K)$, the polynomial $g_0 = X_0^{|G|}$ forms a singleton algebraically
independent system of homogeneous invariants generating $K[X_0]^G$. -/
theorem exists_basicInvariants_fin_one
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 1) K)) [Finite G] :
    ∃ g : Fin 1 → MvPolynomial (Fin 1) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin 1, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin 1) K) G =
        Algebra.adjoin K (Set.range g) := by
  have hcyc : IsCyclic G :=
    isCyclic_of_injective_ringHom (entryZeroZeroHom G) (injective_entryZeroZeroHom G)
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_ofOrder_eq_natCard
  set m := Nat.card G
  have hzpow : Subgroup.zpowers g₀ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg₀])
  set ζ : K := entryZeroZeroHom G g₀
  have hζ_ord : orderOf ζ = m :=
    (orderOf_injective (entryZeroZeroHom G) (injective_entryZeroZeroHom G) g₀).trans hg₀
  let g : Fin 1 → MvPolynomial (Fin 1) K := fun _ ↦ MvPolynomial.X 0 ^ m
  refine ⟨g, algebraicIndependent_X_pow_fin_one Nat.card_pos, fun i ↦ ?_, ?_⟩
  · have hhom : (g i).IsHomogeneous m := by
      simpa only [g, one_mul] using (MvPolynomial.isHomogeneous_X K (0 : Fin 1)).pow m
    have hne : g i ≠ 0 := pow_ne_zero m (MvPolynomial.X_ne_zero 0)
    rwa [hhom.totalDegree hne]
  · apply le_antisymm
    · intro f hf
      have hfix : (g₀ : Matrix.GeneralLinearGroup (Fin 1) K) • f = f :=
        FixedPoints.mem_subalgebra.mp hf g₀
      classical
      rw [f.as_sum]
      refine Subalgebra.sum_mem _ fun d hd ↦ ?_
      have hc_ne : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hcoeff := congrArg (fun p ↦ p.coeff d) hfix
      rw [coeff_smul_fin_one] at hcoeff
      have hζd : ζ ^ (d 0) = 1 := by
        have hsub : (ζ ^ (d 0) - 1) * f.coeff d = 0 := by
          rw [sub_mul, one_mul, sub_eq_zero]; exact hcoeff
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hc_ne)
      obtain ⟨q, hq⟩ := orderOf_dvd_iff_pow_eq_one.mpr hζd
      rw [hζ_ord] at hq
      rw [finsupp_fin_one_eq_single d, hq, ← MvPolynomial.C_mul_X_pow_eq_monomial, pow_mul,
        ← MvPolynomial.algebraMap_eq]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self (0 : Fin 1))) q)
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, FixedPoints.mem_subalgebra]
      intro h
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzpow.symm ▸ Subgroup.mem_top h)
      have hg0_fix : g₀ • g i = g i := by
        change (g₀ : Matrix.GeneralLinearGroup (Fin 1) K) •
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m) = MvPolynomial.X 0 ^ m
        have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 1) m) 1 := by
          rw [← MvPolynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
        rw [h1, smul_fin_one_monomial]
        have hpow : (((g₀ : Matrix.GeneralLinearGroup (Fin 1) K) :
            Matrix (Fin 1) (Fin 1) K) 0 0) ^ m = 1 := by
          change ζ ^ m = 1; rw [← hζ_ord, pow_orderOf_eq_one]
        rw [hpow, one_mul]
      exact zpow_smul_eq_of_smul_eq hg0_fix k

/-- **Chevalley–Shephard–Todd equivalence in dimension $n = 1$** over an arbitrary field $K$: for
every finite subgroup $G \le \mathrm{GL}_1(K)$, both existence of homogeneous basic invariants and
the pseudo-reflection group property hold unconditionally. -/
theorem chevalley_shephard_todd_fin_one
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 1) K)) [Finite G] :
    (∃ g : Fin 1 → MvPolynomial (Fin 1) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin 1, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin 1) K) G =
        Algebra.adjoin K (Set.range g)) ↔
      IsPseudoReflectionGroup G :=
  ⟨fun _ ↦ isPseudoReflectionGroup_fin_one G, fun _ ↦ exists_basicInvariants_fin_one G⟩

end DimensionOne

/-! ### 2. Hypothesis-Sharpness Counterexamples -/

section Sharpness

private def twoGL1Rat : Matrix.GeneralLinearGroup (Fin 1) ℚ :=
  Units.mk ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))
    ((2⁻¹ : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))
    (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; norm_num [Matrix.mul_apply])
    (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; norm_num [Matrix.mul_apply])

/-- For the infinite pseudo-reflection group $\top = \mathrm{GL}_1(\mathbb{Q})$, scaling by
$2 \in \mathbb{Q}^\times$ forces every invariant polynomial in $\mathbb{Q}[X_0]$ to be constant,
so $\mathbb{Q}[X_0]^{\mathrm{GL}_1(\mathbb{Q})} = \bot$. -/
theorem fixedPoints_subalgebra_top_fin_one_rat :
    FixedPoints.subalgebra ℚ (MvPolynomial (Fin 1) ℚ)
      (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℚ)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have hfix : twoGL1Rat • f = f :=
    FixedPoints.mem_subalgebra.mp hf ⟨twoGL1Rat, Subgroup.mem_top _⟩
  have h00 : (twoGL1Rat : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 2 := by simp [twoGL1Rat]
  rw [Algebra.mem_bot]
  refine ⟨f.coeff 0, ?_⟩
  ext d
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hd0 h.symm)]
    have hd_pos : d 0 ≠ 0 := fun h0 ↦
      hd0 (by rw [finsupp_fin_one_eq_single d, h0, Finsupp.single_zero])
    have hcoeff := congrArg (fun p ↦ p.coeff d) hfix
    rw [coeff_smul_fin_one, h00] at hcoeff
    have hpow_gt : (1 : ℚ) < (2 : ℚ) ^ (d 0) := one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hd_pos
    have hsub : ((2 : ℚ) ^ (d 0) - 1) * f.coeff d = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]; exact hcoeff
    exact ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hpow_gt.ne')).symm

/-- **Infinite-group sharpness counterexample (isomorphism form)**: although
$\top = \mathrm{GL}_1(\mathbb{Q})$ is a pseudo-reflection group in characteristic zero, its
invariant ring $\mathbb{Q}[X_0]^\top = \bot$ is not isomorphic as a $\mathbb{Q}$-algebra to
$\mathbb{Q}[X_0]$. -/
theorem not_nonempty_algEquiv_mvPolynomial_top_fin_one_rat :
    ¬ Nonempty (FixedPoints.subalgebra ℚ (MvPolynomial (Fin 1) ℚ)
      (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℚ)) ≃ₐ[ℚ]
      MvPolynomial (Fin 1) ℚ) := by
  rintro ⟨e⟩
  let e' : (⊥ : Subalgebra ℚ (MvPolynomial (Fin 1) ℚ)) ≃ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
    (Subalgebra.equivOfEq _ _ fixedPoints_subalgebra_top_fin_one_rat.symm).trans e
  obtain ⟨x, hx⟩ := e'.surjective (MvPolynomial.X 0)
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp x.2
  rw [show x = algebraMap ℚ (⊥ : Subalgebra ℚ (MvPolynomial (Fin 1) ℚ)) c from
    Subtype.ext hc.symm, AlgEquiv.commutes] at hx
  have hdeg := congrArg MvPolynomial.totalDegree hx
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at hdeg
  exact zero_ne_one hdeg

/-- **Infinite-group sharpness counterexample (basic-invariants form)**: although
$\top = \mathrm{GL}_1(\mathbb{Q})$ satisfies `IsPseudoReflectionGroup ⊤` and `CharZero ℚ`, there
exists no algebraically independent singleton generating $\mathbb{Q}[X_0]^\top$. -/
theorem not_exists_basicInvariants_top_fin_one_rat :
    ¬ ∃ g : Fin 1 → MvPolynomial (Fin 1) ℚ,
      AlgebraicIndependent ℚ g ∧
      FixedPoints.subalgebra ℚ (MvPolynomial (Fin 1) ℚ)
        (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℚ)) =
        Algebra.adjoin ℚ (Set.range g) := by
  rintro ⟨g, hg_ind, hg_eq⟩
  exact not_nonempty_algEquiv_mvPolynomial_top_fin_one_rat
    ⟨fixedPointsSubalgebraAlgEquiv _ hg_ind hg_eq⟩

/-- **Non-reflection sharpness counterexample (isomorphism form)**: for the finite subgroup
$G = \{I_2, -I_2\} \le \mathrm{GL}_2(\mathbb{Q})$ (`negOneSubgroupRat`), which is not generated by
pseudo-reflections, the invariant subalgebra $\mathbb{Q}[X_0, X_1]^G$ is not isomorphic as a
$\mathbb{Q}$-algebra to $\mathbb{Q}[X_0, X_1]$. -/
theorem not_nonempty_algEquiv_mvPolynomial_negOneSubgroupRat :
    ¬ Nonempty (FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ)
      negOneSubgroupRat ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) := by
  rintro ⟨e⟩
  exact Ring.not_nonempty_algEquiv_quadricConeSubalgebra_mvPolynomial
    ⟨(Subalgebra.equivOfEq _ _ fixedPoints_subalgebra_negOneSubgroupRat.symm).trans e⟩

end Sharpness

end Matrix.GeneralLinearGroup

/-! ### 3. Coordinate-Free Contragredient Matrix Bridge -/

namespace Representation

section ToDualGL
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V] {n : ℕ}

/-- Given a linear representation $\rho : G \to \mathrm{GL}(V)$ over a field $K$ and a basis
$b : \mathrm{Fin}\, n \to V^*$ of the dual space $V^*$, `toDualGL ρ b` is the induced matrix group
homomorphism $G \to \mathrm{GL}_n(K)$ representing the contragredient action $\rho^*$ in $b$. -/
noncomputable def toDualGL (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) :
    G →* Matrix.GeneralLinearGroup (Fin n) K :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp ρ.dual.asGroupHom

/-- Explicit unfolding of `Representation.toDualGL`. -/
theorem toDualGL_def (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) :
    ρ.toDualGL b =
      (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp ρ.dual.asGroupHom := by
  rfl

/-- Underlying $n \times n$ matrix of `ρ.toDualGL b g` equals
`LinearMap.toMatrixAlgEquiv b (ρ.dual g)`. -/
@[simp, grind =]
theorem coe_toDualGL_apply (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) (g : G) :
    ((ρ.toDualGL b g : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      LinearMap.toMatrixAlgEquiv b (ρ.dual g) := by
  rfl

/-- The kernel of `ρ.toDualGL b` coincides with the kernel of `ρ`. -/
@[simp]
theorem ker_toDualGL (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) :
    (ρ.toDualGL b).ker = ρ.ker := by
  ext g
  simp only [MonoidHom.mem_ker, Units.ext_iff, coe_toDualGL_apply, Units.val_one,
    map_eq_one_iff _ (LinearMap.toMatrixAlgEquiv b).injective, dual_apply_eq_one_iff]

/-- Under `SymmetricAlgebra.equivMvPolynomial b`, the contragredient action of $g \in G$ on
$\mathrm{Sym}(V^*)$ corresponds to linear column substitution by `ρ.toDualGL b g` on
$K[X_0, \dots, X_{n-1}]$. -/
theorem equivMvPolynomial_symmetricAlgebra_dual (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) (g : G)
    (p : SymmetricAlgebra K (Module.Dual K V)) :
    SymmetricAlgebra.equivMvPolynomial b (ρ.dual.symmetricAlgebra g p) =
      ρ.toDualGL b g • SymmetricAlgebra.equivMvPolynomial b p := by
  rw [symmetricAlgebra_apply]
  have heq : (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.comp
      (SymmetricAlgebra.map K (ρ.dual g)) =
      (MvPolynomial.generalLinearAlgHom (ρ.toDualGL b g)).comp
        (SymmetricAlgebra.equivMvPolynomial b).toAlgHom := by
    refine SymmetricAlgebra.algHom_ext (b.ext fun j ↦ ?_)
    change SymmetricAlgebra.equivMvPolynomial b
        (SymmetricAlgebra.map K (ρ.dual g) (SymmetricAlgebra.ι K _ (b j))) =
      MvPolynomial.generalLinearAlgHom (ρ.toDualGL b g)
        (SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι K _ (b j)))
    rw [SymmetricAlgebra.map_apply_ι, SymmetricAlgebra.equivMvPolynomial_ι_apply,
      MvPolynomial.generalLinearAlgHom_X, coe_toDualGL_apply]
    conv_lhs => rw [← b.sum_repr (ρ.dual g (b j))]
    simp [LinearMap.toMatrixAlgEquiv_apply]
  exact AlgHom.congr_fun heq p

private lemma mem_fixedPoints_range_toDualGL_iff (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V))
    (p : SymmetricAlgebra K (Module.Dual K V)) :
    SymmetricAlgebra.equivMvPolynomial b p ∈
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) (ρ.toDualGL b).range ↔
      p ∈ ρ.dual.symmetricAlgebraInvariants := by
  rw [FixedPoints.mem_subalgebra, mem_symmetricAlgebraInvariants]
  refine ⟨fun h g ↦ (SymmetricAlgebra.equivMvPolynomial b).injective ?_, fun h A ↦ ?_⟩
  · rw [equivMvPolynomial_symmetricAlgebra_dual]
    exact h ⟨ρ.toDualGL b g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩
  · obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp A.2
    change A.1 • SymmetricAlgebra.equivMvPolynomial b p = _
    rw [← hg, ← equivMvPolynomial_symmetricAlgebra_dual, h g]

/-- The basis-induced $K$-algebra isomorphism
$\mathrm{Sym}(V^*)^G \simeq_K K[X_0, \dots, X_{n-1}]^{\mathrm{im}(\mathrm{toDualGL})}$. -/
noncomputable def symmetricAlgebraInvariantsDualAlgEquiv (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) :
    ρ.dual.symmetricAlgebraInvariants ≃ₐ[K]
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) (ρ.toDualGL b).range :=
  AlgEquiv.ofAlgHom
    (((SymmetricAlgebra.equivMvPolynomial b).toAlgHom.comp
      ρ.dual.symmetricAlgebraInvariants.val).codRestrict _ fun x ↦
      (mem_fixedPoints_range_toDualGL_iff ρ b x.1).mpr x.2)
    (((SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom.comp
      (Subalgebra.val _)).codRestrict _ fun y ↦ by
      have hy := y.2
      rw [← (SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply y.1,
        mem_fixedPoints_range_toDualGL_iff] at hy
      exact hy)
    (AlgHom.ext fun y ↦ Subtype.ext ((SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply y.1))
    (AlgHom.ext fun x ↦ Subtype.ext ((SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply x.1))

/-- Forward action of `Representation.symmetricAlgebraInvariantsDualAlgEquiv` agrees with
`SymmetricAlgebra.equivMvPolynomial b`. -/
@[simp]
theorem coe_symmetricAlgebraInvariantsDualAlgEquiv_apply (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V))
    (x : ρ.dual.symmetricAlgebraInvariants) :
    (symmetricAlgebraInvariantsDualAlgEquiv ρ b x : MvPolynomial (Fin n) K) =
      SymmetricAlgebra.equivMvPolynomial b x := by
  rfl

/-- Inverse action of `Representation.symmetricAlgebraInvariantsDualAlgEquiv` agrees with
`(SymmetricAlgebra.equivMvPolynomial b).symm`. -/
@[simp]
theorem coe_symmetricAlgebraInvariantsDualAlgEquiv_symm_apply (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V))
    (y : FixedPoints.subalgebra K (MvPolynomial (Fin n) K) (ρ.toDualGL b).range) :
    ((symmetricAlgebraInvariantsDualAlgEquiv ρ b).symm y :
      SymmetricAlgebra K (Module.Dual K V)) =
      (SymmetricAlgebra.equivMvPolynomial b).symm y := by
  rfl

/-- For every $g \in G$, `ρ.toDualGL b g` is a pseudo-reflection in $\mathrm{GL}_n(K)$ if and only
if the fixed subspace of $\rho(g)$ in $V$ has codimension $1$. -/
theorem isPseudoReflection_toDualGL_iff (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) (g : G) :
    Matrix.GeneralLinearGroup.IsPseudoReflection (ρ.toDualGL b g) ↔
      Module.finrank K (V ⧸ (ρ g).fixedSubmodule) = 1 := by
  rw [Matrix.GeneralLinearGroup.isPseudoReflection_iff, coe_toDualGL_apply]
  have hmat : LinearMap.toMatrixAlgEquiv b (ρ.dual g) - 1 =
      LinearMap.toMatrix b b (ρ.dual g - LinearMap.id) := by
    rw [← LinearMap.toMatrixAlgEquiv_id b, ← map_sub]; rfl
  have hquot : Module.finrank K (LinearMap.range (ρ.dual g - LinearMap.id)) =
      Module.finrank K (Module.Dual K V ⧸ LinearMap.ker (ρ.dual g - LinearMap.id)) :=
    (LinearMap.quotKerEquivRange (ρ.dual g - LinearMap.id)).symm.finrank_eq
  rw [hmat, Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix, hquot,
    ← LinearMap.fixedSubmodule_eq_ker, ρ.finrank_quotient_fixedSubmodule_dual]

/-- The matrix image `(ρ.toDualGL b).range` is a pseudo-reflection group in $\mathrm{GL}_n(K)$ if
and only if `ρ.pseudoreflectionSubgroup` together with `ρ.ker` generates $G$. -/
theorem isPseudoReflectionGroup_range_toDualGL_iff (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) :
    Matrix.GeneralLinearGroup.IsPseudoReflectionGroup (ρ.toDualGL b).range ↔
      ρ.pseudoreflectionSubgroup ⊔ ρ.ker = ⊤ := by
  rw [Matrix.GeneralLinearGroup.isPseudoReflectionGroup_iff]
  have hset : {A : Matrix.GeneralLinearGroup (Fin n) K |
      A ∈ (ρ.toDualGL b).range ∧ Matrix.GeneralLinearGroup.IsPseudoReflection A} =
      (ρ.toDualGL b) '' {g : G | Module.finrank K (V ⧸ (ρ g).fixedSubmodule) = 1} := by
    ext A
    simp only [Set.mem_ofPred_eq, MonoidHom.mem_range, Set.mem_image]
    refine ⟨fun ⟨⟨g, hg⟩, hA⟩ ↦ ⟨g, ?_, hg⟩, fun ⟨g, hg, hA⟩ ↦ ⟨⟨g, hA⟩, ?_⟩⟩
    · subst hg; exact (ρ.isPseudoReflection_toDualGL_iff b g).mp hA
    · subst hA; exact (ρ.isPseudoReflection_toDualGL_iff b g).mpr hg
  have hmap_ker : (ρ.toDualGL b).ker.map (ρ.toDualGL b) = ⊥ :=
    eq_bot_iff.mpr (by rintro _ ⟨x, hx, rfl⟩; exact Subgroup.mem_bot.mpr hx)
  rw [hset, ← MonoidHom.map_closure, ← pseudoreflectionSubgroup_def, ← ker_toDualGL ρ b]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Subgroup.comap_map_eq, h, MonoidHom.range_eq_map, Subgroup.comap_map_eq, top_sup_eq]
  · rw [MonoidHom.range_eq_map, ← h, Subgroup.map_sup, hmap_ker, sup_bot_eq]

/-- When $\rho$ is faithful (`Function.Injective ρ`), `(ρ.toDualGL b).range` is a
pseudo-reflection group in $\mathrm{GL}_n(K)$ if and only if $G$ is generated by its
pseudo-reflections (`ρ.pseudoreflectionSubgroup = ⊤`). -/
theorem isPseudoReflectionGroup_range_toDualGL_iff_of_injective (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) (hfaith : Function.Injective ρ) :
    Matrix.GeneralLinearGroup.IsPseudoReflectionGroup (ρ.toDualGL b).range ↔
      ρ.pseudoreflectionSubgroup = ⊤ := by
  have hker : ρ.ker = ⊥ :=
    eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (hfaith (hg.trans (map_one ρ).symm))
  rw [isPseudoReflectionGroup_range_toDualGL_iff, hker, sup_bot_eq]

end ToDualGL

end Representation

/-! ### 4. The Chevalley and Shephard–Todd Theorems and Full Equivalences -/

namespace Matrix.GeneralLinearGroup

section ChevalleyShephardTodd
variable {K : Type*} [Field K] {n : ℕ}

private noncomputable def contragredientSubgroupRep
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Representation K G (Fin n → K) where
  toFun g := Matrix.toLin' ((((g⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix (Fin n) (Fin n) K).transpose)
  map_one' := by simp [Matrix.toLin'_one]; rfl
  map_mul' g₁ g₂ := by
    have h₁ : (g₁ * g₂)⁻¹ = g₂⁻¹ * g₁⁻¹ := _root_.mul_inv_rev g₁ g₂
    have hinv : ((((g₁ * g₂)⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K).transpose =
        ((((g₁⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K).transpose) *
        ((((g₂⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K).transpose) := by
      rw [h₁, Subgroup.coe_mul, Units.val_mul, Matrix.transpose_mul]
    rw [hinv, Matrix.toLin'_mul]; rfl

private lemma injective_contragredientSubgroupRep
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Function.Injective (contragredientSubgroupRep G) := by
  intro g₁ g₂ h
  have hmat : ((((g₁⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K).transpose) =
      ((((g₂⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K).transpose) := Matrix.toLin'.injective h
  have hval : (((g₁⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) =
      (((g₂⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := Matrix.transpose_injective hmat
  exact inv_injective (Subtype.ext (Units.ext hval))

private lemma toDualGL_contragredientSubgroupRep
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (contragredientSubgroupRep G).toDualGL (Pi.basisFun K (Fin n)).dualBasis = G.subtype := by
  ext g k j
  rw [Representation.coe_toDualGL_apply, LinearMap.toMatrixAlgEquiv_apply,
    Module.Basis.dualBasis_repr, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply]
  change ((Pi.basisFun K (Fin n)).dualBasis j)
    (Matrix.toLin' (((((g⁻¹)⁻¹ : G) : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K).transpose) (Pi.basisFun K (Fin n) k)) =
    ((g : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) k j
  rw [inv_inv, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    Module.Basis.dualBasis_apply, Pi.basisFun_repr]
  rfl

private lemma range_toDualGL_contragredientSubgroupRep
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    ((contragredientSubgroupRep G).toDualGL (Pi.basisFun K (Fin n)).dualBasis).range = G := by
  rw [toDualGL_contragredientSubgroupRep, Subgroup.range_subtype]

private lemma fixedPoints_subalgebra_congr
    {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (h : H₁ = H₂) :
    FixedPoints.subalgebra K (MvPolynomial (Fin n) K) H₁ =
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) H₂ := by
  subst h; rfl

/-- **Chevalley's theorem (nonmodular form)**: for any finite pseudo-reflection subgroup
$G \le \mathrm{GL}_n(K)$ whose order $|G|$ is invertible in $K$, there exist $n$ algebraically
independent homogeneous polynomials $g_0, \dots, g_{n-1} \in K[X_0, \dots, X_{n-1}]$ generating
$K[X_0, \dots, X_{n-1}]^G$. -/
theorem chevalley_exists_homogeneous_basicInvariants_of_invertible
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    [Invertible (Nat.card G : K)] (hG : IsPseudoReflectionGroup G) :
    ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g) := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Invertible (Fintype.card G : K) :=
    Invertible.copy (inferInstance : Invertible (Nat.card G : K)) _
      (by rw [Nat.card_eq_fintype_card])
  let ρ := contragredientSubgroupRep G
  let b := (Pi.basisFun K (Fin n)).dualBasis
  have htop : ρ.pseudoreflectionSubgroup = ⊤ := by
    rwa [← ρ.isPseudoReflectionGroup_range_toDualGL_iff_of_injective b
      (injective_contragredientSubgroupRep G), range_toDualGL_contragredientSubgroupRep]
  obtain ⟨f, hf, hbij⟩ :=
    ρ.exists_bijective_aeval_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_eq_top
      htop
  let eIdx : Fin n ≃ Fin (Module.finrank K (Fin n → K)) :=
    finCongr (Module.finrank_fin_fun K).symm
  let ψ : ρ.dual.symmetricAlgebraInvariants ≃ₐ[K]
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
    (ρ.symmetricAlgebraInvariantsDualAlgEquiv b).trans
      (Subalgebra.equivOfEq _ _
        (fixedPoints_subalgebra_congr (range_toDualGL_contragredientSubgroupRep G)))
  let gSub : Fin n → FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G := fun i ↦ ψ (f (eIdx i))
  let g : Fin n → MvPolynomial (Fin n) K := fun i ↦ (gSub i : MvPolynomial (Fin n) K)
  have haeval_sub : MvPolynomial.aeval (R := K) gSub =
      ψ.toAlgHom.comp ((MvPolynomial.aeval (R := K) f).comp (MvPolynomial.rename eIdx)) := by
    ext i; simp [gSub]
  have hbij_sub : Function.Bijective (MvPolynomial.aeval (R := K) gSub) := by
    rw [haeval_sub]
    exact ψ.bijective.comp (hbij.comp (MvPolynomial.renameEquiv K eIdx).bijective)
  have haeval_coe : MvPolynomial.aeval (R := K) g =
      (FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G).val.comp
        (MvPolynomial.aeval (R := K) gSub) := by ext i; simp [g]
  have hg_ind : AlgebraicIndependent K g := by
    rw [algebraicIndependent_iff_injective_aeval, haeval_coe]
    exact Subtype.val_injective.comp hbij_sub.injective
  refine ⟨g, hg_ind, fun i ↦ ?_, ?_⟩
  · obtain ⟨d, _, hd⟩ := hf (eIdx i)
    have hgi : g i = SymmetricAlgebra.equivMvPolynomial b
        (f (eIdx i) : SymmetricAlgebra K (Module.Dual K (Fin n → K))) := rfl
    have hhom : (g i).IsHomogeneous d := by
      rw [hgi, SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff]; exact hd
    have hne : g i ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero i
      (hg_ind ((MvPolynomial.aeval_X g i).trans (h0.trans (map_zero _).symm)))
    rwa [hhom.totalDegree hne]
  · rw [← MvPolynomial.aeval_range, haeval_coe]
    ext p
    simp only [AlgHom.mem_range, AlgHom.comp_apply, Subalgebra.coe_val]
    refine ⟨fun hp ↦ ?_, fun ⟨P, hP⟩ ↦ hP ▸ (MvPolynomial.aeval (R := K) gSub P).2⟩
    obtain ⟨P, hP⟩ := hbij_sub.surjective ⟨p, hp⟩
    exact ⟨P, congrArg Subtype.val hP⟩

/-- **Chevalley's theorem (1955)**: over a field $K$ of characteristic zero, if
$G \le \mathrm{GL}_n(K)$ is a finite pseudo-reflection group, then $K[X_0, \dots, X_{n-1}]^G$ is
generated over $K$ by $n$ algebraically independent homogeneous polynomials. -/
theorem chevalley_exists_homogeneous_basicInvariants [CharZero K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (hG : IsPseudoReflectionGroup G) :
    ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g) := by
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact chevalley_exists_homogeneous_basicInvariants_of_invertible G hG

/-- **Shephard–Todd converse theorem (1954)**: over a field $K$ of characteristic zero, if
$G \le \mathrm{GL}_n(K)$ is a finite subgroup whose invariant subalgebra
$K[X_0, \dots, X_{n-1}]^G$ is isomorphic as a $K$-algebra to a polynomial ring
$K[Y_0, \dots, Y_{m-1}]$, then $G$ is generated by its pseudo-reflections. -/
theorem shephard_todd_isPseudoReflectionGroup [CharZero K] {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (hpoly : Nonempty (FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G ≃ₐ[K]
      MvPolynomial (Fin m) K)) :
    IsPseudoReflectionGroup G := by
  obtain ⟨e⟩ := hpoly
  let ρ := contragredientSubgroupRep G
  let b := (Pi.basisFun K (Fin n)).dualBasis
  let ψ : ρ.dual.symmetricAlgebraInvariants ≃ₐ[K] MvPolynomial (Fin m) K :=
    ((ρ.symmetricAlgebraInvariantsDualAlgEquiv b).trans
      (Subalgebra.equivOfEq _ _
        (fixedPoints_subalgebra_congr (range_toDualGL_contragredientSubgroupRep G)))).trans e
  have _ : IsRegularRing ρ.dual.symmetricAlgebraInvariants :=
    IsRegularRing.of_ringEquiv ψ.symm.toRingEquiv
  have _ := IsRegularRing.isRegularLocalRing_localization
    ((HomogeneousIdeal.irrelevant
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule K
        (Module.Dual K (Fin n → K)))).toIdeal.under ρ.dual.symmetricAlgebraInvariants)
  obtain ⟨f, hf, hbij⟩ :=
    ρ.dual.exists_bijective_aeval_symmetricAlgebraInvariants_of_isRegularLocalRing
  choose d _ hd using hf
  have htop : ρ.pseudoreflectionSubgroup = ⊤ :=
    ρ.pseudoreflectionSubgroup_eq_top_of_bijective_aeval_symmetricAlgebraInvariants_dual
      (injective_contragredientSubgroupRep G) hd hbij
  rwa [← ρ.isPseudoReflectionGroup_range_toDualGL_iff_of_injective b
    (injective_contragredientSubgroupRep G), range_toDualGL_contragredientSubgroupRep] at htop

/-- **Chevalley–Shephard–Todd equivalence (basic invariants form)**: over a field $K$ of
characteristic zero, a finite subgroup $G \le \mathrm{GL}_n(K)$ admits $n$ algebraically
independent homogeneous polynomials generating $K[X_0, \dots, X_{n-1}]^G$ if and only if $G$ is a
pseudo-reflection group. -/
theorem chevalley_shephard_todd_iff_exists_basicInvariants [CharZero K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    (∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g)) ↔
      IsPseudoReflectionGroup G :=
  ⟨fun h ↦ shephard_todd_isPseudoReflectionGroup G
    (nonempty_algEquiv_mvPolynomial_of_exists_basicInvariants G h),
   chevalley_exists_homogeneous_basicInvariants G⟩

/-- **Chevalley–Shephard–Todd equivalence ($n$-variable polynomial algebra form)**: over a field
$K$ of characteristic zero, for a finite subgroup $G \le \mathrm{GL}_n(K)$,
$K[X_0, \dots, X_{n-1}]^G \simeq_K K[X_0, \dots, X_{n-1}]$ if and only if $G$ is a
pseudo-reflection group. -/
theorem chevalley_shephard_todd_iff_nonempty_algEquiv [CharZero K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    Nonempty (FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G ≃ₐ[K]
      MvPolynomial (Fin n) K) ↔
      IsPseudoReflectionGroup G :=
  ⟨shephard_todd_isPseudoReflectionGroup G, fun hG ↦
    nonempty_algEquiv_mvPolynomial_of_exists_basicInvariants G
      (chevalley_exists_homogeneous_basicInvariants G hG)⟩

/-- **Chevalley–Shephard–Todd equivalence (unrestricted variable-count form)**: over a field $K$
of characteristic zero, for a finite subgroup $G \le \mathrm{GL}_n(K)$, there exists $m \in
\mathbb{N}$ with $K[X_0, \dots, X_{n-1}]^G \simeq_K K[Y_0, \dots, Y_{m-1}]$ if and only if $G$ is
a pseudo-reflection group. -/
theorem chevalley_shephard_todd_iff_exists_algEquiv [CharZero K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    (∃ m : ℕ, Nonempty (FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G ≃ₐ[K]
      MvPolynomial (Fin m) K)) ↔
      IsPseudoReflectionGroup G :=
  ⟨fun ⟨_, h⟩ ↦ shephard_todd_isPseudoReflectionGroup G h,
   fun hG ↦ ⟨n, (chevalley_shephard_todd_iff_nonempty_algEquiv G).mpr hG⟩⟩

end ChevalleyShephardTodd

end Matrix.GeneralLinearGroup

namespace Representation

section ChevalleyShephardTodd
variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] {n : ℕ}

/-- **Coordinate-free Chevalley–Shephard–Todd equivalence ($n$-variable form)**: for a faithful
linear representation $\rho : G \to \mathrm{GL}(V)$ of a finite group $G$ over a field $K$ of
characteristic zero and a basis $b$ of $V^*$, the invariant subalgebra of $K[X_0, \dots, X_{n-1}]$
under `(ρ.toDualGL b).range` is isomorphic as a $K$-algebra to $K[X_0, \dots, X_{n-1}]$ if and
only if $G$ is generated by the pseudo-reflections of $\rho$. -/
theorem chevalley_shephard_todd_iff (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) (hfaith : Function.Injective ρ) :
    Nonempty (FixedPoints.subalgebra K (MvPolynomial (Fin n) K)
      (ρ.toDualGL b).range ≃ₐ[K] MvPolynomial (Fin n) K) ↔
      ρ.pseudoreflectionSubgroup = ⊤ := by
  have _ : Finite (ρ.toDualGL b).range := Set.finite_range _
  rw [Matrix.GeneralLinearGroup.chevalley_shephard_todd_iff_nonempty_algEquiv,
    ρ.isPseudoReflectionGroup_range_toDualGL_iff_of_injective b hfaith]

/-- **Coordinate-free Chevalley–Shephard–Todd equivalence (unrestricted variable-count form)**:
for a faithful linear representation $\rho : G \to \mathrm{GL}(V)$ of a finite group $G$ over a
field $K$ of characteristic zero and a basis $b$ of $V^*$, the invariant subalgebra under
`(ρ.toDualGL b).range` is isomorphic as a $K$-algebra to some polynomial ring $K[Y_0, \dots,
Y_{m-1}]$ if and only if $G$ is generated by the pseudo-reflections of $\rho$. -/
theorem chevalley_shephard_todd_iff_exists_algEquiv (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K (Module.Dual K V)) (hfaith : Function.Injective ρ) :
    (∃ m : ℕ, Nonempty (FixedPoints.subalgebra K (MvPolynomial (Fin n) K)
      (ρ.toDualGL b).range ≃ₐ[K] MvPolynomial (Fin m) K)) ↔
      ρ.pseudoreflectionSubgroup = ⊤ := by
  have _ : Finite (ρ.toDualGL b).range := Set.finite_range _
  rw [Matrix.GeneralLinearGroup.chevalley_shephard_todd_iff_exists_algEquiv,
    ρ.isPseudoReflectionGroup_range_toDualGL_iff_of_injective b hfaith]

end ChevalleyShephardTodd

end Representation
