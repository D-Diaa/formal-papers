module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.MinimalSpike
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Kameko's Monomial Order, Lower `τ`-Subspaces, and Admissible Monomial Bases

This module develops Kameko's total monomial order `<` on `Fin k →₀ ℕ`, the lower `τ`-filtered
subspaces `ℒ_k(n, τ)` together with their `𝔖_k`-invariance and minimal-spike hit inclusion, and
inadmissible and admissible monomials together with the admissible monomial `(ZMod 2)`-bases of
`MvHitIndecomposables (Fin k) n` and `MvPosExpHitIndecomposables (Fin k) n`.

## Main declarations

- `AlgebraicTopology.finTupleLexLT`, `AlgebraicTopology.kamekoMonomialLT`,
  `AlgebraicTopology.monomialsOfDegree`, `AlgebraicTopology.tauLtSubmodule`: Kameko's monomial
  order, finite degree-`n` monomial sets, and lower `τ`-subspaces `ℒ_k(n, τ)`.
- `AlgebraicTopology.IsInadmissibleMonomial`, `AlgebraicTopology.IsAdmissibleMonomial`,
  `AlgebraicTopology.admissibleMonomialBasis`,
  `AlgebraicTopology.finrank_mvHitIndecomposables_eq_card_admissible`,
  `AlgebraicTopology.admissiblePosExpMonomialBasis`,
  `AlgebraicTopology.finrank_mvPosExpHitIndecomposables_eq_card_admissible`: admissibility and
  admissible monomial bases of `Q^{\mathrm{hit}}_{k,n}` and `(R_k)_n / (H_k ∩ (R_k)_n)`.
-/

@[expose] public section

namespace AlgebraicTopology

section MonomialOrderAndBases

private lemma finsupp_degree_eq_sum_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    d.degree = ∑ j : σ, d j := by
  rw [DFunLike.congr_fun Finsupp.degree_eq_weight_one d, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp

/-- Strict lexicographic order on tuples `Fin k → ℕ`. -/
def finTupleLexLT {k : ℕ} (u v : Fin k → ℕ) : Prop :=
  ∃ j : Fin k, (∀ i : Fin k, i.1 < j.1 → u i = v i) ∧ u j < v j

/-- Definitional unfolding of `AlgebraicTopology.finTupleLexLT`. -/
lemma finTupleLexLT_def {k : ℕ} (u v : Fin k → ℕ) :
    finTupleLexLT u v = (∃ j : Fin k, (∀ i : Fin k, i.1 < j.1 → u i = v i) ∧ u j < v j) := rfl

/-- Irreflexivity of `finTupleLexLT`. -/
theorem finTupleLexLT_irrefl {k : ℕ} (u : Fin k → ℕ) : ¬ finTupleLexLT u u := by
  rintro ⟨j, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- Transitivity of `finTupleLexLT`. -/
theorem finTupleLexLT_trans {k : ℕ} {u v w : Fin k → ℕ}
    (h1 : finTupleLexLT u v) (h2 : finTupleLexLT v w) : finTupleLexLT u w := by
  rcases h1 with ⟨j1, hj1, hlt1⟩
  rcases h2 with ⟨j2, hj2, hlt2⟩
  rcases lt_trichotomy j1.1 j2.1 with hlt | heq | hgt
  · refine ⟨j1, fun i hi ↦ (hj1 i hi).trans (hj2 i (Nat.lt_trans hi hlt)), ?_⟩
    have := hj2 j1 hlt; omega
  · have hjeq : j1 = j2 := Fin.ext heq
    subst hjeq
    exact ⟨j1, fun i hi ↦ (hj1 i hi).trans (hj2 i hi), Nat.lt_trans hlt1 hlt2⟩
  · refine ⟨j2, fun i hi ↦ (hj1 i (Nat.lt_trans hi hgt)).trans (hj2 i hi), ?_⟩
    have := hj1 j2 hgt; omega

/-- Trichotomy of `finTupleLexLT` on `Fin k → ℕ`. -/
theorem finTupleLexLT_trichotomy {k : ℕ} (u v : Fin k → ℕ) :
    finTupleLexLT u v ∨ u = v ∨ finTupleLexLT v u := by
  by_cases heq : u = v
  · exact Or.inr (Or.inl heq)
  · have hne_set : (Finset.univ.filter (fun j : Fin k ↦ u j ≠ v j)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply heq; funext j
      by_contra hne
      have : j ∈ (∅ : Finset (Fin k)) := hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact Finset.notMem_empty j this
    let j0 := (Finset.univ.filter (fun j : Fin k ↦ u j ≠ v j)).min' hne_set
    have hj0_mem := Finset.min'_mem _ hne_set
    have hj0_ne : u j0 ≠ v j0 := (Finset.mem_filter.mp hj0_mem).2
    have hj0_min : ∀ i : Fin k, i.1 < j0.1 → u i = v i := by
      intro i hi
      by_contra hne_i
      have hi_le : j0 ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
      exact Nat.not_le_of_gt hi hi_le
    rcases lt_trichotomy (u j0) (v j0) with hlt | hsame | hgt
    · exact Or.inl ⟨j0, hj0_min, hlt⟩
    · exact (hj0_ne hsame).elim
    · exact Or.inr (Or.inr ⟨j0, fun i hi ↦ (hj0_min i hi).symm, hgt⟩)

/-- Kameko's strict monomial order `x < y` on `Fin k →₀ ℕ`: compares `monomialTau`
lexicographically first, and breaks ties by `finTupleLexLT` on `monomialSigma`. -/
def kamekoMonomialLT {k : ℕ} (x y : Fin k →₀ ℕ) : Prop :=
  natSeqLexLT (monomialTau x) (monomialTau y) ∨
    (monomialTau x = monomialTau y ∧ finTupleLexLT (monomialSigma x) (monomialSigma y))

/-- Definitional unfolding of `AlgebraicTopology.kamekoMonomialLT`. -/
lemma kamekoMonomialLT_def {k : ℕ} (x y : Fin k →₀ ℕ) :
    kamekoMonomialLT x y =
      (natSeqLexLT (monomialTau x) (monomialTau y) ∨
        (monomialTau x = monomialTau y ∧ finTupleLexLT (monomialSigma x) (monomialSigma y))) := rfl

/-- Irreflexivity of `kamekoMonomialLT`. -/
theorem kamekoMonomialLT_irrefl {k : ℕ} (x : Fin k →₀ ℕ) : ¬ kamekoMonomialLT x x := by
  rintro (h1 | ⟨_, h2⟩)
  · exact natSeqLexLT_irrefl _ h1
  · exact finTupleLexLT_irrefl _ h2

/-- Transitivity of `kamekoMonomialLT`. -/
theorem kamekoMonomialLT_trans {k : ℕ} {x y z : Fin k →₀ ℕ}
    (h1 : kamekoMonomialLT x y) (h2 : kamekoMonomialLT y z) : kamekoMonomialLT x z := by
  rcases h1 with htau1 | ⟨heq1, hsig1⟩
  · rcases h2 with htau2 | ⟨heq2, _⟩
    · exact Or.inl (natSeqLexLT_trans htau1 htau2)
    · exact Or.inl (heq2 ▸ htau1)
  · rcases h2 with htau2 | ⟨heq2, hsig2⟩
    · exact Or.inl (heq1.symm ▸ htau2)
    · exact Or.inr ⟨heq1.trans heq2, finTupleLexLT_trans hsig1 hsig2⟩

/-- Asymmetry of `kamekoMonomialLT`. -/
theorem kamekoMonomialLT_asymm {k : ℕ} {x y : Fin k →₀ ℕ}
    (h1 : kamekoMonomialLT x y) (h2 : kamekoMonomialLT y x) : False :=
  kamekoMonomialLT_irrefl x (kamekoMonomialLT_trans h1 h2)

/-- Trichotomy of `kamekoMonomialLT` on `Fin k →₀ ℕ`. -/
theorem kamekoMonomialLT_trichotomy {k : ℕ} (x y : Fin k →₀ ℕ) :
    kamekoMonomialLT x y ∨ x = y ∨ kamekoMonomialLT y x := by
  let S := x.degree + y.degree + 1
  have hpow : ∀ m : ℕ, m < 2 ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ']; omega
  have hxS : ∀ i ≥ S, monomialTau x i = 0 := fun i hi ↦
    monomialTau_eq_zero_of_lt_two_pow fun j ↦ by
      have hxj : x j ≤ x.degree := by
        rw [finsupp_degree_eq_sum_univ]
        exact Finset.single_le_sum (fun a _ ↦ Nat.zero_le (x a)) (Finset.mem_univ j)
      have h1 : x j < 2 ^ (x j + 1) := hpow (x j)
      have h2 : 2 ^ (x j + 1) ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by omega) (by dsimp [S] at hi; omega)
      omega
  have hyS : ∀ i ≥ S, monomialTau y i = 0 := fun i hi ↦
    monomialTau_eq_zero_of_lt_two_pow fun j ↦ by
      have hyj : y j ≤ y.degree := by
        rw [finsupp_degree_eq_sum_univ]
        exact Finset.single_le_sum (fun a _ ↦ Nat.zero_le (y a)) (Finset.mem_univ j)
      have h1 : y j < 2 ^ (y j + 1) := hpow (y j)
      have h2 : 2 ^ (y j + 1) ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by omega) (by dsimp [S] at hi; omega)
      omega
  rcases natSeqLexLT_trichotomy_of_eventually_zero hxS hyS with hlt | heq_tau | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases finTupleLexLT_trichotomy (monomialSigma x) (monomialSigma y) with hslt | hseq | hsgt
    · exact Or.inl (Or.inr ⟨heq_tau, hslt⟩)
    · refine Or.inr (Or.inl (Finsupp.ext fun j ↦ ?_))
      exact congrFun hseq j
    · exact Or.inr (Or.inr (Or.inr ⟨heq_tau.symm, hsgt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Finite `Finset` of all exponent tuples `d : Fin k →₀ ℕ` of total degree `n`. -/
noncomputable def monomialsOfDegree (k n : ℕ) : Finset (Fin k →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).image
    fun f : Fin k → ℕ ↦ ∑ j : Fin k, Finsupp.single j (f j)).filter (fun d ↦ d.degree = n)

/-- Membership in `monomialsOfDegree k n` is equivalent to `d.degree = n`. -/
@[simp, grind =]
theorem mem_monomialsOfDegree_iff {k n : ℕ} {d : Fin k →₀ ℕ} :
    d ∈ monomialsOfDegree k n ↔ d.degree = n := by
  simp only [monomialsOfDegree, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro hdeg
    refine ⟨⟨fun j ↦ d j, fun j ↦ ?_, ?_⟩, hdeg⟩
    · dsimp only
      have hle : d j ≤ d.degree := by
        rw [finsupp_degree_eq_sum_univ]
        exact Finset.single_le_sum (fun a _ ↦ Nat.zero_le (d a)) (Finset.mem_univ j)
      omega
    · ext j
      simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]

/-- Lower `τ`-filtered subspace `ℒ_k(n, τ) ⊆ MvPolynomial (Fin k) (ZMod 2)` spanned by degree-`n`
monomials `d` with `monomialTau d <_{\mathrm{lex}} τ`. -/
noncomputable def tauLtSubmodule (k n : ℕ) (τ : ℕ → ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin k) (ZMod 2)) :=
  Submodule.span (ZMod 2)
    {P : MvPolynomial (Fin k) (ZMod 2) | ∃ d : Fin k →₀ ℕ,
      d.degree = n ∧ natSeqLexLT (monomialTau d) τ ∧ P = MvPolynomial.monomial d 1}

/-- Every monomial `y` in the support of an element of `tauLtSubmodule k n τ` has degree `n` and
satisfies `natSeqLexLT (monomialTau y) τ`. -/
theorem tauLtSubmodule_support_lt {k n : ℕ} {τ : ℕ → ℕ}
    {P : MvPolynomial (Fin k) (ZMod 2)} (hP : P ∈ tauLtSubmodule k n τ) :
    ∀ y ∈ P.support, y.degree = n ∧ natSeqLexLT (monomialTau y) τ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨d, hddeg, hdtau, rfl⟩ y hy
    have hyd : y = d := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
        at hy
      exact hy rfl
    exact hyd ▸ ⟨hddeg, hdtau⟩
  · simp
  · intro Q R _ _ hQ hR y hy
    rcases Finset.mem_union.mp (MvPolynomial.support_add hy) with hyQ | hyR
    · exact hQ y hyQ
    · exact hR y hyR
  · intro c Q _ hQ y hy
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
    · simp at hy
    · rw [one_smul] at hy
      exact hQ y hy

/-- `𝔖_k`-invariance of `tauLtSubmodule k n τ` under variable permutations `π : Equiv.Perm (Fin k)`.
-/
theorem tauLtSubmodule_rename_perm {k n : ℕ} (τ : ℕ → ℕ) (π : Equiv.Perm (Fin k))
    {P : MvPolynomial (Fin k) (ZMod 2)} (hP : P ∈ tauLtSubmodule k n τ) :
    MvPolynomial.rename π P ∈ tauLtSubmodule k n τ := by
  have hle : tauLtSubmodule k n τ ≤
      (tauLtSubmodule k n τ).comap (MvPolynomial.rename π).toLinearMap := by
    rw [tauLtSubmodule, Submodule.span_le]
    rintro _ ⟨d, hddeg, hdtau, rfl⟩
    change MvPolynomial.rename π (MvPolynomial.monomial d 1) ∈ tauLtSubmodule k n τ
    let d' : Fin k →₀ ℕ := d.mapDomain π
    have hren : MvPolynomial.rename π (MvPolynomial.monomial d (1 : ZMod 2)) =
        MvPolynomial.monomial d' 1 := MvPolynomial.rename_monomial π d 1
    have hd'_apply : ∀ j : Fin k, d' j = d (π.symm j) := fun j ↦
      Finsupp.mapDomain_equiv_apply d j
    have hd'_deg : d'.degree = n := by
      rw [finsupp_degree_eq_sum_univ]
      rw [finsupp_degree_eq_sum_univ] at hddeg
      simpa [hd'_apply] using (Equiv.sum_comp π.symm (fun j ↦ d j)).trans hddeg
    have hd'_tau : monomialTau d' = monomialTau d := by
      funext i
      rw [monomialTau_def, monomialTau_def]
      simpa [monomialBit_def, hd'_apply] using Equiv.sum_comp π.symm (fun j ↦ monomialBit d i j)
    rw [hren]
    exact Submodule.subset_span ⟨d', hd'_deg, hd'_tau ▸ hdtau, rfl⟩
  exact hle hP

/-- Singer's inclusion `ℒ_k(n, τ(z)) ⊆ mvHitSubmodule (Fin k)` for any minimal spike `z` of degree
`n`. -/
theorem tauLtSubmodule_minimalSpike_le_mvHitSubmodule {k n : ℕ} {z : Fin k →₀ ℕ}
    (hz : IsMinimalSpikeMonomial z) (hzdeg : z.degree = n) :
    tauLtSubmodule k n (monomialTau z) ≤ mvHitSubmodule (Fin k) := by
  rw [tauLtSubmodule, Submodule.span_le]
  rintro _ ⟨d, hddeg, hdtau, rfl⟩
  exact singer_minimal_spike_mem_mvHitSubmodule hz hzdeg hddeg hdtau 1

/-- A monomial `x : Fin k →₀ ℕ` is *inadmissible* if `monomial x 1 ≡ P (mod mvHitSubmodule)` for
some polynomial `P` supported strictly below `x` under `kamekoMonomialLT`. -/
def IsInadmissibleMonomial {k : ℕ} (x : Fin k →₀ ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin k) (ZMod 2),
    (∀ y ∈ P.support, kamekoMonomialLT y x) ∧
    MvPolynomial.monomial x 1 - P ∈ mvHitSubmodule (Fin k)

/-- A monomial `x : Fin k →₀ ℕ` is *admissible* if it is not inadmissible. -/
def IsAdmissibleMonomial {k : ℕ} (x : Fin k →₀ ℕ) : Prop :=
  ¬ IsInadmissibleMonomial x

/-- Homogeneous characterization of inadmissibility: `x` is inadmissible if and only if the lower
sum `P` can be chosen homogeneous of degree `x.degree`. -/
theorem isInadmissibleMonomial_iff_homogeneous {k : ℕ} {x : Fin k →₀ ℕ} :
    IsInadmissibleMonomial x ↔
      ∃ P : MvPolynomial (Fin k) (ZMod 2),
        P ∈ MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) x.degree ∧
        (∀ y ∈ P.support, kamekoMonomialLT y x) ∧
        MvPolynomial.monomial x 1 - P ∈ mvHitSubmodule (Fin k) := by
  constructor
  · rintro ⟨P, hPlt, hPhit⟩
    let Q := MvPolynomial.homogeneousComponent x.degree P
    have hQhom : Q ∈ MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) x.degree :=
      (MvPolynomial.mem_homogeneousSubmodule x.degree _).mpr
        (MvPolynomial.homogeneousComponent_isHomogeneous x.degree P)
    have hQsupp : ∀ y ∈ Q.support, kamekoMonomialLT y x := fun y hy ↦ by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hy
      split_ifs at hy
      · exact hPlt y (MvPolynomial.mem_support_iff.mpr hy)
      · exact (hy rfl).elim
    have hx_comp : MvPolynomial.homogeneousComponent x.degree
        (MvPolynomial.monomial x (1 : ZMod 2)) = MvPolynomial.monomial x 1 := by
      simpa using MvPolynomial.homogeneousComponent_of_mem (m := x.degree)
        ((MvPolynomial.mem_homogeneousSubmodule x.degree _).mpr
          (MvPolynomial.isHomogeneous_monomial _ rfl))
    have hQhit := (mem_mvHitSubmodule_iff_homogeneousComponent.mp hPhit) x.degree
    rw [map_sub] at hQhit
    change MvPolynomial.homogeneousComponent x.degree (MvPolynomial.monomial x (1 : ZMod 2)) - Q ∈
      mvHitSubmodule (Fin k) at hQhit
    rw [hx_comp] at hQhit
    exact ⟨Q, hQhom, hQsupp, hQhit⟩
  · rintro ⟨P, _, hPlt, hPhit⟩
    exact ⟨P, hPlt, hPhit⟩

/-- Finite type instance on degree-`n` admissible monomials in `Fin k →₀ ℕ`. -/
noncomputable instance instFintypeAdmissibleSubtype (k n : ℕ) :
    Fintype {d : Fin k →₀ ℕ // d.degree = n ∧ IsAdmissibleMonomial d} := by
  classical
  exact Fintype.ofFinset (p := {d | d.degree = n ∧ IsAdmissibleMonomial d})
    ((monomialsOfDegree k n).filter fun d ↦ IsAdmissibleMonomial d)
    (fun d ↦ by simp)

/-- Finite type instance on strictly positive-exponent degree-`n` admissible monomials. -/
noncomputable instance instFintypeAdmissiblePosExpSubtype (k n : ℕ) :
    Fintype {d : Fin k →₀ ℕ // (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧
      IsAdmissibleMonomial d} := by
  classical
  exact Fintype.ofFinset
    (p := {d | (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧ IsAdmissibleMonomial d})
    ((monomialsOfDegree k n).filter fun d ↦ (∀ j : Fin k, 0 < d j) ∧ IsAdmissibleMonomial d)
    (fun d ↦ by simp [and_left_comm])

/-- The quotient classes of degree-`n` admissible monomials form a `(ZMod 2)`-basis of
`MvHitIndecomposables (Fin k) n`. -/
noncomputable def admissibleMonomialBasis (k n : ℕ) :
    Module.Basis {d : Fin k →₀ ℕ // d.degree = n ∧ IsAdmissibleMonomial d}
      (ZMod 2) (MvHitIndecomposables (Fin k) n) := by
  classical
  have hex_max : ∀ {A : Finset (Fin k →₀ ℕ)}, A.Nonempty →
      ∃ x ∈ A, ∀ y ∈ A, y ≠ x → kamekoMonomialLT y x := by
    intro A hA
    induction A using Finset.induction_on with
    | empty => simp at hA
    | @insert a A' ha ih =>
      by_cases hA' : A'.Nonempty
      · obtain ⟨m, hmA', hmmax⟩ := ih hA'
        rcases kamekoMonomialLT_trichotomy a m with ham | rfl | hma
        · refine ⟨m, Finset.mem_insert_of_mem hmA', fun y hy hyne ↦ ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyA'
          · exact ham
          · exact hmmax y hyA' hyne
        · exact (ha hmA').elim
        · refine ⟨a, Finset.mem_insert_self a A', fun y hy hyne ↦ ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyA'
          · exact (hyne rfl).elim
          · by_cases hym : y = m
            · exact hym ▸ hma
            · exact kamekoMonomialLT_trans (hmmax y hyA' hym) hma
      · rw [Finset.not_nonempty_iff_eq_empty] at hA'
        subst hA'
        exact ⟨a, Finset.mem_singleton_self a, fun y hy hyne ↦
          (hyne (Finset.mem_singleton.mp hy)).elim⟩
  have hcard_sub : ∀ {x y : Fin k →₀ ℕ}, y.degree = n → kamekoMonomialLT y x →
      ((monomialsOfDegree k n).filter (fun z ↦ kamekoMonomialLT z y)).card <
      ((monomialsOfDegree k n).filter (fun z ↦ kamekoMonomialLT z x)).card := by
    intro x y hy hyx
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · obtain ⟨hzdeg, hzlt⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzdeg, kamekoMonomialLT_trans hzlt hyx⟩
    · have hy_mem : y ∈ (monomialsOfDegree k n).filter (fun z ↦ kamekoMonomialLT z x) :=
        Finset.mem_filter.mpr ⟨mem_monomialsOfDegree_iff.mpr hy, hyx⟩
      rw [← heq, Finset.mem_filter] at hy_mem
      exact kamekoMonomialLT_irrefl y hy_mem.2
  let v : {d : Fin k →₀ ℕ // d.degree = n ∧ IsAdmissibleMonomial d} →
      MvHitIndecomposables (Fin k) n :=
    fun d ↦ Submodule.Quotient.mk ⟨MvPolynomial.monomial d.1 1,
      (MvPolynomial.mem_homogeneousSubmodule n _).mpr
        (MvPolynomial.isHomogeneous_monomial _ d.2.1)⟩
  let φ : ({d : Fin k →₀ ℕ // d.degree = n ∧ IsAdmissibleMonomial d} →₀ ZMod 2) →ₗ[ZMod 2]
      MvHitIndecomposables (Fin k) n :=
    { toFun := fun f ↦ ∑ i ∈ f.support, f i • v i
      map_add' := fun f g ↦ by
        let U := f.support ∪ g.support
        have hfg : ∑ i ∈ (f + g).support, (f + g) i • v i = ∑ i ∈ U, (f + g) i • v i :=
          Finset.sum_subset Finsupp.support_add fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        have hf : ∑ i ∈ f.support, f i • v i = ∑ i ∈ U, f i • v i :=
          Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        have hg : ∑ i ∈ g.support, g i • v i = ∑ i ∈ U, g i • v i :=
          Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        rw [hfg, hf, hg, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ add_smul (f i) (g i) (v i)
      map_smul' := fun r f ↦ by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl <;> simp }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    by_contra hf0
    have hne : (f.support.image Subtype.val).Nonempty :=
      Finset.Nonempty.image (Finsupp.support_nonempty_iff.mpr hf0) Subtype.val
    obtain ⟨x, hx_mem, hxmax⟩ := hex_max hne
    obtain ⟨ix, hix_supp, rfl⟩ := Finset.mem_image.mp hx_mem
    have hq0 : Submodule.mkQ (mvHomogeneousHitSubmodule (Fin k) n)
        (∑ i ∈ f.support, f i • ⟨MvPolynomial.monomial i.1 (1 : ZMod 2),
          (MvPolynomial.mem_homogeneousSubmodule n _).mpr
            (MvPolynomial.isHomogeneous_monomial _ i.2.1)⟩) =
        (0 : MvHitIndecomposables (Fin k) n) := by
      have hmap : φ f = ∑ i ∈ f.support, f i • v i := rfl
      rw [← hf, hmap, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    have hhit_sub := (Submodule.Quotient.mk_eq_zero (mvHomogeneousHitSubmodule (Fin k) n)).mp hq0
    have hhit : (∑ i ∈ f.support, f i • MvPolynomial.monomial i.1 (1 : ZMod 2)) ∈
        mvHitSubmodule (Fin k) := by
      simpa [map_sum] using hhit_sub
    have hcoeff1 : ∀ i ∈ f.support, f i = 1 := fun i hi ↦ by
      have hne0 := Finsupp.mem_support_iff.mp hi
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f i) with h0 | h1
      · exact (hne0 h0).elim
      · exact h1
    rw [← Finset.add_sum_erase _ _ hix_supp, hcoeff1 ix hix_supp, one_smul] at hhit
    let R := ∑ i ∈ f.support.erase ix, f i • MvPolynomial.monomial i.1 (1 : ZMod 2)
    have hsub_hit : MvPolynomial.monomial ix.1 (1 : ZMod 2) - R ∈ mvHitSubmodule (Fin k) := by
      rwa [CharTwo.sub_eq_add]
    refine ix.2.2 ⟨R, fun y hy ↦ ?_, hsub_hit⟩
    obtain ⟨iy, hiy_er, hy_mem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hy)
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at hy_mem
    have hy_eq : y = iy.1 := by
      by_contra hne_y
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne_y)]
        at hy_mem
      exact hy_mem rfl
    subst hy_eq
    exact hxmax iy.1
      (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hiy_er))
      (fun hval ↦ (Finset.ne_of_mem_erase hiy_er) (Subtype.ext hval))
  have hsub_sum : ∀ (P : MvPolynomial (Fin k) (ZMod 2))
      (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) n),
      (⟨P, hP⟩ : MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) n) =
        ∑ y ∈ P.support.attach,
          P.coeff y.1 • ⟨MvPolynomial.monomial y.1 1,
            (MvPolynomial.mem_homogeneousSubmodule n _).mpr
              (MvPolynomial.isHomogeneous_monomial _
                ((DFunLike.congr_fun Finsupp.degree_eq_weight_one y.1).trans
                  (((MvPolynomial.mem_homogeneousSubmodule n P).mp hP)
                    (MvPolynomial.mem_support_iff.mp y.2))))⟩ := by
    intro P hP
    apply Subtype.ext
    change P = (MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) n).subtype (∑ y ∈ _, _)
    rw [map_sum]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    rw [← Finset.sum_attach P.support (fun y ↦ MvPolynomial.monomial y (P.coeff y))]
    exact Finset.sum_congr rfl fun y _ ↦ by
      change MvPolynomial.monomial y.1 (P.coeff y.1) = P.coeff y.1 • MvPolynomial.monomial y.1 1
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hmon_mem : ∀ (m : ℕ) (x : Fin k →₀ ℕ) (hxdeg : x.degree = n),
      ((monomialsOfDegree k n).filter (fun z ↦ kamekoMonomialLT z x)).card = m →
      Submodule.mkQ (mvHomogeneousHitSubmodule (Fin k) n)
        ⟨MvPolynomial.monomial x (1 : ZMod 2),
          (MvPolynomial.mem_homogeneousSubmodule n _).mpr
            (MvPolynomial.isHomogeneous_monomial _ hxdeg)⟩ ∈ LinearMap.range φ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hxdeg hmcard
      by_cases hadm : IsAdmissibleMonomial x
      · let d0 : {d : Fin k →₀ ℕ // d.degree = n ∧ IsAdmissibleMonomial d} := ⟨x, hxdeg, hadm⟩
        refine ⟨Finsupp.single d0 1, ?_⟩
        change ∑ i ∈ (Finsupp.single d0 (1 : ZMod 2)).support, _ = _
        rw [Finset.sum_eq_single d0
          (fun i _ hi ↦ by rw [Finsupp.single_eq_of_ne hi, zero_smul])
          (fun h ↦ (h (Finsupp.mem_support_iff.mpr
            (by rw [Finsupp.single_eq_same]; exact one_ne_zero))).elim),
          Finsupp.single_eq_same, one_smul]
        rfl
      · simp only [IsAdmissibleMonomial, not_not] at hadm
        obtain ⟨P, hPhom, hPlt, hPhit⟩ := isInadmissibleMonomial_iff_homogeneous.mp hadm
        have hPhom' : P ∈ MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) n := hxdeg ▸ hPhom
        have hqeq : Submodule.mkQ (mvHomogeneousHitSubmodule (Fin k) n)
            ⟨MvPolynomial.monomial x 1, (MvPolynomial.mem_homogeneousSubmodule n _).mpr
              (MvPolynomial.isHomogeneous_monomial _ hxdeg)⟩ =
            Submodule.mkQ (mvHomogeneousHitSubmodule (Fin k) n) ⟨P, hPhom'⟩ :=
          (Submodule.Quotient.eq _).mpr hPhit
        rw [hqeq, hsub_sum P hPhom', map_sum]
        refine Submodule.sum_mem _ fun y _ ↦ ?_
        rw [map_smul]
        have hydeg : y.1.degree = n :=
          (DFunLike.congr_fun Finsupp.degree_eq_weight_one y.1).trans
            (((MvPolynomial.mem_homogeneousSubmodule n P).mp hPhom')
              (MvPolynomial.mem_support_iff.mp y.2))
        exact Submodule.smul_mem _ _
          (ih _ (hmcard ▸ hcard_sub hydeg (hPlt y.1 y.2)) y.1 hydeg rfl)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨P, hP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.mkQ (mvHomogeneousHitSubmodule (Fin k) n) ⟨P, hP⟩ ∈ LinearMap.range φ
    rw [hsub_sum P hP, map_sum]
    refine Submodule.sum_mem _ fun y _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hmon_mem _ y.1
      ((DFunLike.congr_fun Finsupp.degree_eq_weight_one y.1).trans
        (((MvPolynomial.mem_homogeneousSubmodule n P).mp hP)
          (MvPolynomial.mem_support_iff.mp y.2))) rfl)
  exact Module.Basis.ofRepr (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Dimension formula `dim (F₂ ⊗_𝒜 P_k)_n = |{d | d.degree = n ∧ IsAdmissibleMonomial d}|`. -/
theorem finrank_mvHitIndecomposables_eq_card_admissible (k n : ℕ) :
    Module.finrank (ZMod 2) (MvHitIndecomposables (Fin k) n) =
      Fintype.card {d : Fin k →₀ ℕ // d.degree = n ∧ IsAdmissibleMonomial d} :=
  Module.finrank_eq_card_basis (admissibleMonomialBasis k n)

/-- The quotient classes of strictly positive-exponent admissible monomials of degree `n` form a
`(ZMod 2)`-basis of `MvPosExpHitIndecomposables (Fin k) n`. -/
noncomputable def admissiblePosExpMonomialBasis (k n : ℕ) :
    Module.Basis {d : Fin k →₀ ℕ // (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧
      IsAdmissibleMonomial d} (ZMod 2) (MvPosExpHitIndecomposables (Fin k) n) := by
  classical
  have hcard_sub : ∀ {x y : Fin k →₀ ℕ}, y.degree = n → kamekoMonomialLT y x →
      ((monomialsOfDegree k n).filter (fun z ↦ kamekoMonomialLT z y)).card <
      ((monomialsOfDegree k n).filter (fun z ↦ kamekoMonomialLT z x)).card := by
    intro x y hy hyx
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · obtain ⟨hzdeg, hzlt⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzdeg, kamekoMonomialLT_trans hzlt hyx⟩
    · have hy_mem : y ∈ (monomialsOfDegree k n).filter (fun z ↦ kamekoMonomialLT z x) :=
        Finset.mem_filter.mpr ⟨mem_monomialsOfDegree_iff.mpr hy, hyx⟩
      rw [← heq, Finset.mem_filter] at hy_mem
      exact kamekoMonomialLT_irrefl y hy_mem.2
  let v : {d : Fin k →₀ ℕ // (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧
      IsAdmissibleMonomial d} → MvPosExpHitIndecomposables (Fin k) n :=
    fun d ↦ Submodule.Quotient.mk ⟨MvPolynomial.monomial d.1 1,
      ⟨mem_mvPosExpSubmodule_iff.mpr (by rw [mvPosExpProj_monomial, ite_eq_left d.2.1]),
        (MvPolynomial.mem_homogeneousSubmodule n _).mpr
          (MvPolynomial.isHomogeneous_monomial _ d.2.2.1)⟩⟩
  let φ : ({d : Fin k →₀ ℕ // (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧
      IsAdmissibleMonomial d} →₀ ZMod 2) →ₗ[ZMod 2] MvPosExpHitIndecomposables (Fin k) n :=
    { toFun := fun f ↦ ∑ i ∈ f.support, f i • v i
      map_add' := fun f g ↦ by
        let U := f.support ∪ g.support
        have hfg : ∑ i ∈ (f + g).support, (f + g) i • v i = ∑ i ∈ U, (f + g) i • v i :=
          Finset.sum_subset Finsupp.support_add fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        have hf : ∑ i ∈ f.support, f i • v i = ∑ i ∈ U, f i • v i :=
          Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        have hg : ∑ i ∈ g.support, g i • v i = ∑ i ∈ U, g i • v i :=
          Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        rw [hfg, hf, hg, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ add_smul (f i) (g i) (v i)
      map_smul' := fun r f ↦ by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl <;> simp }
  have hinj : Function.Injective φ := by
    intro f g hfg
    have hemb := congrArg (mvPosExpHitIndecomposablesEmbed (Fin k) n) hfg
    let emb : {d : Fin k →₀ ℕ // (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧
        IsAdmissibleMonomial d} ↪ {d : Fin k →₀ ℕ // d.degree = n ∧ IsAdmissibleMonomial d} :=
      ⟨fun d ↦ ⟨d.1, d.2.2⟩, fun a b hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
    have hcomp : ∀ h : {d : Fin k →₀ ℕ // (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧
        IsAdmissibleMonomial d} →₀ ZMod 2,
        mvPosExpHitIndecomposablesEmbed (Fin k) n (φ h) =
          (admissibleMonomialBasis k n).repr.symm (h.embDomain emb) := by
      intro h
      change mvPosExpHitIndecomposablesEmbed (Fin k) n (∑ i ∈ h.support, h i • v i) = _
      rw [map_sum]
      change _ = ∑ j ∈ (h.embDomain emb).support, _
      rw [Finsupp.support_embDomain, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Finsupp.embDomain_apply_self]
      rfl
    rw [hcomp f, hcomp g] at hemb
    have hemb' := (admissibleMonomialBasis k n).repr.symm.injective hemb
    ext i
    have hi := DFunLike.congr_fun hemb' (emb i)
    rwa [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self] at hi
  let subHit := (mvHitSubmodule (Fin k)).comap (mvHomogeneousPosExpSubmodule (Fin k) n).subtype
  have hsub_sum : ∀ (P : MvPolynomial (Fin k) (ZMod 2))
      (hPpos : P ∈ mvPosExpSubmodule (Fin k))
      (hPhom : P ∈ MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) n)
      (hPsupp : ∀ y ∈ P.support, ∀ j : Fin k, 0 < y j),
      (⟨P, ⟨hPpos, hPhom⟩⟩ : mvHomogeneousPosExpSubmodule (Fin k) n) =
        ∑ y ∈ P.support.attach,
          P.coeff y.1 • ⟨MvPolynomial.monomial y.1 1,
            ⟨mem_mvPosExpSubmodule_iff.mpr
              (by rw [mvPosExpProj_monomial, ite_eq_left (hPsupp y.1 y.2)]),
              (MvPolynomial.mem_homogeneousSubmodule n _).mpr
                (MvPolynomial.isHomogeneous_monomial _
                  ((DFunLike.congr_fun Finsupp.degree_eq_weight_one y.1).trans
                    (((MvPolynomial.mem_homogeneousSubmodule n P).mp hPhom)
                      (MvPolynomial.mem_support_iff.mp y.2))))⟩⟩ := by
    intro P hPpos hPhom hPsupp
    apply Subtype.ext
    change P = (mvHomogeneousPosExpSubmodule (Fin k) n).subtype (∑ y ∈ _, _)
    rw [map_sum]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    rw [← Finset.sum_attach P.support (fun y ↦ MvPolynomial.monomial y (P.coeff y))]
    exact Finset.sum_congr rfl fun y _ ↦ by
      change MvPolynomial.monomial y.1 (P.coeff y.1) = P.coeff y.1 • MvPolynomial.monomial y.1 1
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hmon_pos : ∀ (m : ℕ) (x : Fin k →₀ ℕ) (hxpos : ∀ j : Fin k, 0 < x j) (hxdeg : x.degree = n),
      ((monomialsOfDegree k n).filter (fun z ↦ kamekoMonomialLT z x)).card = m →
      Submodule.mkQ subHit
        ⟨MvPolynomial.monomial x (1 : ZMod 2),
          ⟨mem_mvPosExpSubmodule_iff.mpr (by rw [mvPosExpProj_monomial, ite_eq_left hxpos]),
            (MvPolynomial.mem_homogeneousSubmodule n _).mpr
              (MvPolynomial.isHomogeneous_monomial _ hxdeg)⟩⟩ ∈ LinearMap.range φ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hxpos hxdeg hmcard
      by_cases hadm : IsAdmissibleMonomial x
      · let d0 : {d : Fin k →₀ ℕ // (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧
            IsAdmissibleMonomial d} := ⟨x, hxpos, hxdeg, hadm⟩
        refine ⟨Finsupp.single d0 1, ?_⟩
        change ∑ i ∈ (Finsupp.single d0 (1 : ZMod 2)).support, _ = _
        rw [Finset.sum_eq_single d0
          (fun i _ hi ↦ by rw [Finsupp.single_eq_of_ne hi, zero_smul])
          (fun h ↦ (h (Finsupp.mem_support_iff.mpr
            (by rw [Finsupp.single_eq_same]; exact one_ne_zero))).elim),
          Finsupp.single_eq_same, one_smul]
        rfl
      · simp only [IsAdmissibleMonomial, not_not] at hadm
        obtain ⟨P, hPhom, hPlt, hPhit⟩ := isInadmissibleMonomial_iff_homogeneous.mp hadm
        let Q := mvPosExpProj (Fin k) P
        have hQpos : Q ∈ mvPosExpSubmodule (Fin k) := ⟨P, rfl⟩
        have hQhom : Q ∈ MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) n :=
          mvPosExpProj_mem_homogeneousSubmodule (hxdeg ▸ hPhom)
        have hQhit : MvPolynomial.monomial x 1 - Q ∈ mvHitSubmodule (Fin k) := by
          have := mvPosExpProj_mem_mvHitSubmodule hPhit
          rwa [map_sub, mvPosExpProj_monomial, ite_eq_left hxpos] at this
        have hQsupp : ∀ y ∈ Q.support, (∀ j : Fin k, 0 < y j) ∧ kamekoMonomialLT y x := by
          intro y hy
          dsimp only [Q] at hy
          rw [← MvPolynomial.support_sum_monomial_coeff P, map_sum] at hy
          obtain ⟨z, hzP, hyz⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hy)
          rw [mvPosExpProj_monomial] at hyz
          split_ifs at hyz with hzpos
          · have hy_eq : y = z := by
              by_contra hne
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
                ite_eq_right (Ne.symm hne)] at hyz
              exact hyz rfl
            exact hy_eq ▸ ⟨hzpos, hPlt z hzP⟩
          · simp at hyz
        have hqeq : Submodule.mkQ subHit
            ⟨MvPolynomial.monomial x 1,
              ⟨mem_mvPosExpSubmodule_iff.mpr (by rw [mvPosExpProj_monomial, ite_eq_left hxpos]),
                (MvPolynomial.mem_homogeneousSubmodule n _).mpr
                  (MvPolynomial.isHomogeneous_monomial _ hxdeg)⟩⟩ =
            Submodule.mkQ subHit ⟨Q, ⟨hQpos, hQhom⟩⟩ :=
          (Submodule.Quotient.eq _).mpr hQhit
        rw [hqeq, hsub_sum Q hQpos hQhom (fun y hy ↦ (hQsupp y hy).1), map_sum]
        refine Submodule.sum_mem _ fun y _ ↦ ?_
        rw [map_smul]
        have hydeg : y.1.degree = n :=
          (DFunLike.congr_fun Finsupp.degree_eq_weight_one y.1).trans
            (((MvPolynomial.mem_homogeneousSubmodule n Q).mp hQhom)
              (MvPolynomial.mem_support_iff.mp y.2))
        exact Submodule.smul_mem _ _
          (ih _ (hmcard ▸ hcard_sub hydeg (hQsupp y.1 y.2).2) y.1 (hQsupp y.1 y.2).1 hydeg rfl)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨P, hPpos, hPhom⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hPsupp : ∀ y ∈ P.support, ∀ j : Fin k, 0 < y j := fun y hy ↦ by
      have hproj := mem_mvPosExpSubmodule_iff.mp hPpos
      have hy' : y ∈ (mvPosExpProj (Fin k) P).support := hproj.symm ▸ hy
      rw [← MvPolynomial.support_sum_monomial_coeff P, map_sum] at hy'
      obtain ⟨z, _, hyz⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hy')
      rw [mvPosExpProj_monomial] at hyz
      split_ifs at hyz with hzpos
      · have hy_eq : y = z := by
          by_contra hne
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
            ite_eq_right (Ne.symm hne)] at hyz
          exact hyz rfl
        exact hy_eq ▸ hzpos
      · simp at hyz
    change Submodule.mkQ subHit ⟨P, ⟨hPpos, hPhom⟩⟩ ∈ LinearMap.range φ
    rw [hsub_sum P hPpos hPhom hPsupp, map_sum]
    refine Submodule.sum_mem _ fun y _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hmon_pos _ y.1 (hPsupp y.1 y.2)
      ((DFunLike.congr_fun Finsupp.degree_eq_weight_one y.1).trans
        (((MvPolynomial.mem_homogeneousSubmodule n P).mp hPhom)
          (MvPolynomial.mem_support_iff.mp y.2))) rfl)
  exact Module.Basis.ofRepr (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Dimension formula for `(R_k)_n / (H_k ∩ (R_k)_n)` as the count of strictly positive-exponent
admissible monomials of degree `n`. -/
theorem finrank_mvPosExpHitIndecomposables_eq_card_admissible (k n : ℕ) :
    Module.finrank (ZMod 2) (MvPosExpHitIndecomposables (Fin k) n) =
      Fintype.card {d : Fin k →₀ ℕ // (∀ j : Fin k, 0 < d j) ∧ d.degree = n ∧
        IsAdmissibleMonomial d} :=
  Module.finrank_eq_card_basis (admissiblePosExpMonomialBasis k n)

end MonomialOrderAndBases

end AlgebraicTopology
