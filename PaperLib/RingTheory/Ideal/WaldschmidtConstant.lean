module

public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.Ideal.Waldschmidt
public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial Initial Degree, Projective Point Symbolic Powers, and Demailly's Conjecture

Building on the graded initial degree `Ideal.initialDegree` (`α(I) ∈ ℕ∞`), the Waldschmidt
constant `Ideal.waldschmidtConstant` (`\widehat{α}(I) ∈ ℝ`), and Fekete convergence
(`Ideal.tendsto_initialDegree_minimalSymbolicPow_div`) from
`PaperLib.RingTheory.Ideal.Waldschmidt`, this module specializes the graded initial-degree
theory to `MvPolynomial.homogeneousSubmodule σ R`,
establishes primarity and the Zariski–Nagata Taylor-order characterization for projective point
ideals (`MvPolynomial.projPointIdeal` and `MvPolynomial.projPointsIdeal`), and formalizes
Demailly's and Chudnovsky's conjectures together with their single-point verification.

1. **Polynomial initial degree specializations (`Ideal`)**: for nonzero homogeneous ideals `I` in
   `MvPolynomial σ R`, `I.initialDegree (MvPolynomial.homogeneousSubmodule σ R)` is finite
   (`Ideal.initialDegree_homogeneousSubmodule_ne_top`), attained by a nonzero homogeneous element
   (`Ideal.exists_mem_isHomogeneous_initialDegree`), characterized by lower bounds in `ℕ`
   (`Ideal.le_initialDegree_toNat_iff_of_ne_bot`), and strictly additive on products of homogeneous
   ideals whenever `NoZeroDivisors R` (`Ideal.initialDegree_homogeneousSubmodule_mul`).
2. **Projective point symbolic powers and Zariski–Nagata (`MvPolynomial`)**: bridges
   `MvPolynomial.projPointIdeal P` with `MvPolynomial.homogEvalIdeal P.rep`
   (`MvPolynomial.projPointIdeal_eq_homogEvalIdeal`). Over a field `K` of arbitrary characteristic,
   an affine coordinate shift identifying `I(P)` with a coordinate-variable ideal proves that every
   ordinary power `(projPointIdeal P).toIdeal ^ m` (`m ≥ 1`) is primary
   (`MvPolynomial.isPrimary_projPointIdeal_pow`), so symbolic and ordinary powers coincide
   (`MvPolynomial.symbolicPow_projPointIdeal`), and a homogeneous polynomial `f` lies in
   `(projPointIdeal P).toIdeal ^ m` iff `f` vanishes to order at least `m` at any homogeneous
   representative of `P` (`MvPolynomial.mem_projPointIdeal_pow_iff_of_isHomogeneous`). For a finite
   set `X` of projective points, this yields the minimal-prime decomposition, the Zariski–Nagata
   criterion for `((projPointsIdeal X).toIdeal).minimalSymbolicPow m`, Fekete convergence of the
   Waldschmidt ratio (`MvPolynomial.tendsto_initialDegree_projPointsIdeal_div`), and the exact
   single-point values `α(I(P)^{(m)}) = m` and `\widehat{α}(I(P)) = 1`.
3. **Demailly's and Chudnovsky's conjectures (`Ideal`)**: records the canonical statements
   `Ideal.SatisfiesDemaillyBound`, `Ideal.DemaillyConjectureOver`, and
   `Ideal.ChudnovskyConjectureOver` in `ℙ^N_K`, deduces Chudnovsky's bound as the `m = 1`
   specialization of Demailly's bound, and verifies the bound with equality for single points.

## Main declarations

* `Ideal.initialDegree_homogeneousSubmodule_ne_top`,
  `Ideal.exists_mem_isHomogeneous_initialDegree`, `Ideal.le_initialDegree_toNat_iff_of_ne_bot`,
  `Ideal.initialDegree_homogeneousSubmodule_mul`: polynomial-ring specializations of
  `Ideal.initialDegree` for `MvPolynomial.homogeneousSubmodule σ R`.
* `MvPolynomial.projPointIdeal_eq_homogEvalIdeal`, `MvPolynomial.isPrimary_projPointIdeal_pow`,
  `MvPolynomial.symbolicPow_projPointIdeal`, `MvPolynomial.orderAt_smul_of_isHomogeneous`,
  `MvPolynomial.orderAt_rep_eq_of_mk_eq`,
  `MvPolynomial.mem_projPointIdeal_pow_iff_of_isHomogeneous`,
  `MvPolynomial.mem_projPointIdeal_pow_iff`, `MvPolynomial.minimalPrimes_projPointsIdeal`,
  `MvPolynomial.minimalSymbolicPow_projPointsIdeal`,
  `MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous`,
  `MvPolynomial.isHomogeneous_minimalSymbolicPow_projPointsIdeal`,
  `MvPolynomial.minimalSymbolicPow_projPointsIdeal_ne_bot`,
  `MvPolynomial.tendsto_initialDegree_projPointsIdeal_div`: primarity, symbolic-power equality,
  Zariski–Nagata Taylor-order criterion, and Fekete convergence for projective point ideals.
* `MvPolynomial.initialDegree_minimalSymbolicPow_projPointIdeal`,
  `MvPolynomial.waldschmidtConstant_projPointIdeal`: exact initial degrees and Waldschmidt
  constant `1` for a single projective point.
* `Ideal.SatisfiesDemaillyBound`, `Ideal.satisfiesDemaillyBound_def`,
  `Ideal.satisfiesDemaillyBound_iff`, `Ideal.DemaillyConjectureOver`,
  `Ideal.demaillyConjectureOver_def`, `Ideal.demaillyConjectureOver_iff`,
  `Ideal.ChudnovskyConjectureOver`, `Ideal.chudnovskyConjectureOver_def`,
  `Ideal.chudnovskyConjectureOver_iff`, `Ideal.DemaillyConjectureOver.chudnovskyConjectureOver`,
  `Ideal.satisfiesDemaillyBound_projPointIdeal`: Demailly's and Chudnovsky's conjectures and
  single-point verification.
-/

@[expose] public section

namespace Ideal

/-! ### 1. Initial Degree Specializations for `MvPolynomial` -/

section MvPolynomialInitialDegree

variable {σ R : Type*} [CommSemiring R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every nonzero homogeneous ideal `I` in `MvPolynomial σ R` has finite initial degree
(`I.initialDegree (MvPolynomial.homogeneousSubmodule σ R) ≠ ⊤`). -/
theorem initialDegree_homogeneousSubmodule_ne_top {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)) (hne : I ≠ ⊥) :
    I.initialDegree (MvPolynomial.homogeneousSubmodule σ R) ≠ ⊤ :=
  (initialDegree_ne_top_iff_of_isHomogeneous hI).mpr hne

/-- Every nonzero homogeneous ideal `I` in `MvPolynomial σ R` contains a nonzero homogeneous
polynomial of degree `(I.initialDegree (MvPolynomial.homogeneousSubmodule σ R)).toNat`. -/
theorem exists_mem_isHomogeneous_initialDegree {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)) (hne : I ≠ ⊥) :
    ∃ f ∈ I, f ≠ 0 ∧
      f.IsHomogeneous (I.initialDegree (MvPolynomial.homogeneousSubmodule σ R)).toNat := by
  have hne_top := initialDegree_homogeneousSubmodule_ne_top hI hne
  obtain ⟨f, hfI, hf𝒜, hf0⟩ :=
    exists_mem_graded_ne_zero_of_initialDegree_eq (ENat.natCast_toNat hne_top).symm
  exact ⟨f, hfI, hf0, (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf𝒜⟩

/-- Lower-bound characterization of
`(I.initialDegree (MvPolynomial.homogeneousSubmodule σ R)).toNat` for a nonzero homogeneous ideal
`I`: `B ≤ α(I).toNat` if and only if `I` contains no nonzero homogeneous polynomial of degree
`< B`. -/
theorem le_initialDegree_toNat_iff_of_ne_bot {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)) (hne : I ≠ ⊥) {B : ℕ} :
    B ≤ (I.initialDegree (MvPolynomial.homogeneousSubmodule σ R)).toNat ↔
      ∀ d < B, ∀ f ∈ I, f ≠ 0 → ¬ f.IsHomogeneous d := by
  have hne_top := initialDegree_homogeneousSubmodule_ne_top hI hne
  rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne_top, le_initialDegree_iff]
  refine ⟨fun h d hd f hfI hf0 hfhom ↦ ?_, fun h d hd f hfI hf𝒜 ↦ ?_⟩
  · exact hf0
      (h d (Nat.cast_lt.mpr hd) f hfI ((MvPolynomial.mem_homogeneousSubmodule d f).mpr hfhom))
  · by_contra hf0
    exact h d (Nat.cast_lt.mp hd) f hfI hf0 ((MvPolynomial.mem_homogeneousSubmodule d f).mp hf𝒜)

/-- Over a commutative semiring without zero divisors, the initial degree of the product `I * J`
of two homogeneous ideals in `MvPolynomial σ R` equals
`I.initialDegree (MvPolynomial.homogeneousSubmodule σ R) +
J.initialDegree (MvPolynomial.homogeneousSubmodule σ R)`. -/
theorem initialDegree_homogeneousSubmodule_mul [NoZeroDivisors R]
    {I J : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)) :
    (I * J).initialDegree (MvPolynomial.homogeneousSubmodule σ R) =
      I.initialDegree (MvPolynomial.homogeneousSubmodule σ R) +
        J.initialDegree (MvPolynomial.homogeneousSubmodule σ R) := by
  rcases eq_or_ne I ⊥ with rfl | hIne
  · simp
  rcases eq_or_ne J ⊥ with rfl | hJne
  · simp
  refine le_antisymm (initialDegree_mul_le I J) ?_
  have hIne_top := initialDegree_homogeneousSubmodule_ne_top hI hIne
  have hJne_top := initialDegree_homogeneousSubmodule_ne_top hJ hJne
  rw [← ENat.natCast_toNat hIne_top, ← ENat.natCast_toNat hJne_top, ← Nat.cast_add,
    le_initialDegree_iff]
  intro d hd h hhIJ hh𝒜
  have hd_lt : d < (I.initialDegree (MvPolynomial.homogeneousSubmodule σ R)).toNat +
      (J.initialDegree (MvPolynomial.homogeneousSubmodule σ R)).toNat :=
    Nat.cast_lt.mp hd
  have hhdom : h.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d h).mp hh𝒜
  have hmem : ∀ x ∈ I * J, MvPolynomial.homogeneousComponent d x = 0 := by
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hab : a * b = ∑ p ∈ Finset.range (a.totalDegree + 1),
          ∑ q ∈ Finset.range (b.totalDegree + 1),
            MvPolynomial.homogeneousComponent p a * MvPolynomial.homogeneousComponent q b := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent a,
          ← MvPolynomial.sum_homogeneousComponent b]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
      rw [hab, map_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hap : MvPolynomial.homogeneousComponent p a ∈ I :=
        MvPolynomial.homogeneousComponent_mem_of_mem hI ha p
      have hbq : MvPolynomial.homogeneousComponent q b ∈ J :=
        MvPolynomial.homogeneousComponent_mem_of_mem hJ hb q
      have hprod_hom :
          (MvPolynomial.homogeneousComponent p a *
            MvPolynomial.homogeneousComponent q b).IsHomogeneous (p + q) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous p a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous q b)
      by_cases hpq : p + q = d
      · have hzero : MvPolynomial.homogeneousComponent p a *
            MvPolynomial.homogeneousComponent q b = 0 := by
          by_cases hp_lt : p < (I.initialDegree (MvPolynomial.homogeneousSubmodule σ R)).toNat
          · have ha0 : MvPolynomial.homogeneousComponent p a = 0 := by
              by_contra ha_ne
              exact (le_initialDegree_toNat_iff_of_ne_bot hI hIne).mp le_rfl p hp_lt
                _ hap ha_ne (MvPolynomial.homogeneousComponent_isHomogeneous p a)
            rw [ha0, zero_mul]
          · have hq_lt : q < (J.initialDegree (MvPolynomial.homogeneousSubmodule σ R)).toNat := by
              omega
            have hb0 : MvPolynomial.homogeneousComponent q b = 0 := by
              by_contra hb_ne
              exact (le_initialDegree_toNat_iff_of_ne_bot hJ hJne).mp le_rfl q hq_lt
                _ hbq hb_ne (MvPolynomial.homogeneousComponent_isHomogeneous q b)
            rw [hb0, mul_zero]
        rw [hzero, map_zero]
      · rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.mem_homogeneousSubmodule (p + q) _).mpr hprod_hom),
          ite_eq_right (Ne.symm hpq)]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  have hcomp := hmem h hhIJ
  rwa [MvPolynomial.homogeneousComponent_eq_self hhdom] at hcomp

end MvPolynomialInitialDegree

end Ideal

/-! ### 2. Zariski–Nagata Characterization for Projective Point Ideals -/

namespace MvPolynomial

section ProjectivePointPowers

variable {σ K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous vanishing ideal `projPointIdeal P` of a projective point `P` coincides with
the homogeneous point-evaluation ideal `homogEvalIdeal P.rep` at its representative `P.rep`. -/
theorem projPointIdeal_eq_homogEvalIdeal (P : Projectivization K (σ → K)) :
    projPointIdeal P = homogEvalIdeal P.rep := by
  ext f
  rfl

private noncomputable def coordShiftFwd (i₀ : σ) (v : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K := by
  classical
  exact aeval (fun j ↦ if j = i₀ then X i₀ else X j + C (v j) * X i₀)

private noncomputable def coordShiftInv (i₀ : σ) (v : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K := by
  classical
  exact aeval (fun j ↦ if j = i₀ then X i₀ else X j - C (v j) * X i₀)

private lemma coordShiftInv_comp_fwd (i₀ : σ) (v : σ → K) (f : MvPolynomial σ K) :
    coordShiftInv i₀ v (coordShiftFwd i₀ v f) = f := by
  classical
  have hid : (coordShiftInv i₀ v).comp (coordShiftFwd i₀ v) = AlgHom.id K (MvPolynomial σ K) := by
    ext j
    simp only [AlgHom.comp_apply, coordShiftFwd, coordShiftInv, aeval_X, AlgHom.id_apply]
    split_ifs with hji
    · simp [hji]
    · simp [hji]
  exact AlgHom.congr_fun hid f

private lemma coordShiftFwd_comp_inv (i₀ : σ) (v : σ → K) (f : MvPolynomial σ K) :
    coordShiftFwd i₀ v (coordShiftInv i₀ v f) = f := by
  classical
  have hid : (coordShiftFwd i₀ v).comp (coordShiftInv i₀ v) = AlgHom.id K (MvPolynomial σ K) := by
    ext j
    simp only [AlgHom.comp_apply, coordShiftFwd, coordShiftInv, aeval_X, AlgHom.id_apply]
    split_ifs with hji
    · simp [hji]
    · simp [hji]
  exact AlgHom.congr_fun hid f

private noncomputable def coordShiftEquiv (i₀ : σ) (v : σ → K) :
    MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (coordShiftFwd i₀ v) (coordShiftInv i₀ v)
    (AlgHom.ext (coordShiftFwd_comp_inv i₀ v))
    (AlgHom.ext (coordShiftInv_comp_fwd i₀ v))

private lemma isHomogeneous_coordShiftFwd {i₀ : σ} {v : σ → K} {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    (coordShiftFwd i₀ v f).IsHomogeneous d := by
  classical
  rw [f.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  rw [coordShiftFwd, aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hprod :
      (∏ j ∈ α.support,
        (if j = i₀ then X i₀ else X j + C (v j) * X i₀ : MvPolynomial σ K) ^ α j).IsHomogeneous
        (∑ j ∈ α.support, α j) := by
    refine IsHomogeneous.prod α.support _ _ fun j _ ↦ ?_
    have hlin :
        (if j = i₀ then X i₀ else X j + C (v j) * X i₀ : MvPolynomial σ K).IsHomogeneous 1 := by
      split_ifs
      · exact isHomogeneous_X K i₀
      · exact (isHomogeneous_X K j).add (isHomogeneous_C_mul_X (v j) i₀)
    simpa only [one_mul] using hlin.pow (α j)
  have hdeg : ∑ j ∈ α.support, α j = d := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hα)
  rw [hdeg] at hprod
  exact hprod.C_mul (f.coeff α)

private noncomputable def coordVarIdeal (i₀ : σ) : Ideal (MvPolynomial σ K) :=
  Ideal.span {X j | j ≠ i₀}

private lemma mem_coordVarIdeal_pow_iff {i₀ : σ} {m : ℕ} {g : MvPolynomial σ K} :
    g ∈ coordVarIdeal (K := K) i₀ ^ m ↔
      ∀ α ∈ g.support, m ≤ (α.erase i₀).degree := by
  classical
  let M : ℕ → Ideal (MvPolynomial σ K) := fun k ↦
    { carrier := {h | ∀ α ∈ h.support, k ≤ (α.erase i₀).degree}
      add_mem' := fun {a b} ha hb α hα ↦ by
        rcases Finset.mem_union.mp (support_add hα) with ha' | hb'
        · exact ha α ha'
        · exact hb α hb'
      zero_mem' := fun α hα ↦ by simp at hα
      smul_mem' := fun c {h} hh γ hγ ↦ by
        rw [smul_eq_mul] at hγ
        obtain ⟨α, _, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul c h hγ)
        have hdeg : ((α + β).erase i₀).degree = (α.erase i₀).degree + (β.erase i₀).degree := by
          rw [Finsupp.erase_add, map_add]
        rw [hdeg]
        exact le_add_of_nonneg_of_le (Nat.zero_le _) (hh β hβ) }
  have hle_all : ∀ k : ℕ, coordVarIdeal (K := K) i₀ ^ k ≤ M k := by
    intro k
    induction k with
    | zero =>
      intro h _ α _
      exact Nat.zero_le _
    | succ k ih =>
      rw [pow_succ, Ideal.mul_le]
      intro x hx y hy
      rw [coordVarIdeal] at hy
      have hy' : y ∈ M 1 := by
        refine Ideal.span_le.mpr ?_ hy
        rintro _ ⟨j, hji, rfl⟩ α hα
        have hαj : α = Finsupp.single j 1 := by
          rw [X, support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
          exact hα
        subst hαj
        have her : (Finsupp.single j 1).erase i₀ = Finsupp.single j 1 := by
          ext r
          rcases eq_or_ne r i₀ with rfl | hri
          · simp [hji.symm]
          · rw [Finsupp.erase_ne hri]
        rw [her, Finsupp.degree_single]
      have hx' : x ∈ M k := ih hx
      intro γ hγ
      obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul x y hγ)
      have hdeg : ((α + β).erase i₀).degree = (α.erase i₀).degree + (β.erase i₀).degree := by
        rw [Finsupp.erase_add, map_add]
      rw [hdeg]
      exact Nat.add_le_add (hx' α hα) (hy' β hβ)
  refine ⟨fun hg ↦ hle_all m hg, fun hg ↦ ?_⟩
  · rw [g.as_sum]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    have hmon : monomial α (g.coeff α) =
        C (g.coeff α) * X i₀ ^ α i₀ * ∏ j ∈ (α.erase i₀).support, X j ^ α j := by
      have hα_eq : α = Finsupp.single i₀ (α i₀) + α.erase i₀ :=
        (Finsupp.single_add_erase i₀ α).symm
      conv_lhs =>
        arg 1
        rw [hα_eq, add_comm]
      rw [monomial_add_single, monomial_eq]
      simp only [Finsupp.prod]
      have hprod_eq :
          (∏ j ∈ (α.erase i₀).support, (X j : MvPolynomial σ K) ^ (α.erase i₀) j) =
            ∏ j ∈ (α.erase i₀).support, (X j : MvPolynomial σ K) ^ α j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i₀ := by
          rintro rfl
          simp at hj
        rw [Finsupp.erase_ne hji]
      rw [hprod_eq]
      ring
    rw [hmon]
    refine Ideal.mul_mem_left _ _ ?_
    have hprod_aux : ∀ (S : Finset σ), (∀ j ∈ S, j ≠ i₀) →
        (∏ j ∈ S, (X j : MvPolynomial σ K) ^ α j) ∈
          coordVarIdeal (K := K) i₀ ^ (∑ j ∈ S, α j) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s hjs ih =>
        intro hS
        rw [Finset.prod_insert hjs, Finset.sum_insert hjs, pow_add]
        have hji : j ≠ i₀ := hS j (Finset.mem_insert_self j s)
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (Ideal.subset_span (s := {X r | r ≠ i₀}) ⟨j, hji, rfl⟩) (α j))
          (ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
    have hprod_mem := hprod_aux (α.erase i₀).support fun j hj ↦ by
      rintro rfl
      simp at hj
    have hsum_deg : ∑ j ∈ (α.erase i₀).support, α j = (α.erase i₀).degree := by
      rw [Finsupp.degree_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i₀ := by
        rintro rfl
        simp at hj
      rw [Finsupp.erase_ne hji]
    rw [hsum_deg] at hprod_mem
    exact Ideal.pow_le_pow_right (hg α hα) hprod_mem

private lemma isPrimary_coordVarIdeal_pow {i₀ : σ} {m : ℕ} (hm : m ≠ 0) :
    (coordVarIdeal (K := K) i₀ ^ m).IsPrimary := by
  classical
  rw [Ideal.isPrimary_iff]
  refine ⟨fun htop ↦ ?_, fun {s f} hsf ↦ ?_⟩
  · have h1 : (1 : MvPolynomial σ K) ∈ coordVarIdeal (K := K) i₀ ^ m := htop ▸ Submodule.mem_top
    have hm0 := mem_coordVarIdeal_pow_iff.mp h1 0 (by simp)
    simp [hm] at hm0
  · by_contra! hnot
    obtain ⟨hs, hf_rad⟩ := hnot
    have hf1 : f ∉ coordVarIdeal (K := K) i₀ ^ 1 := by
      rw [pow_one]
      exact fun hf_in ↦ hf_rad (Ideal.mem_radical_iff.mpr ⟨m, Ideal.pow_mem_pow hf_in m⟩)
    rw [mem_coordVarIdeal_pow_iff] at hs hf1
    push Not at hs hf1
    obtain ⟨α₀, hα₀s, hα₀_lt⟩ := hs
    let S₀ : Finset (σ →₀ ℕ) := s.support.filter fun α ↦ (α.erase i₀).degree < m
    have hS₀_ne : S₀.Nonempty := ⟨α₀, Finset.mem_filter.mpr ⟨hα₀s, hα₀_lt⟩⟩
    obtain ⟨α₁, hα₁S₀, hα₁_deg_min⟩ :=
      Finset.exists_min_image S₀ (fun α ↦ (α.erase i₀).degree) hS₀_ne
    let a₀ : ℕ := (α₁.erase i₀).degree
    let S₁ : Finset (σ →₀ ℕ) := S₀.filter fun α ↦ (α.erase i₀).degree = a₀
    have hS₁_ne : S₁.Nonempty := ⟨α₁, Finset.mem_filter.mpr ⟨hα₁S₀, rfl⟩⟩
    obtain ⟨αstar, hαstarS₁, hαstar_min⟩ :=
      Finset.exists_min_image S₁ (fun α ↦ α i₀) hS₁_ne
    have hαstarS₀ : αstar ∈ S₀ := (Finset.mem_filter.mp hαstarS₁).1
    have hαstar_er : (αstar.erase i₀).degree = a₀ := (Finset.mem_filter.mp hαstarS₁).2
    have hαstar_supp : αstar ∈ s.support := (Finset.mem_filter.mp hαstarS₀).1
    have ha₀_lt : a₀ < m := by
      rw [← hαstar_er]
      exact (Finset.mem_filter.mp hαstarS₀).2
    obtain ⟨β₀, hβ₀f, hβ₀_lt⟩ := hf1
    have hβ₀_er : (β₀.erase i₀).degree = 0 := by omega
    let F₀ : Finset (σ →₀ ℕ) := f.support.filter fun β ↦ (β.erase i₀).degree = 0
    have hF₀_ne : F₀.Nonempty := ⟨β₀, Finset.mem_filter.mpr ⟨hβ₀f, hβ₀_er⟩⟩
    obtain ⟨βstar, hβstarF₀, hβstar_min⟩ :=
      Finset.exists_min_image F₀ (fun β ↦ β i₀) hF₀_ne
    have hβstar_supp : βstar ∈ f.support := (Finset.mem_filter.mp hβstarF₀).1
    have hβstar_er : (βstar.erase i₀).degree = 0 := (Finset.mem_filter.mp hβstarF₀).2
    have hβstar_eq : βstar = Finsupp.single i₀ (βstar i₀) := by
      have h1 : βstar.erase i₀ = 0 := by
        rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff] at hβstar_er
        ext j
        by_cases hj : j ∈ (βstar.erase i₀).support
        · exact hβstar_er j hj
        · exact Finsupp.notMem_support_iff.mp hj
      simpa [h1] using (Finsupp.single_add_erase i₀ βstar).symm
    let γstar : σ →₀ ℕ := αstar + βstar
    have hγstar_coeff : (s * f).coeff γstar = s.coeff αstar * f.coeff βstar := by
      rw [coeff_mul]
      refine Finset.sum_eq_single (αstar, βstar) ?_ ?_
      · rintro ⟨α, β⟩ hab hne
        by_cases hαs : α ∈ s.support
        · by_cases hβf : β ∈ f.support
          · have hsum : α + β = αstar + βstar := Finset.mem_antidiagonal.mp hab
            have her_sum : (α.erase i₀).degree + (β.erase i₀).degree = a₀ := by
              have h1 := congrArg (fun u : σ →₀ ℕ ↦ (u.erase i₀).degree) hsum
              rw [Finsupp.erase_add, map_add, Finsupp.erase_add, map_add, hαstar_er, hβstar_er,
                add_zero] at h1
              exact h1
            have hαS₀ : α ∈ S₀ := Finset.mem_filter.mpr ⟨hαs, by omega⟩
            have ha₀_le : a₀ ≤ (α.erase i₀).degree := hα₁_deg_min α hαS₀
            have hα_er : (α.erase i₀).degree = a₀ := by omega
            have hβ_er : (β.erase i₀).degree = 0 := by omega
            have hαS₁ : α ∈ S₁ := Finset.mem_filter.mpr ⟨hαS₀, hα_er⟩
            have hβF₀ : β ∈ F₀ := Finset.mem_filter.mpr ⟨hβf, hβ_er⟩
            have hi₀_sum : α i₀ + β i₀ = αstar i₀ + βstar i₀ := by
              have h1 := congrArg (fun u : σ →₀ ℕ ↦ u i₀) hsum
              simpa using h1
            have hα_i₀_le : αstar i₀ ≤ α i₀ := hαstar_min α hαS₁
            have hβ_i₀_le : βstar i₀ ≤ β i₀ := hβstar_min β hβF₀
            have hβ_eq : β = βstar := by
              have h1 : β.erase i₀ = 0 := by
                rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff] at hβ_er
                ext j
                by_cases hj : j ∈ (β.erase i₀).support
                · exact hβ_er j hj
                · exact Finsupp.notMem_support_iff.mp hj
              have h2 : β = Finsupp.single i₀ (β i₀) := by
                simpa [h1] using (Finsupp.single_add_erase i₀ β).symm
              rw [h2, hβstar_eq, show β i₀ = βstar i₀ by omega]
            have hα_eq : α = αstar := by
              rw [hβ_eq] at hsum
              exact add_right_cancel hsum
            exact False.elim (hne (Prod.ext hα_eq hβ_eq))
          · simp [notMem_support_iff.mp hβf]
        · simp [notMem_support_iff.mp hαs]
      · intro hnotmem
        exact False.elim (hnotmem (Finset.mem_antidiagonal.mpr rfl))
    have hγstar_supp : γstar ∈ (s * f).support := by
      rw [mem_support_iff, hγstar_coeff]
      exact mul_ne_zero (mem_support_iff.mp hαstar_supp) (mem_support_iff.mp hβstar_supp)
    have hγstar_er : (γstar.erase i₀).degree = a₀ := by
      rw [Finsupp.erase_add, map_add, hαstar_er, hβstar_er, add_zero]
    have hm_le := mem_coordVarIdeal_pow_iff.mp hsf γstar hγstar_supp
    omega

private lemma eval_coordShiftFwd_single [DecidableEq σ] {i₀ : σ} {v : σ → K} (hv₀ : v i₀ = 1)
    (f : MvPolynomial σ K) :
    eval (Pi.single i₀ 1) (coordShiftFwd i₀ v f) = eval v f := by
  have hcomp : (eval (Pi.single i₀ 1)).comp (coordShiftFwd i₀ v).toRingHom = eval v := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun j ↦ ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coordShiftFwd, aeval_X, eval_X]
    by_cases hji : j = i₀
    · subst hji; simp [hv₀]
    · simp [hji]
  exact RingHom.congr_fun hcomp f

private lemma projPointIdeal_eq_map_coordShiftInv {P : Projectivization K (σ → K)} {i₀ : σ}
    (hi₀ : P.rep i₀ ≠ 0) :
    (projPointIdeal P).toIdeal =
      Ideal.map (coordShiftInv i₀ ((P.rep i₀)⁻¹ • P.rep)).toRingHom (coordVarIdeal i₀) := by
  classical
  let v : σ → K := (P.rep i₀)⁻¹ • P.rep
  have hv₀ : v i₀ = 1 := by simp [v, inv_mul_cancel₀ hi₀]
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (hv₀ ▸ congrFun h0 i₀)
  have hmk : Projectivization.mk K v hv_ne = P := by
    rw [← P.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨(P.rep i₀)⁻¹, rfl⟩
  refine le_antisymm ?_ ?_
  · intro f hf
    have hmap : f = coordShiftInv i₀ v (coordShiftFwd i₀ v f) :=
      (coordShiftInv_comp_fwd i₀ v f).symm
    rw [hmap]
    refine Ideal.mem_map_of_mem _ ?_
    rw [← pow_one (coordVarIdeal i₀), mem_coordVarIdeal_pow_iff]
    intro α hα
    by_contra! hlt
    have her0 : (α.erase i₀).degree = 0 := by omega
    have hα_single : α = Finsupp.single i₀ (α i₀) := by
      have h1 : α.erase i₀ = 0 := by
        rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff] at her0
        ext j
        by_cases hj : j ∈ (α.erase i₀).support
        · exact her0 j hj
        · exact Finsupp.notMem_support_iff.mp hj
      simpa [h1] using (Finsupp.single_add_erase i₀ α).symm
    let d : ℕ := α i₀
    have hcomp_in : homogeneousComponent d f ∈ projPointIdeal P :=
      homogeneousComponent_mem_of_mem (projPointIdeal P).isHomogeneous hf d
    have heval0 : eval v (homogeneousComponent d f) = 0 :=
      (mem_projPointIdeal_iff_of_isHomogeneous hv_ne hmk
        (homogeneousComponent_isHomogeneous d f)).mp hcomp_in
    have hshift_comm : coordShiftFwd i₀ v (homogeneousComponent d f) =
        homogeneousComponent d (coordShiftFwd i₀ v f) := by
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum, map_sum]
      rw [Finset.sum_eq_single d]
      · rw [homogeneousComponent_eq_self
          (isHomogeneous_coordShiftFwd (homogeneousComponent_isHomogeneous d f))]
      · intro k _ hkd
        rw [homogeneousComponent_of_mem
          ((mem_homogeneousSubmodule k _).mpr
            (isHomogeneous_coordShiftFwd (homogeneousComponent_isHomogeneous k f))),
          ite_eq_right hkd.symm]
      · intro hd_not
        have h0 : homogeneousComponent d f = 0 :=
          homogeneousComponent_eq_zero d f (by rw [Finset.mem_range] at hd_not; omega)
        simp [h0]
    have hev_single :
        eval (Pi.single i₀ 1) (homogeneousComponent d (coordShiftFwd i₀ v f)) = 0 := by
      rw [← hshift_comm, eval_coordShiftFwd_single hv₀, heval0]
    have hcoeff_eq : (coordShiftFwd i₀ v f).coeff α = 0 := by
      have hdeg_α : α.degree = d := by
        rw [hα_single, Finsupp.degree_single]
      have h2 : (homogeneousComponent d (coordShiftFwd i₀ v f)).coeff α =
          (coordShiftFwd i₀ v f).coeff α := by
        rw [coeff_homogeneousComponent, ite_eq_left hdeg_α]
      rw [← h2, hα_single, (homogeneousComponent_isHomogeneous d _).coeff_single_eq_eval i₀,
        hev_single]
    exact mem_support_iff.mp hα hcoeff_eq
  · rw [Ideal.map_le_iff_le_comap, coordVarIdeal, Ideal.span_le]
    rintro _ ⟨j, hji, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coordShiftInv, aeval_X, ite_eq_right hji]
    have hlin : (X j - C (v j) * X i₀ : MvPolynomial σ K).IsHomogeneous 1 :=
      (isHomogeneous_X K j).sub (isHomogeneous_C_mul_X (v j) i₀)
    rw [HomogeneousIdeal.mem_iff, mem_projPointIdeal_iff_of_isHomogeneous hv_ne hmk hlin]
    simp [hv₀]

private lemma mem_map_coordShiftInv_iff {i₀ : σ} {v : σ → K} {J : Ideal (MvPolynomial σ K)}
    {f : MvPolynomial σ K} :
    f ∈ Ideal.map (coordShiftInv i₀ v).toRingHom J ↔ coordShiftFwd i₀ v f ∈ J := by
  refine ⟨?_, fun h ↦ ?_⟩
  · intro hf
    have hle : Ideal.map (coordShiftInv i₀ v).toRingHom J ≤
        Ideal.comap (coordShiftFwd i₀ v).toRingHom J := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coordShiftFwd_comp_inv]
      exact hx
    exact hle hf
  · rw [← coordShiftInv_comp_fwd i₀ v f]
    exact Ideal.mem_map_of_mem _ h

private lemma isPrimary_map_coordShiftInv {i₀ : σ} {v : σ → K} {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsPrimary) :
    (Ideal.map (coordShiftInv i₀ v).toRingHom J).IsPrimary := by
  rw [Ideal.isPrimary_iff] at hJ ⊢
  refine ⟨fun htop ↦ hJ.1 ?_, fun {s f} hsf ↦ ?_⟩
  · have h1 : (1 : MvPolynomial σ K) ∈ Ideal.map (coordShiftInv i₀ v).toRingHom J := by
      rw [htop]
      exact Submodule.mem_top
    rw [mem_map_coordShiftInv_iff, map_one] at h1
    ext x
    simp only [Submodule.mem_top, iff_true]
    simpa using J.mul_mem_left x h1
  · rw [mem_map_coordShiftInv_iff, map_mul] at hsf
    rcases hJ.2 hsf with hs | ⟨k, hfk⟩
    · exact Or.inl (mem_map_coordShiftInv_iff.mpr hs)
    · refine Or.inr ⟨k, mem_map_coordShiftInv_iff.mpr ?_⟩
      rwa [map_pow]

/-- For every projective point `P : Projectivization K (σ → K)` and `m ≠ 0`, the ordinary power
`(projPointIdeal P).toIdeal ^ m` is primary. -/
theorem isPrimary_projPointIdeal_pow (P : Projectivization K (σ → K)) {m : ℕ} (hm : m ≠ 0) :
    ((projPointIdeal P).toIdeal ^ m).IsPrimary := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, P.rep i₀ ≠ 0 := by
    by_contra! h
    exact P.rep_ne_zero (_root_.funext h)
  rw [projPointIdeal_eq_map_coordShiftInv hi₀, ← Ideal.map_pow]
  exact isPrimary_map_coordShiftInv (isPrimary_coordVarIdeal_pow hm)

/-- **Symbolic powers of a projective point ideal equal ordinary powers**: for every
`P : Projectivization K (σ → K)` and `m : ℕ`,
`((projPointIdeal P).toIdeal).symbolicPow m = (projPointIdeal P).toIdeal ^ m`. -/
theorem symbolicPow_projPointIdeal (P : Projectivization K (σ → K)) (m : ℕ) :
    @Ideal.symbolicPow _ _ (projPointIdeal P).toIdeal (isPrime_projPointIdeal P) m =
      (projPointIdeal P).toIdeal ^ m := by
  have hP : (projPointIdeal P).toIdeal.IsPrime := isPrime_projPointIdeal P
  rcases eq_or_ne m 0 with rfl | hm
  · rw [@Ideal.symbolicPow_zero _ _ _ hP, pow_zero, Ideal.one_eq_top]
  · exact @Ideal.symbolicPow_eq_pow_of_isPrimary _ _ _ hP m
      (isPrimary_projPointIdeal_pow P hm)

private lemma coeff_aeval_C_mul_X (c : K) (g : MvPolynomial σ K) (α : σ →₀ ℕ) :
    (aeval (fun k : σ ↦ C c * X k) g).coeff α = c ^ α.degree * g.coeff α := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum, coeff_sum, Finset.sum_eq_single α]
  · rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    have hprod : (∏ k ∈ α.support, (C c * (X k : MvPolynomial σ K)) ^ α k) =
        C (c ^ α.degree) * monomial α 1 := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, monomial_eq, map_one, one_mul,
        Finsupp.prod]
    rw [hprod, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_monomial, ite_eq_left rfl, mul_one,
      mul_comm]
  · intro β _ hβα
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    have hprod : (∏ k ∈ β.support, (C c * (X k : MvPolynomial σ K)) ^ β k) =
        C (c ^ β.degree) * monomial β 1 := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, monomial_eq, map_one, one_mul,
        Finsupp.prod]
    rw [hprod, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_monomial, ite_eq_right hβα, mul_zero]
  · intro hnot
    simp [notMem_support_iff.mp hnot]

/-- Rescaling a point by a nonzero scalar preserves the vanishing order of any homogeneous
polynomial. -/
theorem orderAt_smul_of_isHomogeneous {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d)
    {c : K} (hc : c ≠ 0) (a : σ → K) :
    f.orderAt (c • a) = f.orderAt a := by
  have hsc : aeval (fun k : σ ↦ C c * X k) (taylor (c • a) f) = C (c ^ d) * taylor a f := by
    have h1 := hf.aeval_smul c (fun j : σ ↦ X j + C (a j))
    have h2 : aeval (c • fun j : σ ↦ X j + C (a j)) f =
        aeval (fun k : σ ↦ C c * X k) (taylor (c • a) f) := by
      rw [taylor_apply, ← AlgHom.comp_apply]
      congr 1
      ext j
      simp [Pi.smul_apply, smul_eq_C_mul]
    rw [← h2, h1, smul_eq_C_mul, map_pow, taylor_apply]
  refine eq_of_forall_le_iff fun n ↦ ?_
  rw [le_orderAt_iff, le_orderAt_iff]
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
  · have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff α) hsc
    rw [coeff_aeval_C_mul_X, coeff_C_mul, h α hα, mul_zero] at hcoeff
    exact (mul_eq_zero.mp hcoeff.symm).resolve_left (pow_ne_zero d hc)
  · have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff α) hsc
    rw [coeff_aeval_C_mul_X, coeff_C_mul, h α hα, mul_zero] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (pow_ne_zero α.degree hc)

/-- Any two homogeneous representatives of a projective point `P` have the same vanishing order
for every homogeneous polynomial `f`. -/
theorem orderAt_rep_eq_of_mk_eq {P : Projectivization K (σ → K)} {v : σ → K} (hv : v ≠ 0)
    (hP : Projectivization.mk K v hv = P) {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    f.orderAt P.rep = f.orderAt v := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K P.rep v P.rep_ne_zero hv).mp
    (P.mk_rep.trans hP.symm)
  rw [← hu]
  exact orderAt_smul_of_isHomogeneous hf u.ne_zero v

/-- **Zariski–Nagata criterion for a single projective point (homogeneous polynomials)**: a
homogeneous polynomial `f` of degree `d` belongs to `(projPointIdeal P).toIdeal ^ m` if and only if
`f` vanishes at `P.rep` to order at least `m`. -/
theorem mem_projPointIdeal_pow_iff_of_isHomogeneous {P : Projectivization K (σ → K)}
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (m : ℕ) :
    f ∈ (projPointIdeal P).toIdeal ^ m ↔ (m : ℕ∞) ≤ f.orderAt P.rep := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, P.rep i₀ ≠ 0 := by
    by_contra! h
    exact P.rep_ne_zero (_root_.funext h)
  let v : σ → K := (P.rep i₀)⁻¹ • P.rep
  have hv₀ : v i₀ = 1 := by simp [v, inv_mul_cancel₀ hi₀]
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (hv₀ ▸ congrFun h0 i₀)
  have hmk : Projectivization.mk K v hv_ne = P := by
    rw [← P.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨(P.rep i₀)⁻¹, rfl⟩
  rw [orderAt_rep_eq_of_mk_eq hv_ne hmk hf]
  let g : MvPolynomial σ K := coordShiftFwd i₀ v f
  have hg_hom : g.IsHomogeneous d := isHomogeneous_coordShiftFwd hf
  have hmem_iff : f ∈ (projPointIdeal P).toIdeal ^ m ↔ g ∈ coordVarIdeal (K := K) i₀ ^ m := by
    rw [projPointIdeal_eq_map_coordShiftInv hi₀, ← Ideal.map_pow, mem_map_coordShiftInv_iff]
  rw [hmem_iff, mem_coordVarIdeal_pow_iff]
  have hord_le₁ : g.orderAt (Pi.single i₀ 1) ≤ f.orderAt v := by
    have h1 := orderAt_le_orderAt_aeval
      (fun j : σ ↦ if j = i₀ then X i₀ else X j - C (v j) * X i₀) v g
    have hev : (fun j : σ ↦ eval v (if j = i₀ then X i₀ else X j - C (v j) * X i₀)) =
        Pi.single i₀ 1 := by
      ext j
      split_ifs with hji
      · subst hji; simp [hv₀]
      · simp [hji, hv₀]
    have haev : aeval (fun j : σ ↦ if j = i₀ then X i₀ else X j - C (v j) * X i₀) g = f :=
      coordShiftInv_comp_fwd i₀ v f
    rwa [hev, haev] at h1
  have hord_le₂ : f.orderAt v ≤ g.orderAt (Pi.single i₀ 1) := by
    have h1 := orderAt_le_orderAt_aeval
      (fun j : σ ↦ if j = i₀ then X i₀ else X j + C (v j) * X i₀) (Pi.single i₀ 1) f
    have hev :
        (fun j : σ ↦ eval (Pi.single i₀ 1) (if j = i₀ then X i₀ else X j + C (v j) * X i₀)) =
          v := by
      ext j
      split_ifs with hji
      · subst hji; simp [hv₀]
      · simp [hji]
    rwa [hev] at h1
  rw [← le_antisymm hord_le₁ hord_le₂]
  have htaylor_mon (α : σ →₀ ℕ) :
      taylor (Pi.single i₀ 1) (monomial α (g.coeff α)) =
        monomial (α.erase i₀) (g.coeff α) * (X i₀ + 1 : MvPolynomial σ K) ^ α i₀ := by
    have hα_eq : α = Finsupp.single i₀ (α i₀) + α.erase i₀ :=
      (Finsupp.single_add_erase i₀ α).symm
    conv_lhs =>
      arg 2
      arg 1
      rw [hα_eq, add_comm]
    rw [monomial_add_single, map_mul, map_pow, taylor_X]
    have her : aeval (fun j : σ ↦ X j + C ((Pi.single i₀ (1 : K)) j))
        (monomial (α.erase i₀) (g.coeff α)) = monomial (α.erase i₀) (g.coeff α) := by
      rw [aeval_monomial, algebraMap_eq, monomial_eq]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i₀ := by
        rintro rfl
        simp at hj
      simp [hji]
    rw [taylor_apply, her, Pi.single_eq_same, map_one]
  refine ⟨fun hdeg ↦ ?_, fun hord α hα ↦ ?_⟩
  · rw [le_orderAt_iff]
    intro β hβ
    rw [g.as_sum, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [htaylor_mon α]
    by_contra hcoeff_ne
    have hsupp := mem_support_iff.mpr hcoeff_ne
    obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hsupp)
    have hu_eq : u = α.erase i₀ := by
      rw [support_monomial, ite_eq_right (mem_support_iff.mp hα), Finset.mem_singleton] at hu
      exact hu
    subst hu_eq
    have hw_er : w.erase i₀ = 0 := by
      ext j
      by_cases hji : j = i₀
      · simp [hji]
      · rw [Finsupp.erase_ne hji, Finsupp.zero_apply]
        by_contra hwj
        have hdegOf : 0 < ((X i₀ + 1 : MvPolynomial σ K) ^ α i₀).degreeOf j :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero hwj) (monomial_le_degreeOf j hw)
        have hle : ((X i₀ + 1 : MvPolynomial σ K) ^ α i₀).degreeOf j ≤
            α i₀ * (X i₀ + 1 : MvPolynomial σ K).degreeOf j := degreeOf_pow_le j _ _
        have h0 : (X i₀ + 1 : MvPolynomial σ K).degreeOf j = 0 := by
          have h1 : (X i₀ + 1 : MvPolynomial σ K).degreeOf j ≤ 0 :=
            (degreeOf_add_le j (X i₀ : MvPolynomial σ K) 1).trans
              (by simp [degreeOf_X, hji])
          exact Nat.eq_zero_of_le_zero h1
        rw [h0, mul_zero] at hle
        omega
    have hdeg_le : (α.erase i₀).degree ≤ (α.erase i₀ + w).degree := by
      rw [map_add]
      exact Nat.le_add_right _ _
    have hm_le : (m : ℕ∞) ≤ ((α.erase i₀ + w).degree : ℕ∞) := by
      exact_mod_cast (hdeg α hα).trans hdeg_le
    exact not_lt_of_ge hm_le hβ
  · by_contra! hlt
    let S : Finset (σ →₀ ℕ) := g.support.filter fun u ↦ (u.erase i₀).degree < m
    have hS_ne : S.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hα, hlt⟩⟩
    obtain ⟨αstar, hαstarS, _⟩ :=
      Finset.exists_min_image S (fun u ↦ (u.erase i₀).degree) hS_ne
    have hαstar_supp : αstar ∈ g.support := (Finset.mem_filter.mp hαstarS).1
    have hαstar_lt : (αstar.erase i₀).degree < m := (Finset.mem_filter.mp hαstarS).2
    let βstar : σ →₀ ℕ := αstar.erase i₀
    have hcoeff_beta : (taylor (Pi.single i₀ 1) g).coeff βstar = g.coeff αstar := by
      conv_lhs => rw [g.as_sum]
      rw [map_sum, coeff_sum]
      rw [Finset.sum_eq_single αstar]
      · rw [htaylor_mon αstar, mul_comm, ← zero_add βstar, coeff_mul_monomial]
        have hconst : ((X i₀ + 1 : MvPolynomial σ K) ^ αstar i₀).coeff 0 = 1 := by
          rw [← constantCoeff_eq, map_pow, map_add, constantCoeff_X, map_one, zero_add, one_pow]
        rw [hconst, one_mul]
      · intro u hu hne
        rw [htaylor_mon u]
        by_contra hcoeff_ne
        obtain ⟨u', hu', w, hw, huw⟩ :=
          Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr hcoeff_ne))
        have hu'_eq : u' = u.erase i₀ := by
          rw [support_monomial, ite_eq_right (mem_support_iff.mp hu), Finset.mem_singleton] at hu'
          exact hu'
        subst hu'_eq
        have hw_i₀ : w i₀ = 0 := by
          have h1 := congrArg (fun z : σ →₀ ℕ ↦ z i₀) huw
          simp only [βstar, Finsupp.add_apply, Finsupp.erase_same, zero_add] at h1
          exact h1
        have hw_er : w.erase i₀ = 0 := by
          ext j
          by_cases hji : j = i₀
          · simp [hji]
          · rw [Finsupp.erase_ne hji, Finsupp.zero_apply]
            by_contra hwj
            have hdegOf : 0 < ((X i₀ + 1 : MvPolynomial σ K) ^ u i₀).degreeOf j :=
              lt_of_lt_of_le (Nat.pos_of_ne_zero hwj) (monomial_le_degreeOf j hw)
            have hle : ((X i₀ + 1 : MvPolynomial σ K) ^ u i₀).degreeOf j ≤
                u i₀ * (X i₀ + 1 : MvPolynomial σ K).degreeOf j := degreeOf_pow_le j _ _
            have h0 : (X i₀ + 1 : MvPolynomial σ K).degreeOf j = 0 := by
              have h1 : (X i₀ + 1 : MvPolynomial σ K).degreeOf j ≤ 0 :=
                (degreeOf_add_le j (X i₀ : MvPolynomial σ K) 1).trans
                  (by simp [degreeOf_X, hji])
              exact Nat.eq_zero_of_le_zero h1
            rw [h0, mul_zero] at hle
            omega
        have hw0 : w = 0 := by
          have h1 := (Finsupp.single_add_erase i₀ w).symm
          rw [hw_i₀, hw_er, Finsupp.single_zero, zero_add] at h1
          exact h1
        rw [hw0, add_zero] at huw
        have hu_deg : u.degree = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hg_hom (mem_support_iff.mp hu)
        have hαstar_deg : αstar.degree = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hg_hom (mem_support_iff.mp hαstar_supp)
        have hu_i₀ : u i₀ = αstar i₀ := by
          have h1 : u i₀ + (u.erase i₀).degree = d := by
            rw [← Finsupp.degree_single i₀ (u i₀), ← map_add, Finsupp.single_add_erase]
            exact hu_deg
          have h2 : αstar i₀ + βstar.degree = d := by
            rw [← Finsupp.degree_single i₀ (αstar i₀), ← map_add, Finsupp.single_add_erase]
            exact hαstar_deg
          rw [huw] at h1
          omega
        have hueq : u = αstar := by
          rw [← Finsupp.single_add_erase i₀ u, ← Finsupp.single_add_erase i₀ αstar, hu_i₀, huw]
        exact hne hueq
      · intro hnot
        exact False.elim (hnot hαstar_supp)
    have hzero_coeff := (le_orderAt_iff.mp hord) βstar (by exact_mod_cast hαstar_lt)
    rw [hcoeff_beta] at hzero_coeff
    exact mem_support_iff.mp hαstar_supp hzero_coeff

private lemma isHomogeneous_projPointIdeal_pow (P : Projectivization K (σ → K)) (m : ℕ) :
    ((projPointIdeal P).toIdeal ^ m).IsHomogeneous (homogeneousSubmodule σ K) := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top (𝒜 := homogeneousSubmodule σ K)
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul (projPointIdeal P).isHomogeneous

/-- **Zariski–Nagata criterion for a single projective point (arbitrary polynomials)**: an
arbitrary polynomial `f : MvPolynomial σ K` belongs to `(projPointIdeal P).toIdeal ^ m` if and
only if every homogeneous component of `f` vanishes at `P.rep` to order at least `m`. -/
theorem mem_projPointIdeal_pow_iff (P : Projectivization K (σ → K))
    (f : MvPolynomial σ K) (m : ℕ) :
    f ∈ (projPointIdeal P).toIdeal ^ m ↔
      ∀ d : ℕ, (m : ℕ∞) ≤ (homogeneousComponent d f).orderAt P.rep := by
  refine ⟨fun hf d ↦ ?_, fun hall ↦ ?_⟩
  · exact (mem_projPointIdeal_pow_iff_of_isHomogeneous
      (homogeneousComponent_isHomogeneous d f) m).mp
      (homogeneousComponent_mem_of_mem (isHomogeneous_projPointIdeal_pow P m) hf d)
  · rw [← sum_homogeneousComponent f]
    exact Ideal.sum_mem _ fun d _ ↦
      (mem_projPointIdeal_pow_iff_of_isHomogeneous
        (homogeneousComponent_isHomogeneous d f) m).mpr (hall d)

private lemma projPointIdeal_eq_of_le {P Q : Projectivization K (σ → K)}
    (hle : (projPointIdeal P).toIdeal ≤ (projPointIdeal Q).toIdeal) :
    P = Q := by
  have hle' : homogEvalIdeal P.rep ≤ homogEvalIdeal Q.rep := hle
  obtain ⟨c, hc⟩ := (homogEvalIdeal_le_iff P.rep_ne_zero).mp hle'
  symm
  rw [← Q.mk_rep, ← P.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨c, hc.symm⟩

private lemma prod_projPointIdeal_le_iInf (X : Finset (Projectivization K (σ → K))) :
    (∏ P ∈ X, (projPointIdeal P).toIdeal) ≤
      ⨅ P ∈ X, (projPointIdeal P).toIdeal := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert P S hPS ih =>
    rw [Finset.prod_insert hPS, Finset.iInf_insert]
    exact le_inf Ideal.mul_le_left (Ideal.mul_le_right.trans ih)

/-- The minimal prime ideals of the vanishing ideal `(projPointsIdeal X).toIdeal` of a finite set
`X` of projective points are precisely the point ideals `(projPointIdeal P).toIdeal` for `P ∈ X`. -/
theorem minimalPrimes_projPointsIdeal (X : Finset (Projectivization K (σ → K))) :
    ((projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal).minimalPrimes =
      (fun P ↦ (projPointIdeal P).toIdeal) '' (X : Set (Projectivization K (σ → K))) := by
  ext Q
  simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
    projPointsIdeal_def, HomogeneousIdeal.toIdeal_iInf₂]
  refine ⟨fun ⟨⟨hQprime, hle⟩, hmin⟩ ↦ ?_, ?_⟩
  · have hprod : (∏ P ∈ X, (projPointIdeal P).toIdeal) ≤ Q :=
      (prod_projPointIdeal_le_iInf X).trans hle
    obtain ⟨P, hPX, hPQ⟩ := (hQprime.prod_le).mp hprod
    refine ⟨P, hPX, le_antisymm hPQ (hmin ⟨isPrime_projPointIdeal P, ?_⟩ hPQ)⟩
    exact iInf₂_le P hPX
  · rintro ⟨P, hPX, rfl⟩
    refine ⟨⟨isPrime_projPointIdeal P, iInf₂_le P hPX⟩, fun Q' ⟨hQ'prime, hleQ'⟩ hQ'P ↦ ?_⟩
    have hprod : (∏ P' ∈ X, (projPointIdeal P').toIdeal) ≤ Q' :=
      (prod_projPointIdeal_le_iInf X).trans hleQ'
    obtain ⟨P', hP'X, hP'Q'⟩ := (hQ'prime.prod_le).mp hprod
    have hP'_eq : P' = P := projPointIdeal_eq_of_le (hP'Q'.trans hQ'P)
    subst hP'_eq
    exact hP'Q'

/-- **Minimal-prime symbolic powers of a finite set of projective points**: for any finite set `X`
of projective points and any `m : ℕ`,
`((projPointsIdeal X).toIdeal).minimalSymbolicPow m = ⨅ P ∈ X, ((projPointIdeal P).toIdeal) ^ m`. -/
theorem minimalSymbolicPow_projPointsIdeal (X : Finset (Projectivization K (σ → K))) (m : ℕ) :
    ((projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal).minimalSymbolicPow m =
      ⨅ P ∈ X, ((projPointIdeal P).toIdeal) ^ m := by
  ext f
  rw [Ideal.mem_minimalSymbolicPow_iff_forall, minimalPrimes_projPointsIdeal]
  simp only [Set.mem_image, Finset.mem_coe, Ideal.mem_iInf]
  refine ⟨fun h P hPX ↦ ?_, fun h Q hQ ⟨P, hPX, hQP⟩ ↦ ?_⟩
  · have hP : (projPointIdeal P).toIdeal.IsPrime := isPrime_projPointIdeal P
    rw [← symbolicPow_projPointIdeal P m]
    exact @h (projPointIdeal P).toIdeal hP ⟨P, hPX, rfl⟩
  · subst hQP
    rw [symbolicPow_projPointIdeal P m]
    exact h P hPX

/-- **Zariski–Nagata theorem for finite sets of projective points**: a homogeneous polynomial `f`
of degree `d` belongs to `((projPointsIdeal X).toIdeal).minimalSymbolicPow m` if and only if `f`
vanishes to order at least `m` at `P.rep` for every `P ∈ X`. -/
theorem mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
    (X : Finset (Projectivization K (σ → K))) {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (m : ℕ) :
    f ∈ ((projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal).minimalSymbolicPow m ↔
      ∀ P ∈ X, (m : ℕ∞) ≤ f.orderAt P.rep := by
  rw [minimalSymbolicPow_projPointsIdeal, Ideal.mem_iInf]
  refine forall_congr' fun P ↦ ?_
  rw [Ideal.mem_iInf]
  refine forall_congr' fun _ ↦ ?_
  exact mem_projPointIdeal_pow_iff_of_isHomogeneous hf m

/-- Every minimal-prime symbolic power of `(projPointsIdeal X).toIdeal` is a homogeneous ideal. -/
theorem isHomogeneous_minimalSymbolicPow_projPointsIdeal
    (X : Finset (Projectivization K (σ → K))) (m : ℕ) :
    (((projPointsIdeal
      (X : Set (Projectivization K (σ → K)))).toIdeal).minimalSymbolicPow m).IsHomogeneous
      (homogeneousSubmodule σ K) :=
  (projPointsIdeal (X : Set (Projectivization K (σ → K)))).isHomogeneous.minimalSymbolicPow m

private lemma exists_linear_mem_projPointIdeal [Nontrivial σ] (P : Projectivization K (σ → K)) :
    ∃ L : MvPolynomial σ K, L ≠ 0 ∧ L.IsHomogeneous 1 ∧ L ∈ (projPointIdeal P).toIdeal := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, P.rep i₀ ≠ 0 := by
    by_contra! h
    exact P.rep_ne_zero (_root_.funext h)
  obtain ⟨j, hji⟩ := exists_ne i₀
  let L : MvPolynomial σ K := C (P.rep j) * X i₀ - C (P.rep i₀) * X j
  have hL0 : L ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (Finsupp.single j 1)) h0
    have hij : Finsupp.single j 1 ≠ Finsupp.single i₀ 1 :=
      fun heq ↦ hji ((Finsupp.single_left_inj one_ne_zero).mp heq)
    simp only [L, coeff_sub, coeff_C_mul, coeff_X, ite_eq_right hij.symm, mul_zero,
      zero_sub, neg_eq_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    simp only [↓reduceIte, mul_one] at hc
    exact hi₀ hc
  have hLhom : L.IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X (P.rep j) i₀).sub (isHomogeneous_C_mul_X (P.rep i₀) j)
  have hLP : L ∈ (projPointIdeal P).toIdeal := by
    rw [HomogeneousIdeal.mem_iff,
      mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep hLhom]
    simp only [L, map_sub, map_mul, eval_C, eval_X]; ring
  exact ⟨L, hL0, hLhom, hLP⟩

/-- Whenever `Nontrivial σ`, every minimal-prime symbolic power of `(projPointsIdeal X).toIdeal`
for a finite point set `X` is nonzero. -/
theorem minimalSymbolicPow_projPointsIdeal_ne_bot [Nontrivial σ]
    (X : Finset (Projectivization K (σ → K))) (m : ℕ) :
    ((projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal).minimalSymbolicPow m ≠
      ⊥ := by
  classical
  choose L hL0 _ hLP using fun P : Projectivization K (σ → K) ↦ exists_linear_mem_projPointIdeal P
  let F : MvPolynomial σ K := ∏ P ∈ X, (L P) ^ m
  have hF0 : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ ↦ pow_ne_zero m (hL0 P)
  have hFmem :
      F ∈ ((projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal).minimalSymbolicPow
        m := by
    rw [minimalSymbolicPow_projPointsIdeal, Ideal.mem_iInf]
    intro P
    rw [Ideal.mem_iInf]
    intro hPX
    dsimp only [F]
    rw [← Finset.mul_prod_erase X _ hPX]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hLP P) m)
  exact (Submodule.ne_bot_iff _).mpr ⟨F, hFmem, hF0⟩

/-- For any finite set `X` of projective points over a field `K` (`[Nontrivial σ]`), the normalized
initial degrees `α(I(X)^{(m)}) / m` converge to the Waldschmidt constant `\widehat{α}(I(X))`. -/
theorem tendsto_initialDegree_projPointsIdeal_div [Nontrivial σ]
    (X : Finset (Projectivization K (σ → K))) :
    Filter.Tendsto
      (fun m : ℕ ↦
        ((((projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal).minimalSymbolicPow
            m).initialDegree (homogeneousSubmodule σ K)).toNat / (m : ℝ))
      Filter.atTop
      (nhds
        (((projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal).waldschmidtConstant
          (homogeneousSubmodule σ K))) :=
  Ideal.tendsto_initialDegree_minimalSymbolicPow_div
    (projPointsIdeal (X : Set (Projectivization K (σ → K)))).isHomogeneous
    (by
      have h1 := minimalSymbolicPow_projPointsIdeal_ne_bot X 1
      rw [minimalSymbolicPow_projPointsIdeal] at h1
      simpa [projPointsIdeal_def, HomogeneousIdeal.toIdeal_iInf₂] using h1)

/-- For a single projective point `P` in `ℙ(σ → K)` with `Nontrivial σ`, the initial degree of
`((projPointIdeal P).toIdeal).minimalSymbolicPow m` equals `m`. -/
theorem initialDegree_minimalSymbolicPow_projPointIdeal [Nontrivial σ]
    (P : Projectivization K (σ → K)) (m : ℕ) :
    (((projPointIdeal P).toIdeal).minimalSymbolicPow m).initialDegree
      (homogeneousSubmodule σ K) = m := by
  have : (projPointIdeal P).toIdeal.IsPrime := isPrime_projPointIdeal P
  rw [Ideal.minimalSymbolicPow_of_isPrime, symbolicPow_projPointIdeal]
  refine le_antisymm ?_ ?_
  · obtain ⟨L, hL0, hLhom, hLP⟩ := exists_linear_mem_projPointIdeal P
    have hpow_hom : (L ^ m).IsHomogeneous m := by
      simpa only [one_mul] using hLhom.pow m
    exact Ideal.initialDegree_le_of_mem (Ideal.pow_mem_pow hLP m)
      ((mem_homogeneousSubmodule m _).mpr hpow_hom) (pow_ne_zero m hL0)
  · rw [Ideal.le_initialDegree_iff]
    intro d hd f hfI hf𝒜
    by_contra hf0
    have hfhom : f.IsHomogeneous d := (mem_homogeneousSubmodule d f).mp hf𝒜
    have hord_ge : (m : ℕ∞) ≤ f.orderAt P.rep :=
      (mem_projPointIdeal_pow_iff_of_isHomogeneous hfhom m).mp hfI
    have hord_le : f.orderAt P.rep ≤ (d : ℕ∞) := by
      rw [← hfhom.totalDegree hf0]
      exact orderAt_le_totalDegree hf0 P.rep
    exact (hord_ge.trans hord_le).not_gt hd

/-- The Waldschmidt constant of a single projective point ideal `(projPointIdeal P).toIdeal`
(`Nontrivial σ`) equals `1`. -/
theorem waldschmidtConstant_projPointIdeal [Nontrivial σ]
    (P : Projectivization K (σ → K)) :
    ((projPointIdeal P).toIdeal).waldschmidtConstant (homogeneousSubmodule σ K) = 1 := by
  rw [Ideal.waldschmidtConstant_def]
  have himg :
      ((fun m : ℕ ↦
        ((((projPointIdeal P).toIdeal).minimalSymbolicPow m).initialDegree
          (homogeneousSubmodule σ K)).toNat / (m : ℝ)) '' Set.Ici 1) = {1} := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff,
      initialDegree_minimalSymbolicPow_projPointIdeal, ENat.toNat_natCast]
    refine ⟨?_, fun hx ↦ ⟨1, le_rfl, by simp [hx]⟩⟩
    rintro ⟨m, hm, rfl⟩
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  rw [himg, csInf_singleton]

end ProjectivePointPowers

end MvPolynomial

/-! ### 3. Demailly's Conjecture, Chudnovsky's Conjecture, and Single-Point Verification -/

namespace Ideal

section DemaillyAndChudnovsky

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Predicate asserting that an ideal `I` in `MvPolynomial (Fin (N + 1)) K` satisfies Demailly's
symbolic-power initial-degree inequality at order `m`:
`(α(I^{(m)}) + N - 1) / (m + N - 1) ≤ \widehat{α}(I)`. -/
noncomputable def SatisfiesDemaillyBound {K : Type*} [Field K]
    (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) K)) (m : ℕ) : Prop :=
  ((((I.minimalSymbolicPow m).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat : ℝ) +
    (N : ℝ) - 1) / ((m : ℝ) + (N : ℝ) - 1) ≤
    I.waldschmidtConstant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)

/-- Definitional expansion of `Ideal.SatisfiesDemaillyBound`. -/
theorem satisfiesDemaillyBound_def {K : Type*} [Field K]
    (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) K)) (m : ℕ) :
    SatisfiesDemaillyBound N I m =
      (((((I.minimalSymbolicPow m).initialDegree
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat : ℝ) +
        (N : ℝ) - 1) / ((m : ℝ) + (N : ℝ) - 1) ≤
        I.waldschmidtConstant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) :=
  rfl

/-- Characterization of `Ideal.SatisfiesDemaillyBound`. -/
@[simp]
theorem satisfiesDemaillyBound_iff {K : Type*} [Field K]
    (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) K)) (m : ℕ) :
    SatisfiesDemaillyBound N I m ↔
      ((((I.minimalSymbolicPow m).initialDegree
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat : ℝ) +
        (N : ℝ) - 1) / ((m : ℝ) + (N : ℝ) - 1) ≤
        I.waldschmidtConstant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
  Iff.rfl

/-- **Demailly's conjecture** (Demailly, *Bull. Soc. Math. France* 110 (1982), 75–102) in `ℙ^N_K`:
for every nonempty finite set `X` of projective points and every `m ≥ 1`,
`(α(I(X)^{(m)}) + N - 1) / (m + N - 1) ≤ \widehat{α}(I(X))`. -/
def DemaillyConjectureOver (K : Type*) [Field K] (N : ℕ) : Prop :=
  ∀ (X : Finset (Projectivization K (Fin (N + 1) → K))), X.Nonempty →
    ∀ m : ℕ, 1 ≤ m →
      SatisfiesDemaillyBound N
        (MvPolynomial.projPointsIdeal (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal m

/-- Definitional expansion of `Ideal.DemaillyConjectureOver`. -/
theorem demaillyConjectureOver_def (K : Type*) [Field K] (N : ℕ) :
    DemaillyConjectureOver K N =
      ∀ (X : Finset (Projectivization K (Fin (N + 1) → K))), X.Nonempty →
        ∀ m : ℕ, 1 ≤ m →
          SatisfiesDemaillyBound N
            (MvPolynomial.projPointsIdeal
              (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal m :=
  rfl

/-- Characterization of `Ideal.DemaillyConjectureOver`. -/
theorem demaillyConjectureOver_iff (K : Type*) [Field K] (N : ℕ) :
    DemaillyConjectureOver K N ↔
      ∀ (X : Finset (Projectivization K (Fin (N + 1) → K))), X.Nonempty →
        ∀ m : ℕ, 1 ≤ m →
          SatisfiesDemaillyBound N
            (MvPolynomial.projPointsIdeal
              (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal m :=
  Iff.rfl

/-- **Chudnovsky's conjecture** (Chudnovsky, *Séminaire sur les Nombres Transcendants*, 1979) in
`ℙ^N_K`: the `m = 1` case of Demailly's conjecture, asserting
`(α(I(X)) + N - 1) / N ≤ \widehat{α}(I(X))` for every nonempty finite set `X` of projective
points. -/
def ChudnovskyConjectureOver (K : Type*) [Field K] (N : ℕ) : Prop :=
  ∀ (X : Finset (Projectivization K (Fin (N + 1) → K))), X.Nonempty →
    SatisfiesDemaillyBound N
      (MvPolynomial.projPointsIdeal (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal 1

/-- Definitional expansion of `Ideal.ChudnovskyConjectureOver`. -/
theorem chudnovskyConjectureOver_def (K : Type*) [Field K] (N : ℕ) :
    ChudnovskyConjectureOver K N =
      ∀ (X : Finset (Projectivization K (Fin (N + 1) → K))), X.Nonempty →
        SatisfiesDemaillyBound N
          (MvPolynomial.projPointsIdeal
            (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal 1 :=
  rfl

/-- Characterization of `Ideal.ChudnovskyConjectureOver`. -/
theorem chudnovskyConjectureOver_iff (K : Type*) [Field K] (N : ℕ) :
    ChudnovskyConjectureOver K N ↔
      ∀ (X : Finset (Projectivization K (Fin (N + 1) → K))), X.Nonempty →
        SatisfiesDemaillyBound N
          (MvPolynomial.projPointsIdeal
            (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal 1 :=
  Iff.rfl

/-- Demailly's conjecture in `ℙ^N_K` implies Chudnovsky's conjecture in `ℙ^N_K` (`m = 1`). -/
theorem DemaillyConjectureOver.chudnovskyConjectureOver {K : Type*} [Field K] {N : ℕ}
    (h : DemaillyConjectureOver K N) :
    ChudnovskyConjectureOver K N :=
  fun X hX ↦ h X hX 1 le_rfl

/-- Every single projective point `P` in `ℙ^N_K` (`1 ≤ N`) satisfies Demailly's bound at every
order `m ≥ 1` (with equality `1 ≤ 1`). -/
theorem satisfiesDemaillyBound_projPointIdeal {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    (P : Projectivization K (Fin (N + 1) → K)) {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesDemaillyBound N (MvPolynomial.projPointIdeal P).toIdeal m := by
  have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [satisfiesDemaillyBound_iff, MvPolynomial.initialDegree_minimalSymbolicPow_projPointIdeal,
    ENat.toNat_natCast, MvPolynomial.waldschmidtConstant_projPointIdeal]
  have hden : (m : ℝ) + (N : ℝ) - 1 ≠ 0 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith
  rw [div_self hden]

end DemaillyAndChudnovsky

end Ideal

end
