module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Coherent.MvPolynomial

/-!
# Valuation Ring Coherence and Nagata's Finite-Presentation Theorem

Over a commutative valuation domain `R`:
1. Every finitely generated torsion-free `R`-module is free (`free_of_finite_of_isTorsionFree`).
2. Every multivariate polynomial ring `MvPolynomial σ R` is a coherent ring
   (`isCoherentRing_mvPolynomial`), proved via homogenization, degreewise splitting, Hilbert basis
   over the residue field `κ(R)`, and Nakayama's lemma.
3. **Nagata's theorem** (`finitePresentation_of_finiteType_of_flat`): every flat finite-type
   `R`-algebra is of finite presentation over `R`, hence is a coherent ring
   (`isCoherentRing_of_finiteType_of_flat`).
-/

public section

open MvPolynomial

namespace ValuationRing

universe u v

section ModuleFree

/-- Every finitely generated torsion-free module over a valuation domain is free. -/
theorem free_of_finite_of_isTorsionFree {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [ValuationRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] :
    Module.Free R M := by
  have _ : Module.Flat R M :=
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  exact Module.free_of_flat_of_isLocalRing

end ModuleFree

section Homogenization

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Exponent vector in `Fin (n + 1) →₀ ℕ` obtained by prepending `d` at coordinate `0`. -/
noncomputable def prependExp {n : ℕ} (d : ℕ) (m : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.single 0 d + m.mapDomain Fin.succ

@[simp]
theorem prependExp_zero {n : ℕ} (d : ℕ) (m : Fin n →₀ ℕ) : prependExp d m 0 = d := by
  simp [prependExp, Finsupp.mapDomain_of_notMem_range]

@[simp]
theorem prependExp_succ {n : ℕ} (d : ℕ) (m : Fin n →₀ ℕ) (i : Fin n) :
    prependExp d m i.succ = m i := by
  rw [prependExp, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n) m i]
  split_ifs with h
  · exact absurd h.symm (Fin.succ_ne_zero i)
  · simp

theorem sum_prependExp {n : ℕ} (d : ℕ) (m : Fin n →₀ ℕ) :
    (prependExp d m).sum (fun _ k ↦ k) = d + m.sum (fun _ k ↦ k) := by
  rw [prependExp, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  congr 1
  · simp
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

/-- Dehomogenization `R[X₀, …, Xₙ] →ₐ[R] R[X₁, …, Xₙ]` setting `X₀ ↦ 1`. -/
noncomputable def dehomog : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin n) R) MvPolynomial.X)

@[simp]
theorem dehomog_X_zero : dehomog R n (MvPolynomial.X 0) = 1 := by
  simp [dehomog]

@[simp]
theorem dehomog_X_succ (i : Fin n) :
    dehomog R n (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [dehomog]

theorem dehomog_monomial (d : ℕ) (m : Fin n →₀ ℕ) (c : R) :
    dehomog R n (MvPolynomial.monomial (prependExp d m) c) = MvPolynomial.monomial m c := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : dehomog R n (MvPolynomial.C c) = MvPolynomial.C c := by simp [dehomog]
  rw [hC, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _), Fin.prod_univ_succ]
  · simp only [prependExp_zero, prependExp_succ, map_mul, map_pow, dehomog_X_zero,
      one_pow, one_mul, map_prod, dehomog_X_succ]
    symm
    rw [MvPolynomial.monomial_eq, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- Degree-`D` homogenization of a polynomial `p : R[X₁, …, Xₙ]`. -/
noncomputable def homog (D : ℕ) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 1)) R :=
  ∑ m ∈ p.support, MvPolynomial.monomial (prependExp (D - m.sum fun _ k ↦ k) m) (p.coeff m)

theorem homog_mem_homogeneousSubmodule {D : ℕ} {p : MvPolynomial (Fin n) R}
    (hp : p.totalDegree ≤ D) :
    homog R n D p ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R D := by
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  have hdeg : m.sum (fun _ k ↦ k) ≤ D := by
    have h1 : m.sum (fun _ k ↦ k) ≤ p.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hm
    exact h1.trans hp
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
  have hw : (prependExp (D - m.sum fun _ k ↦ k) m).sum (fun _ k ↦ k • 1) =
      (prependExp (D - m.sum fun _ k ↦ k) m).sum (fun _ k ↦ k) := by
    refine Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hw, sum_prependExp]
  omega

theorem dehomog_homog (D : ℕ) (p : MvPolynomial (Fin n) R) :
    dehomog R n (homog R n D p) = p := by
  rw [homog, map_sum]
  calc ∑ m ∈ p.support, dehomog R n
        (MvPolynomial.monomial (prependExp (D - m.sum fun _ k ↦ k) m) (p.coeff m))
      = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) :=
        Finset.sum_congr rfl fun m _ ↦ dehomog_monomial R n _ m (p.coeff m)
    _ = p := (MvPolynomial.as_sum p).symm

theorem isHomogeneous_eq_zero_of_dehomog_eq_zero {D : ℕ}
    {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R D)
    (h0 : dehomog R n F = 0) : F = 0 := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hF
  ext β
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases hβ : β ∈ F.support
  · have hdeg : ∑ i : Fin (n + 1), β i = D := by
      have hw := hF (MvPolynomial.mem_support_iff.mp hβ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
      simpa [smul_eq_mul, mul_one] using hw
    let m : Fin n →₀ ℕ := β.comapDomain Fin.succ (Fin.succ_injective (n := n)).injOn
    have hm_sum : m.sum (fun _ k ↦ k) = ∑ i : Fin n, β i.succ := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finsupp.comapDomain_apply _ _ _ _
    have hβ_eq : prependExp (D - m.sum fun _ k ↦ k) m = β := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · rw [prependExp_zero, hm_sum]
        have hsplit : ∑ x : Fin (n + 1), β x = β 0 + ∑ i : Fin n, β i.succ :=
          Fin.sum_univ_succ β
        omega
      · rw [prependExp_succ]
        exact Finsupp.comapDomain_apply _ _ _ _
    have hcoeff : (dehomog R n F).coeff m = F.coeff β := by
      conv_lhs => rw [MvPolynomial.as_sum F, map_sum]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single β]
      · rw [← hβ_eq, dehomog_monomial, MvPolynomial.coeff_monomial]
        simp
      · intro γ hγ hγβ
        have hγdeg : ∑ i : Fin (n + 1), γ i = D := by
          have hw := hF (MvPolynomial.mem_support_iff.mp hγ)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
          simpa [smul_eq_mul, mul_one] using hw
        let mγ : Fin n →₀ ℕ :=
          γ.comapDomain Fin.succ (Fin.succ_injective (n := n)).injOn
        have hmγ_ne : mγ ≠ m := by
          intro heq
          apply hγβ
          ext j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · have hs1 := Fin.sum_univ_succ γ
            have hs2 := Fin.sum_univ_succ β
            have hsucc : ∀ i : Fin n, γ i.succ = β i.succ := fun i ↦ by
              have := DFunLike.congr_fun heq i
              simpa [mγ, m] using this
            have hsum_eq : ∑ i : Fin n, γ i.succ = ∑ i : Fin n, β i.succ :=
              Finset.sum_congr rfl fun i _ ↦ hsucc i
            omega
          · have := DFunLike.congr_fun heq i
            simpa [mγ, m] using this
        have hmγ_sum : mγ.sum (fun _ k ↦ k) = ∑ i : Fin n, γ i.succ := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          refine Finset.sum_congr rfl fun i _ ↦ Finsupp.comapDomain_apply _ _ _ _
        have hγ_eq : prependExp (D - mγ.sum fun _ k ↦ k) mγ = γ := by
          ext j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · rw [prependExp_zero, hmγ_sum]
            have hsplit := Fin.sum_univ_succ γ
            omega
          · rw [prependExp_succ]
            exact Finsupp.comapDomain_apply _ _ _ _
        rw [← hγ_eq, dehomog_monomial, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exact absurd heq hmγ_ne
        · rfl
      · intro hβn; exact absurd hβ hβn
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact hcoeff.symm
  · exact Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hβ)

end Homogenization

section GradedCoherence

theorem homogeneousSubmodule_finite {R : Type u} [CommRing R] (m : ℕ) (e : ℕ) :
    Module.Finite R (MvPolynomial.homogeneousSubmodule (Fin m) R e) := by
  classical
  let mkExp (f : Fin m → Fin (e + 1)) : Fin m →₀ ℕ := ∑ i : Fin m, Finsupp.single i (f i : ℕ)
  let mkGen (f : Fin m → Fin (e + 1)) : MvPolynomial.homogeneousSubmodule (Fin m) R e :=
    if h : ∑ i, (f i : ℕ) = e then
      ⟨MvPolynomial.monomial (mkExp f) 1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        refine MvPolynomial.isHomogeneous_monomial _ ?_
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simpa [mkExp, Finset.sum_apply, Finsupp.single_apply, smul_eq_mul, mul_one] using h⟩
    else 0
  let W : Set (MvPolynomial.homogeneousSubmodule (Fin m) R e) := Set.range mkGen
  have hW : W.Finite := Set.finite_range _
  refine ⟨⟨hW.toFinset, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨p, hp⟩ _
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  have hsum : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin m) R e) =
      ∑ α ∈ p.support.attach, p.coeff α.1 •
        (⟨MvPolynomial.monomial α.1 1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          refine MvPolynomial.isHomogeneous_monomial _ ?_
          rw [Finsupp.degree_eq_weight_one]
          exact hp (MvPolynomial.mem_support_iff.mp α.2)⟩ :
          MvPolynomial.homogeneousSubmodule (Fin m) R e) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
    rw [Finset.sum_attach p.support (fun α ↦ MvPolynomial.monomial α (p.coeff α))]
    exact MvPolynomial.as_sum p
  rw [hsum]
  refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  have hw := hp (MvPolynomial.mem_support_iff.mp α.2)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
  have hsumα : ∑ i : Fin m, α.1 i = e := by simpa [smul_eq_mul, mul_one] using hw
  have hlt : ∀ i : Fin m, α.1 i < e + 1 := fun i ↦ by
    have hle : α.1 i ≤ ∑ j : Fin m, α.1 j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  let f : Fin m → Fin (e + 1) := fun i ↦ ⟨α.1 i, hlt i⟩
  refine ⟨f, ?_⟩
  have hf_sum : ∑ i : Fin m, (f i : ℕ) = e := hsumα
  have hf_exp : mkExp f = α.1 := by
    ext i
    simp [mkExp, f]
  dsimp only [mkGen]
  split_ifs
  exact Subtype.ext (congrArg (fun x ↦ (MvPolynomial.monomial x (1 : R) :
    MvPolynomial (Fin m) R)) hf_exp)

private lemma homogeneousComponent_X_mul {R : Type*} [CommRing R] {σ : Type*} (t : σ)
    (e : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent (e + 1) (MvPolynomial.X t * p) =
      MvPolynomial.X t * MvPolynomial.homogeneousComponent e p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, Finset.mul_sum, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hXt : (MvPolynomial.X t : MvPolynomial σ R) =
      MvPolynomial.monomial (Finsupp.single t 1) 1 := rfl
  rw [hXt, MvPolynomial.monomial_mul_monomial, one_mul]
  have hdeg : (Finsupp.single t 1 + α).degree = α.degree + 1 := by
    simp_rw [Finsupp.degree_eq_weight_one]
    rw [map_add]
    simp [Finsupp.weight_apply, add_comm]
  have hlhs := MvPolynomial.homogeneousComponent_of_mem
    ((MvPolynomial.mem_homogeneousSubmodule (R := R) (σ := σ) (α.degree + 1) _).mpr
      (MvPolynomial.isHomogeneous_monomial (R := R) (p.coeff α) hdeg)) (m := e + 1)
  have hrhs := MvPolynomial.homogeneousComponent_of_mem
    ((MvPolynomial.mem_homogeneousSubmodule (R := R) (σ := σ) α.degree _).mpr
      (MvPolynomial.isHomogeneous_monomial (R := R) (p.coeff α) rfl)) (m := e)
  rw [hlhs, hrhs]
  by_cases h : e = α.degree
  · simp [h, MvPolynomial.monomial_mul_monomial]
  · simp [h]

private lemma homogeneousComponent_zero_X_mul {R : Type*} [CommRing R] {σ : Type*} (t : σ)
    (p : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent 0 (MvPolynomial.X t * p) = 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hXt : (MvPolynomial.X t : MvPolynomial σ R) =
      MvPolynomial.monomial (Finsupp.single t 1) 1 := rfl
  rw [hXt, MvPolynomial.monomial_mul_monomial, one_mul]
  have hdeg : (Finsupp.single t 1 + α).degree = α.degree + 1 := by
    simp_rw [Finsupp.degree_eq_weight_one]
    rw [map_add]
    simp [Finsupp.weight_apply, add_comm]
  rw [MvPolynomial.homogeneousComponent_of_mem
    ((MvPolynomial.mem_homogeneousSubmodule (R := R) (σ := σ) (α.degree + 1) _).mpr
      (MvPolynomial.isHomogeneous_monomial (R := R) (p.coeff α) hdeg)) (m := 0)]
  simp

private lemma homogeneousComponent_smul_of_isHomogeneous {R : Type*} [CommRing R] {σ : Type*}
    {d e : ℕ} {w s : MvPolynomial σ R} (hw : MvPolynomial.IsHomogeneous w d) :
    MvPolynomial.homogeneousComponent e (s * w) =
      if d ≤ e then MvPolynomial.homogeneousComponent (e - d) s * w else 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum s, Finset.sum_mul, map_sum]
  have hsum : (if d ≤ e then MvPolynomial.homogeneousComponent (e - d) s * w else 0) =
      ∑ α ∈ s.support,
        (if d ≤ e then MvPolynomial.homogeneousComponent (e - d)
          (MvPolynomial.monomial α (s.coeff α)) * w else 0) := by
    split_ifs with hde
    · conv_lhs => rw [MvPolynomial.as_sum s, map_sum, Finset.sum_mul]
    · simp
  rw [hsum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmon : MvPolynomial.IsHomogeneous (MvPolynomial.monomial α (s.coeff α)) α.degree :=
    MvPolynomial.isHomogeneous_monomial (s.coeff α) rfl
  have hmul : MvPolynomial.IsHomogeneous (MvPolynomial.monomial α (s.coeff α) * w)
      (α.degree + d) := hmon.mul hw
  rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hmul),
    MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hmon)]
  split_ifs <;> first | rfl | omega | simp [zero_mul]

private lemma exists_lift_homogeneous_map {R Sκ : Type*} [CommRing R] [CommRing Sκ]
    (ρ : R →+* Sκ) (hρ : Function.Surjective ρ) {σ : Type*} (d : ℕ)
    (q : MvPolynomial σ Sκ) (hq : MvPolynomial.IsHomogeneous q d) :
    ∃ Q ∈ MvPolynomial.homogeneousSubmodule σ R d, MvPolynomial.map ρ Q = q := by
  choose lift hlift using hρ
  let Q : MvPolynomial σ R := ∑ α ∈ q.support, MvPolynomial.monomial α (lift (q.coeff α))
  refine ⟨Q, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun α hα ↦ ?_
    rw [MvPolynomial.mem_homogeneousSubmodule]
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact hq (MvPolynomial.mem_support_iff.mp hα)
  · dsimp only [Q]
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum q]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.map_monomial, hlift]

/-- Master graded finite-generation lemma over a valuation domain:
if `K ≤ (Fin k → R[X₀, …, Xₙ])` is a homogeneous `R[X₀, …, Xₙ]`-submodule such that for
every degree `e`, the degree-`e` quotient `(Fin k → S_e) ⧸ K_e` is `R`-torsion-free, then
`K` is finitely generated over `R[X₀, …, Xₙ]`. -/
private theorem graded_fg_of_torsionFree_quotient {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] (n k : ℕ)
    (K : Submodule (MvPolynomial (Fin (n + 1)) R) (Fin k → MvPolynomial (Fin (n + 1)) R))
    (hK_hom : ∀ (e : ℕ) (x : Fin k → MvPolynomial (Fin (n + 1)) R),
      x ∈ K → (fun i ↦ MvPolynomial.homogeneousComponent e (x i)) ∈ K)
    (hK_tf : ∀ e : ℕ,
      let Se := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R e
      let incl : (Fin k → Se) →ₗ[R] (Fin k → MvPolynomial (Fin (n + 1)) R) :=
        LinearMap.pi fun i ↦ Se.subtype.comp (LinearMap.proj i)
      Module.IsTorsionFree R ((Fin k → Se) ⧸ (K.restrictScalars R).comap incl)) :
    K.FG := by
  classical
  let S := MvPolynomial (Fin (n + 1)) R
  let κ := IsLocalRing.ResidueField R
  let Sκ := MvPolynomial (Fin (n + 1)) κ
  let ρ : R →+* κ := IsLocalRing.residue R
  let Se (e : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R e
  let incl (e : ℕ) : (Fin k → Se e) →ₗ[R] (Fin k → S) :=
    LinearMap.pi fun i ↦ (Se e).subtype.comp (LinearMap.proj i)
  let Ke (e : ℕ) : Submodule R (Fin k → Se e) := (K.restrictScalars R).comap (incl e)
  have hKe_fg : ∀ e, (Ke e).FG := fun e ↦ by
    have _ : Module.Finite R (Se e) := homogeneousSubmodule_finite (n + 1) e
    have _ : Module.Finite R (Fin k → Se e) := inferInstance
    have _ : Module.IsTorsionFree R ((Fin k → Se e) ⧸ Ke e) := hK_tf e
    have _ : Module.Free R ((Fin k → Se e) ⧸ Ke e) := free_of_finite_of_isTorsionFree
    obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (Ke e).mkQ LinearMap.id
      (Submodule.mkQ_surjective _)
    let proj : (Fin k → Se e) →ₗ[R] Ke e :=
      { toFun := fun y ↦ ⟨y - sec ((Ke e).mkQ y), by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
            ← LinearMap.comp_apply, hsec, LinearMap.id_apply, sub_self]⟩
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun r a ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
    have hproj_surj : Function.Surjective proj := fun ⟨x, hx⟩ ↦
      ⟨x, Subtype.ext (by
        have hx0 : (Ke e).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
        change x - sec ((Ke e).mkQ x) = x
        rw [hx0, map_zero, sub_zero])⟩
    have _ : Module.Finite R (Ke e) := Module.Finite.of_surjective proj hproj_surj
    simpa [Submodule.map_subtype_top] using Module.Finite.fg_top.map (Ke e).subtype
  have hKe_ker_le : ∀ (e : ℕ) (x : Fin k → Se e), x ∈ Ke e →
      (∀ (i : Fin k) (α : Fin (n + 1) →₀ ℕ),
        (x i).1.coeff α ∈ IsLocalRing.maximalIdeal R) →
      x ∈ IsLocalRing.maximalIdeal R • Ke e := fun e x hx hcoeff ↦ by
    have _ : Module.Finite R (Se e) := homogeneousSubmodule_finite (n + 1) e
    have _ : Module.Finite R (Fin k → Se e) := inferInstance
    have _ : Module.IsTorsionFree R ((Fin k → Se e) ⧸ Ke e) := hK_tf e
    have _ : Module.Free R ((Fin k → Se e) ⧸ Ke e) := free_of_finite_of_isTorsionFree
    obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (Ke e).mkQ LinearMap.id
      (Submodule.mkQ_surjective _)
    let proj : (Fin k → Se e) →ₗ[R] (Fin k → Se e) := LinearMap.id - sec.comp (Ke e).mkQ
    have hproj_mem : ∀ y, proj y ∈ Ke e := fun y ↦ by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply, map_sub, ← LinearMap.comp_apply, hsec,
        LinearMap.id_apply, sub_self]
    have hproj_eq : proj x = x := by
      have hx0 : (Ke e).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
      change x - sec ((Ke e).mkQ x) = x
      rw [hx0, map_zero, sub_zero]
    have hx_sum : x = ∑ i : Fin k, ∑ α ∈ (x i).1.support.attach, (x i).1.coeff α.1 •
        (fun j : Fin k ↦ if hji : j = i then
          ⟨MvPolynomial.monomial α.1 1, by
            have hxi := (x i).2
            rw [MvPolynomial.mem_homogeneousSubmodule] at hxi ⊢
            refine MvPolynomial.isHomogeneous_monomial _ ?_
            rw [Finsupp.degree_eq_weight_one]
            exact hxi (MvPolynomial.mem_support_iff.mp α.2)⟩
          else 0) := by
      ext j α
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j]
      · split_ifs with hjj
        · simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
            MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial,
            mul_ite, mul_one, mul_zero]
          rw [Finset.sum_attach (x j).1.support (fun β ↦ if β = α then (x j).1.coeff β else 0)]
          by_cases hα : α ∈ (x j).1.support
          · rw [Finset.sum_eq_single α]
            · simp
            · intro β _ hβα; simp [hβα]
            · intro hn; exact absurd hα hn
          · rw [Finset.sum_eq_zero]
            · exact MvPolynomial.notMem_support_iff.mp hα
            · intro β hβ; have hβα : β ≠ α := fun h ↦ hα (h ▸ hβ); simp [hβα]
        · exact absurd rfl hjj
      · intro i _ hij
        have hzero : (∑ _ ∈ (x i).1.support.attach, (0 : Se e) : Se e) = 0 :=
          Finset.sum_const_zero
        have hif : ∀ β ∈ (x i).1.support.attach,
            (x i).1.coeff β.1 • (if hji : j = i then
              (⟨MvPolynomial.monomial β.1 1, by
                have hxi := (x i).2
                rw [MvPolynomial.mem_homogeneousSubmodule] at hxi ⊢
                refine MvPolynomial.isHomogeneous_monomial _ ?_
                rw [Finsupp.degree_eq_weight_one]
                exact hxi (MvPolynomial.mem_support_iff.mp β.2)⟩ : Se e)
              else 0) = 0 := fun β _ ↦ by
          split_ifs with hji
          · exact absurd hji.symm hij
          · rw [smul_zero]
        rw [Finset.sum_congr rfl hif, hzero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hproj_eq, hx_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem_smul (hcoeff i α.1) (hproj_mem _)
  let Kbar : Submodule Sκ (Fin k → Sκ) :=
    { carrier := {z | ∀ e : ℕ, ∃ x ∈ Ke e,
        ∀ i, MvPolynomial.homogeneousComponent e (z i) = MvPolynomial.map ρ (x i).1}
      zero_mem' := fun e ↦ ⟨0, (Ke e).zero_mem, fun i ↦ by simp⟩
      add_mem' := fun {a b} ha hb e ↦ by
        obtain ⟨xa, hxa, hfa⟩ := ha e
        obtain ⟨xb, hxb, hfb⟩ := hb e
        refine ⟨xa + xb, (Ke e).add_mem hxa hxb, fun i ↦ ?_⟩
        simp [map_add, hfa i, hfb i]
      smul_mem' := fun s z hz ↦ by
        induction s using MvPolynomial.induction_on generalizing z with
        | C c =>
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
          intro e
          obtain ⟨x, hx, hfx⟩ := hz e
          refine ⟨r • x, (Ke e).smul_mem r hx, fun i ↦ ?_⟩
          have h1 : ((MvPolynomial.C (ρ r) : Sκ) • z) i =
              (MvPolynomial.C (ρ r) : Sκ) * z i := by
            simp [Pi.smul_apply, smul_eq_mul]
          change MvPolynomial.homogeneousComponent e (((MvPolynomial.C (ρ r) : Sκ) • z) i) = _
          rw [h1, MvPolynomial.homogeneousComponent_C_mul, hfx i, ← MvPolynomial.map_C,
            ← map_mul]
          simp [Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
        | add a b ha hb =>
          intro e
          obtain ⟨xa, hxa, hfa⟩ := ha z hz e
          obtain ⟨xb, hxb, hfb⟩ := hb z hz e
          refine ⟨xa + xb, (Ke e).add_mem hxa hxb, fun i ↦ ?_⟩
          have hadd : ((a + b) • z) i = a * z i + b * z i := by
            simp [Pi.smul_apply, smul_eq_mul, add_mul]
          change MvPolynomial.homogeneousComponent e (((a + b) • z) i) = _
          rw [hadd, map_add]
          simpa [map_add] using congrArg₂ (· + ·) (hfa i) (hfb i)
        | mul_X s t ih =>
          intro e
          have hmul : (s * (MvPolynomial.X t : Sκ)) • z =
              (MvPolynomial.X t : Sκ) • (s • z) := by
            rw [mul_comm, mul_smul]
          rw [hmul]
          cases e with
          | zero =>
            refine ⟨0, (Ke 0).zero_mem, fun i ↦ ?_⟩
            change MvPolynomial.homogeneousComponent 0 (MvPolynomial.X t * (s • z) i) = _
            rw [homogeneousComponent_zero_X_mul]
            simp
          | succ e' =>
            obtain ⟨x, hx, hfx⟩ := ih z hz e'
            let x' : Fin k → Se (e' + 1) := fun i ↦
              ⟨MvPolynomial.X t * (x i).1, by
                have hxi := (x i).2
                rw [MvPolynomial.mem_homogeneousSubmodule] at hxi ⊢
                simpa [add_comm] using (MvPolynomial.isHomogeneous_X R t).mul hxi⟩
            have hx' : x' ∈ Ke (e' + 1) := by
              change incl (e' + 1) x' ∈ K
              have heq : incl (e' + 1) x' = (MvPolynomial.X t : S) • incl e' x := by
                ext i; rfl
              rw [heq]
              exact K.smul_mem (MvPolynomial.X t : S) hx
            refine ⟨x', hx', fun i ↦ ?_⟩
            change MvPolynomial.homogeneousComponent (e' + 1) (MvPolynomial.X t * (s • z) i) =
              MvPolynomial.map ρ (MvPolynomial.X t * (x i).1)
            rw [homogeneousComponent_X_mul, hfx i, map_mul, MvPolynomial.map_X] }
  have _ : IsNoetherianRing Sκ := MvPolynomial.isNoetherianRing
  have _ : IsNoetherian Sκ (Fin k → Sκ) := isNoetherian_pi
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian Kbar
  let D_max : ℕ := T.sup fun g ↦ Finset.univ.sup fun i : Fin k ↦ (g i).totalDegree
  have hgen_spec : ∀ (g : T) (d : Fin (D_max + 1)),
      ∃ x : Ke d.1, ∀ i, MvPolynomial.homogeneousComponent d.1 (g.1 i) =
        MvPolynomial.map ρ (x.1 i).1 := fun g d ↦ by
    obtain ⟨x, hx, hfx⟩ := (hT ▸ Submodule.subset_span g.2 : g.1 ∈ Kbar) d.1
    exact ⟨⟨x, hx⟩, hfx⟩
  let gen_e (g : T) (d : Fin (D_max + 1)) : Ke d.1 := Classical.choose (hgen_spec g d)
  have hgen_e (g : T) (d : Fin (D_max + 1)) :
      ∀ i, MvPolynomial.homogeneousComponent d.1 (g.1 i) =
        MvPolynomial.map ρ ((gen_e g d).1 i).1 :=
    Classical.choose_spec (hgen_spec g d)
  let W : Set (Fin k → S) :=
    Set.range fun p : T × Fin (D_max + 1) ↦ incl p.2.1 (gen_e p.1 p.2).1
  have hW_fin : W.Finite := Set.finite_range _
  let J : Submodule S (Fin k → S) := Submodule.span S W
  have hJK : J ≤ K := Submodule.span_le.mpr (by
    rintro _ ⟨⟨g, d⟩, rfl⟩
    exact (gen_e g d).2)
  have hKe_eq : ∀ e : ℕ, Ke e ≤ (J.restrictScalars R).comap (incl e) ⊔
      IsLocalRing.maximalIdeal R • Ke e := fun e x hx ↦ by
    let xbar : Fin k → Sκ := fun i ↦ MvPolynomial.map ρ (x i).1
    have hxbar : xbar ∈ Kbar := fun e' ↦ by
      by_cases he' : e' = e
      · rw [he']
        refine ⟨x, hx, fun i ↦ ?_⟩
        have hhom : MvPolynomial.IsHomogeneous (xbar i) e := by
          have hxi := (x i).2
          rw [MvPolynomial.mem_homogeneousSubmodule] at hxi
          exact hxi.map ρ
        exact MvPolynomial.homogeneousComponent_eq_self hhom
      · refine ⟨0, (Ke e').zero_mem, fun i ↦ ?_⟩
        have hhom : MvPolynomial.IsHomogeneous (xbar i) e := by
          have hxi := (x i).2
          rw [MvPolynomial.mem_homogeneousSubmodule] at hxi
          exact hxi.map ρ
        rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hhom) (m := e')]
        simp [he']
    rw [← hT, Submodule.mem_span_finset] at hxbar
    obtain ⟨c, -, hc⟩ := hxbar
    have hcg : ∀ g : T, ∃ c' : Fin (D_max + 1) → S,
        ∀ d : Fin (D_max + 1), d.1 ≤ e →
          (c' d ∈ Se (e - d.1)) ∧
          MvPolynomial.map ρ (c' d) = MvPolynomial.homogeneousComponent (e - d.1) (c g.1) := by
      intro g
      choose Q hQ using fun d : Fin (D_max + 1) ↦
        exists_lift_homogeneous_map ρ IsLocalRing.residue_surjective (e - d.1)
          (MvPolynomial.homogeneousComponent (e - d.1) (c g.1))
          (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      refine ⟨Q, fun d _ ↦ ?_⟩
      exact ⟨(MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (hQ d).1), (hQ d).2⟩
    choose c_lift hc_lift using hcg
    let y_S : Fin k → S := ∑ g : T, ∑ d : Fin (D_max + 1),
      if d.1 ≤ e then c_lift g d • incl d.1 (gen_e g d).1 else 0
    have hy_J : y_S ∈ J := by
      refine Submodule.sum_mem _ fun g _ ↦ Submodule.sum_mem _ fun d _ ↦ ?_
      split_ifs
      · exact Submodule.smul_mem J _ (Submodule.subset_span ⟨⟨g, d⟩, rfl⟩)
      · exact J.zero_mem
    have hy_hom : ∀ i : Fin k, y_S i ∈ Se e := fun i ↦ by
      simp only [y_S, Finset.sum_apply]
      refine Submodule.sum_mem _ fun g _ ↦ Submodule.sum_mem _ fun d _ ↦ ?_
      split_ifs with hde
      · have h1 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp (hc_lift g d hde).1
        have h2 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp ((gen_e g d).1 i).2
        rw [MvPolynomial.mem_homogeneousSubmodule]
        simpa [incl, smul_eq_mul, Nat.sub_add_cancel hde] using h1.mul h2
      · exact (Se e).zero_mem
    let y : Fin k → Se e := fun i ↦ ⟨y_S i, hy_hom i⟩
    have hy_eq : incl e y = y_S := rfl
    have hy_Ke : y ∈ Ke e := by
      change incl e y ∈ K
      rw [hy_eq]
      exact hJK hy_J
    have hy_J_comap : y ∈ (J.restrictScalars R).comap (incl e) := by
      change incl e y ∈ J
      rw [hy_eq]
      exact hy_J
    have hdiff_coeff : ∀ (i : Fin k) (α : Fin (n + 1) →₀ ℕ),
        ((x - y) i).1.coeff α ∈ IsLocalRing.maximalIdeal R := by
      intro i α
      rw [← IsLocalRing.residue_eq_zero_iff]
      change ρ ((x i).1.coeff α) - ρ ((y i).1.coeff α) = 0
      rw [sub_eq_zero, ← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map]
      refine congrArg (fun p : Sκ ↦ p.coeff α) ?_
      have hlhs : MvPolynomial.map ρ (x i).1 = MvPolynomial.homogeneousComponent e (xbar i) := by
        have hhom := (x i).2
        rw [MvPolynomial.mem_homogeneousSubmodule] at hhom
        exact (MvPolynomial.homogeneousComponent_eq_self (hhom.map ρ)).symm
      rw [hlhs, ← hc]
      have hgd : ∀ (g : T), g.1 i = ∑ d : Fin (D_max + 1),
          MvPolynomial.homogeneousComponent d.1 (g.1 i) := fun g ↦ by
        have hdg : (g.1 i).totalDegree ≤ D_max :=
          (Finset.le_sup (f := fun j ↦ (g.1 j).totalDegree) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun h ↦ Finset.univ.sup fun j ↦ (h j).totalDegree) g.2)
        have hs := MvPolynomial.sum_homogeneousComponent (g.1 i)
        have hsum_eq : ∑ d ∈ Finset.range ((g.1 i).totalDegree + 1),
            MvPolynomial.homogeneousComponent d (g.1 i) =
            ∑ d ∈ Finset.range (D_max + 1), MvPolynomial.homogeneousComponent d (g.1 i) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun t ht htn ↦ ?_
          rw [Finset.mem_range] at ht htn
          have h0 : (g.1 i).totalDegree < t := by omega
          exact MvPolynomial.homogeneousComponent_eq_zero t (g.1 i) h0
        exact (hs.symm.trans hsum_eq).trans
          (Fin.sum_univ_eq_sum_range (fun d ↦ MvPolynomial.homogeneousComponent d (g.1 i))
            (D_max + 1)).symm
      have hrhs_eq : MvPolynomial.map ρ (y i).1 =
          MvPolynomial.map ρ (∑ g : T, ∑ d : Fin (D_max + 1),
            if d.1 ≤ e then c_lift g d * ((gen_e g d).1 i).1 else 0) := by
        congr 1
        simp only [y, y_S, Finset.sum_apply]
        refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> rfl
      rw [hrhs_eq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc MvPolynomial.homogeneousComponent e (∑ g ∈ T, c g * g i)
          = ∑ g ∈ T, MvPolynomial.homogeneousComponent e (c g * g i) := map_sum _ _ _
        _ = ∑ g : T, MvPolynomial.homogeneousComponent e (c g.1 * g.1 i) := by
            rw [← Finset.sum_coe_sort T (fun g ↦ MvPolynomial.homogeneousComponent e (c g * g i))]
        _ = ∑ g : T, ∑ d : Fin (D_max + 1),
              MvPolynomial.homogeneousComponent e
                (c g.1 * MvPolynomial.homogeneousComponent d.1 (g.1 i)) := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            conv_lhs => rw [hgd g, Finset.mul_sum, map_sum]
        _ = ∑ g : T, ∑ d : Fin (D_max + 1),
              if d.1 ≤ e then
                MvPolynomial.homogeneousComponent (e - d.1) (c g.1) *
                  MvPolynomial.homogeneousComponent d.1 (g.1 i)
              else 0 := by
            refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
            exact homogeneousComponent_smul_of_isHomogeneous
              (MvPolynomial.homogeneousComponent_isHomogeneous d.1 (g.1 i))
        _ = ∑ g : T, ∑ d : Fin (D_max + 1),
              if d.1 ≤ e then
                MvPolynomial.map ρ (c_lift g d * ((gen_e g d).1 i).1)
              else 0 := by
            refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
            split_ifs with hde
            · rw [map_mul, (hc_lift g d hde).2, hgen_e g d i]
            · rfl
        _ = MvPolynomial.map ρ (∑ g : T, ∑ d : Fin (D_max + 1),
              if d.1 ≤ e then c_lift g d * ((gen_e g d).1 i).1 else 0) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            split_ifs <;> simp
    have hdiff_mem : x - y ∈ IsLocalRing.maximalIdeal R • Ke e :=
      hKe_ker_le e (x - y) ((Ke e).sub_mem hx hy_Ke) hdiff_coeff
    have hxy : x = y + (x - y) := (add_sub_cancel y x).symm
    rw [hxy]
    exact Submodule.add_mem_sup hy_J_comap hdiff_mem
  have hKe_eq_J : ∀ e : ℕ, Ke e ≤ (J.restrictScalars R).comap (incl e) := fun e ↦
    Submodule.le_of_le_smul_of_le_jacobson (hKe_fg e)
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge (hKe_eq e)
  have hKJ : K = J := by
    refine le_antisymm ?_ hJK
    intro z hz
    let D := Finset.univ.sup fun i : Fin k ↦ (z i).totalDegree
    have hz_sum : z = ∑ e : Fin (D + 1),
        incl e (fun i ↦ ⟨MvPolynomial.homogeneousComponent e.1 (z i),
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous _ _)⟩) := by
      funext i
      simp only [Finset.sum_apply, incl, LinearMap.pi_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Submodule.coe_subtype]
      rw [Fin.sum_univ_eq_sum_range (fun d ↦ MvPolynomial.homogeneousComponent d (z i)) (D + 1)]
      have hdi : (z i).totalDegree ≤ D :=
        Finset.le_sup (f := fun i : Fin k ↦ (z i).totalDegree) (Finset.mem_univ i)
      have h1 : ∑ e ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent e (z i) =
          ∑ e ∈ Finset.range ((z i).totalDegree + 1),
            MvPolynomial.homogeneousComponent e (z i) := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun t ht htn ↦ ?_).symm
        rw [Finset.mem_range] at ht htn
        have h0 : (z i).totalDegree < t := by omega
        exact MvPolynomial.homogeneousComponent_eq_zero t (z i) h0
      exact (h1.trans (MvPolynomial.sum_homogeneousComponent (z i))).symm
    rw [hz_sum]
    refine Submodule.sum_mem J fun e _ ↦ ?_
    have hze : (fun i ↦ ⟨MvPolynomial.homogeneousComponent e.1 (z i),
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.homogeneousComponent_isHomogeneous _ _)⟩) ∈ Ke e.1 :=
      hK_hom e.1 z hz
    exact hKe_eq_J e.1 hze
  rw [hKJ]
  exact ⟨hW_fin.toFinset, by simp [J, S]⟩

/-- Every multivariate polynomial ring `MvPolynomial (Fin n) R` over a valuation domain `R` is a
coherent ring. -/
theorem isCoherentRing_mvPolynomial_fin {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    (n : ℕ) : TauCeti.IsCoherentRing (MvPolynomial (Fin n) R) := by
  classical
  refine (TauCeti.isCoherentRing_iff_ideal_finitePresentation _).mpr fun I hI ↦ ?_
  obtain ⟨s, hs⟩ := hI
  let k := s.card
  let eqv := s.equivFin
  let f : Fin k → MvPolynomial (Fin n) R := fun i ↦ (eqv.symm i).1
  let φ : (Fin k → MvPolynomial (Fin n) R) →ₗ[MvPolynomial (Fin n) R]
      MvPolynomial (Fin n) R :=
    { toFun := fun g ↦ ∑ i, g i * f i
      map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hrange : LinearMap.range φ = I := by
    rw [← hs]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨g, rfl⟩
      change ∑ i, g i * f i ∈ Ideal.span (s : Set (MvPolynomial (Fin n) R))
      exact Submodule.sum_mem _ fun i _ ↦
        Ideal.mul_mem_left _ (g i) (Ideal.subset_span (eqv.symm i).2)
    · rw [Ideal.span_le]
      intro p hp
      refine ⟨Pi.single (eqv ⟨p, hp⟩) 1, ?_⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ]
      rw [Finset.sum_eq_single (eqv ⟨p, hp⟩)]
      · simp [f]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hj; exact absurd (Finset.mem_univ _) hj
  have hker_fg : (LinearMap.ker φ).FG := by
    let D : ℕ := Finset.univ.sup fun i ↦ (f i).totalDegree
    let F : Fin k → MvPolynomial (Fin (n + 1)) R := fun i ↦ homog R n D (f i)
    have hF_hom : ∀ i, F i ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R D := fun i ↦
      homog_mem_homogeneousSubmodule R n
        (Finset.le_sup (f := fun j ↦ (f j).totalDegree) (Finset.mem_univ i))
    let Φ : (Fin k → MvPolynomial (Fin (n + 1)) R) →ₗ[MvPolynomial (Fin (n + 1)) R]
        MvPolynomial (Fin (n + 1)) R :=
      { toFun := fun g ↦ ∑ i, g i * F i
        map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by simp [Finset.mul_sum, mul_assoc] }
    let K := LinearMap.ker Φ
    have hK_hom : ∀ (e : ℕ) (x : Fin k → MvPolynomial (Fin (n + 1)) R),
        x ∈ K → (fun i ↦ MvPolynomial.homogeneousComponent e (x i)) ∈ K := by
      intro e x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hcomp : Φ (fun i ↦ MvPolynomial.homogeneousComponent e (x i)) =
          MvPolynomial.homogeneousComponent (e + D) (Φ x) := by
        change ∑ i, MvPolynomial.homogeneousComponent e (x i) * F i =
          MvPolynomial.homogeneousComponent (e + D) (∑ i, x i * F i)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hF_i := (MvPolynomial.mem_homogeneousSubmodule _ _).mp (hF_hom i)
        have hsm := homogeneousComponent_smul_of_isHomogeneous (e := e + D) (s := x i) hF_i
        split_ifs at hsm with hle
        · rw [Nat.add_sub_cancel] at hsm; exact hsm.symm
        · exact absurd (Nat.le_add_left D e) hle
      rw [hcomp, hx, map_zero]
    have hK_tf : ∀ e : ℕ,
        let Se := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R e
        let incl : (Fin k → Se) →ₗ[R] (Fin k → MvPolynomial (Fin (n + 1)) R) :=
          LinearMap.pi fun i ↦ Se.subtype.comp (LinearMap.proj i)
        Module.IsTorsionFree R ((Fin k → Se) ⧸ (K.restrictScalars R).comap incl) := fun e ↦ by
      let Se := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R e
      let incl : (Fin k → Se) →ₗ[R] (Fin k → MvPolynomial (Fin (n + 1)) R) :=
        LinearMap.pi fun i ↦ Se.subtype.comp (LinearMap.proj i)
      let Ψ : (Fin k → Se) →ₗ[R] MvPolynomial (Fin (n + 1)) R :=
        (Φ.restrictScalars R).comp incl
      have hker_eq : (K.restrictScalars R).comap incl = LinearMap.ker Ψ := rfl
      change Module.IsTorsionFree R ((Fin k → Se) ⧸ (K.restrictScalars R).comap incl)
      rw [hker_eq]
      exact (LinearMap.quotKerEquivRange Ψ).injective.moduleIsTorsionFree _ (by simp)
    have hK_fg : K.FG := graded_fg_of_torsionFree_quotient n k K hK_hom hK_tf
    obtain ⟨U, hU⟩ := hK_fg
    refine ⟨U.image (fun g i ↦ dehomog R n (g i)), ?_⟩
    refine le_antisymm ?_ ?_
    · rw [Finset.coe_image, Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hg_mem : g ∈ K := hU ▸ Submodule.subset_span hg
      have hgK : Φ g = 0 := hg_mem
      change φ (fun i ↦ dehomog R n (g i)) = 0
      change ∑ i, dehomog R n (g i) * f i = 0
      have hdehom : ∀ i, dehomog R n (F i) = f i := fun i ↦ dehomog_homog R n D (f i)
      conv_lhs =>
        arg 2; ext i
        rw [← hdehom i, ← map_mul]
      rw [← map_sum]
      change dehomog R n (Φ g) = 0
      rw [hgK, map_zero]
    · intro g hg
      rw [LinearMap.mem_ker] at hg
      let E : ℕ := Finset.univ.sup fun i ↦ (g i).totalDegree
      let G : Fin k → MvPolynomial (Fin (n + 1)) R := fun i ↦ homog R n E (g i)
      have hG_hom : ∀ i, G i ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R E := fun i ↦
        homog_mem_homogeneousSubmodule R n
          (Finset.le_sup (f := fun j ↦ (g j).totalDegree) (Finset.mem_univ i))
      have hΦG_hom : Φ G ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (E + D) := by
        change ∑ i, G i * F i ∈ _
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (hG_hom i)).mul
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (hF_hom i))
      have hΦG_dehom : dehomog R n (Φ G) = 0 := by
        change dehomog R n (∑ i, G i * F i) = 0
        rw [map_sum]
        calc ∑ i, dehomog R n (G i * F i)
            = ∑ i, dehomog R n (G i) * dehomog R n (F i) :=
              Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _
          _ = ∑ i, g i * f i :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [dehomog_homog R n E (g i), dehomog_homog R n D (f i)]
          _ = 0 := hg
      have hGK : G ∈ K := LinearMap.mem_ker.mpr
        (isHomogeneous_eq_zero_of_dehomog_eq_zero R n hΦG_hom hΦG_dehom)
      rw [← hU, Submodule.mem_span_finset] at hGK
      obtain ⟨c, -, hc⟩ := hGK
      have hg_eq : g = ∑ u ∈ U, dehomog R n (c u) • (fun i ↦ dehomog R n (u i)) := by
        funext i
        have hGi := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hGi ⊢
        rw [← dehomog_homog R n E (g i)]
        change dehomog R n (G i) = _
        rw [← hGi, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_mul]
      rw [hg_eq]
      refine Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.coe_image]
      exact ⟨u, hu, rfl⟩
  let φI : (Fin k → MvPolynomial (Fin n) R) →ₗ[MvPolynomial (Fin n) R] I :=
    φ.codRestrict I fun g ↦ hrange ▸ LinearMap.mem_range_self φ g
  have hφI_surj : Function.Surjective φI := fun ⟨y, hy⟩ ↦ by
    obtain ⟨g, rfl⟩ := hrange.ge hy
    exact ⟨g, rfl⟩
  have hkerI : LinearMap.ker φI = LinearMap.ker φ := LinearMap.ker_codRestrict I φ _
  exact Module.finitePresentation_of_surjective φI hφI_surj (hkerI ▸ hker_fg)

/-- Every multivariate polynomial ring `MvPolynomial σ R` over a valuation domain `R` is a
coherent ring. -/
theorem isCoherentRing_mvPolynomial {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    (σ : Type*) : TauCeti.IsCoherentRing (MvPolynomial σ R) :=
  MvPolynomial.isCoherentRing_of_forall_fin (isCoherentRing_mvPolynomial_fin (R := R)) σ

/-- **Nagata's ideal finiteness lemma**: over a valuation domain `R`, any ideal `I` of
`R[X₁, …, Xₙ]` whose quotient `R[X₁, …, Xₙ] ⧸ I` is `R`-torsion-free is finitely
generated. -/
theorem fg_ideal_of_isTorsionFree_quotient {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R))
    [Module.IsTorsionFree R (MvPolynomial (Fin n) R ⧸ I)] : I.FG := by
  classical
  let S := MvPolynomial (Fin (n + 1)) R
  let K : Ideal S :=
    { carrier := {F | ∀ e : ℕ, dehomog R n (MvPolynomial.homogeneousComponent e F) ∈ I}
      zero_mem' := fun e ↦ by simp [I.zero_mem]
      add_mem' := fun {a b} ha hb e ↦ by
        rw [map_add, map_add]
        exact I.add_mem (ha e) (hb e)
      smul_mem' := fun s {a} ha ↦ by
        induction s using MvPolynomial.induction_on generalizing a with
        | C r =>
          intro e
          have h1 : MvPolynomial.C r * a = r • a := by
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
          change dehomog R n (MvPolynomial.homogeneousComponent e (MvPolynomial.C r * a)) ∈ I
          rw [h1, map_smul, map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
          exact I.mul_mem_left _ (ha e)
        | add s₁ s₂ h₁ h₂ =>
          intro e
          have hadd : (s₁ + s₂) • a = s₁ • a + s₂ • a := add_smul s₁ s₂ a
          rw [hadd, map_add, map_add]
          exact I.add_mem (h₁ ha e) (h₂ ha e)
        | mul_X s t ih =>
          intro e
          have hmul : (s * MvPolynomial.X t) • a = (MvPolynomial.X t : S) * (s • a) := by
            rw [smul_eq_mul, smul_eq_mul, mul_comm s, mul_assoc]
          rw [hmul]
          cases e with
          | zero =>
            change dehomog R n (MvPolynomial.homogeneousComponent 0
              ((MvPolynomial.X t : S) * (s • a))) ∈ I
            rw [homogeneousComponent_zero_X_mul, map_zero]
            exact I.zero_mem
          | succ e' =>
            change dehomog R n (MvPolynomial.homogeneousComponent (e' + 1)
              ((MvPolynomial.X t : S) * (s • a))) ∈ I
            rw [homogeneousComponent_X_mul, map_mul]
            exact I.mul_mem_left _ (ih ha e') }
  let proj0 : (Fin 1 → S) →ₗ[S] S := LinearMap.proj (R := S) (φ := fun _ : Fin 1 ↦ S) 0
  let Kmod : Submodule S (Fin 1 → S) := Submodule.comap proj0 (K : Submodule S S)
  have hK_hom : ∀ (e : ℕ) (x : Fin 1 → S), x ∈ Kmod →
      (fun i ↦ MvPolynomial.homogeneousComponent e (x i)) ∈ Kmod := by
    intro e x hx e'
    change dehomog R n
      (MvPolynomial.homogeneousComponent e' (MvPolynomial.homogeneousComponent e (x 0))) ∈ I
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_mem e (x 0))]
    split_ifs with hee'
    · exact (hx : x 0 ∈ K) e
    · simp [I.zero_mem]
  have hK_tf : ∀ e : ℕ,
      Module.IsTorsionFree R ((Fin 1 → MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R e) ⧸
        (Kmod.restrictScalars R).comap
          (LinearMap.pi fun i ↦
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R e).subtype.comp
              (LinearMap.proj i))) := fun e ↦ by
    let Se := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R e
    let incl : (Fin 1 → Se) →ₗ[R] (Fin 1 → S) :=
      LinearMap.pi fun i ↦ Se.subtype.comp (LinearMap.proj i)
    let ψ : (Fin 1 → Se) →ₗ[R] (MvPolynomial (Fin n) R ⧸ I) :=
      { toFun := fun x ↦ Ideal.Quotient.mk I (dehomog R n (x 0).1)
        map_add' := fun x y ↦ by simp [map_add]
        map_smul' := fun r x ↦ by
          change Ideal.Quotient.mk I (dehomog R n (r • (x 0).1)) =
            r • Ideal.Quotient.mk I (dehomog R n (x 0).1)
          rw [map_smul, Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl }
    have hker : (Kmod.restrictScalars R).comap incl = LinearMap.ker ψ := by
      ext x
      simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.mem_ker, ψ,
        LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hx
        have hx0 : dehomog R n (MvPolynomial.homogeneousComponent e (incl x 0)) ∈ I :=
          (hx : incl x 0 ∈ K) e
        have hhom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp (x 0).2
        have h0 : incl x 0 = (x 0).1 := rfl
        rw [h0, MvPolynomial.homogeneousComponent_eq_self hhom] at hx0
        exact hx0
      · intro hx e'
        have hhom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp (x 0).2
        change dehomog R n (MvPolynomial.homogeneousComponent e' (x 0).1) ∈ I
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        split_ifs with he'
        · simpa [he'] using hx
        · simp [I.zero_mem]
    change Module.IsTorsionFree R ((Fin 1 → Se) ⧸ (Kmod.restrictScalars R).comap incl)
    rw [hker]
    exact (LinearMap.quotKerEquivRange ψ).injective.moduleIsTorsionFree _ (by simp)
  have hKmod_fg : Kmod.FG := graded_fg_of_torsionFree_quotient n 1 Kmod hK_hom hK_tf
  obtain ⟨U, hU⟩ := hKmod_fg
  refine ⟨U.image (fun g ↦ dehomog R n (g 0)), ?_⟩
  refine le_antisymm ?_ ?_
  · rw [Finset.coe_image, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have hgK : g ∈ Kmod := hU ▸ Submodule.subset_span hg
    have hsum := MvPolynomial.sum_homogeneousComponent (g 0)
    change dehomog R n (g 0) ∈ I
    rw [← hsum, map_sum]
    exact Ideal.sum_mem I fun e _ ↦ (hgK : g 0 ∈ K) e
  · intro f hf
    let F : S := homog R n f.totalDegree f
    let G : Fin 1 → S := fun _ ↦ F
    have hGK : G ∈ Kmod := by
      change G 0 ∈ K
      intro e
      have hF_hom : MvPolynomial.IsHomogeneous F f.totalDegree :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).mp
          (homog_mem_homogeneousSubmodule R n le_rfl)
      change dehomog R n (MvPolynomial.homogeneousComponent e F) ∈ I
      rw [MvPolynomial.homogeneousComponent_of_mem hF_hom]
      split_ifs with he
      · simpa [F, dehomog_homog] using hf
      · simp [I.zero_mem]
    rw [← hU, Submodule.mem_span_finset] at hGK
    obtain ⟨c, -, hc⟩ := hGK
    have hf_eq : f = ∑ u ∈ U, dehomog R n (c u) * dehomog R n (u 0) := by
      have hG0 := congrFun hc 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hG0
      rw [← dehomog_homog R n f.totalDegree f]
      change dehomog R n (G 0) = _
      rw [← hG0, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ map_mul _ _ _
    rw [hf_eq]
    refine Ideal.sum_mem _ fun u hu ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    rw [Finset.coe_image]
    exact ⟨u, hu, rfl⟩

/-- **Nagata's theorem**: any flat finite-type algebra over a valuation domain is of finite
presentation. -/
theorem finitePresentation_of_finiteType_of_flat {R B : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [Module.Flat R B] :
    Algebra.FinitePresentation R B := by
  obtain ⟨n, π, hπ⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R B›
  let I := RingHom.ker (π : MvPolynomial (Fin n) R →ₐ[R] B)
  let e : (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[R] B :=
    Ideal.quotientKerAlgEquivOfSurjective hπ
  have _ : Module.IsTorsionFree R B := inferInstance
  have _ : Module.IsTorsionFree R (MvPolynomial (Fin n) R ⧸ I) :=
    e.injective.moduleIsTorsionFree _ (by simp)
  have hIfg : I.FG := fg_ideal_of_isTorsionFree_quotient n I
  exact Algebra.FinitePresentation.of_surjective (f := π) hπ hIfg

/-- Any flat finite-type algebra over a valuation domain is a coherent ring. -/
theorem isCoherentRing_of_finiteType_of_flat {R B : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [Module.Flat R B] :
    TauCeti.IsCoherentRing B := by
  obtain ⟨n, π, hπ⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R B›
  let I := RingHom.ker (π : MvPolynomial (Fin n) R →ₐ[R] B)
  let e : (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[R] B :=
    Ideal.quotientKerAlgEquivOfSurjective hπ
  have _ : Module.IsTorsionFree R B := inferInstance
  have _ : Module.IsTorsionFree R (MvPolynomial (Fin n) R ⧸ I) :=
    e.injective.moduleIsTorsionFree _ (by simp)
  have hIfg : I.FG := fg_ideal_of_isTorsionFree_quotient n I
  have _ : TauCeti.IsCoherentRing (MvPolynomial (Fin n) R) :=
    isCoherentRing_mvPolynomial_fin n
  have _ : TauCeti.IsCoherentRing (MvPolynomial (Fin n) R ⧸ I) :=
    TauCeti.IsCoherentRing.quotient hIfg
  exact (RingEquiv.isCoherentRing_iff e.toRingEquiv).mp inferInstance

end GradedCoherence

end ValuationRing
