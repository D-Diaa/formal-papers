module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ConvergentSubstitution
public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.DivisionTower

import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.FormalGroupTower

/-!
# Formal Group Arithmetic on Maximal Ideals and Lubin--Tate Translation Series

Over a nonarchimedean local field `L` with valuation ring `𝒪[L]` and maximal ideal `𝓂[L]`, this
module constructs under standard Lean axioms:

1. **Formal group arithmetic on `𝓂[L]`**: `formalGroupAdd F hx hy` and `formalGroupNeg F hx`
   making `(𝓂[L], +_F, -_F, 0)` satisfy the group axioms (proved norm-freely via
   `mvEvalAt_mem_maximalIdeal_pow` and `𝓂[L]`-adic Hausdorffness), together with formal group
   homomorphism compatibility and local-field base-change invariance.
2. **Formal translation power series `translateSeries`**: `T +_F x := F(T, x) ∈ 𝒪[L]⟦T⟧` for
   `x ∈ 𝓂[L]`, satisfying `translateSeries F 0 = T`, `(T +_F y)(T +_F x) = T +_F (x +_F y)`,
   translation-inversion cancellation, and `φ(T +_F x) = (T +_G φ(x))(φ(T))`.
3. **Lubin--Tate torsion translation invariance and division tower**: `f(T +_f ω) = f(T)` whenever
   `f(ω) = 0`, `[c]_f` equivariance, formal group addition/negation on `torsionPoint`s, and the
   level-`(n + 1)` division-field translation identity
   `(T +_f [b]_f(v₁))(v_{n+1}) = torsionPoint f K T (n + 1) (1 + π ^ n * b)`.

## Main definitions

* `PaperLib.LubinTate.formalGroupAdd`: formal group addition `x +_F y ∈ 𝒪[L]` for `x, y ∈ 𝓂[L]`.
* `PaperLib.LubinTate.formalGroupNeg`: formal group negation `-_F x ∈ 𝒪[L]` for `x ∈ 𝓂[L]`.
* `PaperLib.LubinTate.translateSeries`: the formal group translation power series
  `T +_F x = F(T, x) ∈ 𝒪[L]⟦T⟧` for `x ∈ 𝓂[L]`.

## Main results

* `PaperLib.LubinTate.formalGroupAdd_zero_right`, `PaperLib.LubinTate.formalGroupAdd_zero_left`,
  `PaperLib.LubinTate.formalGroupAdd_comm`, `PaperLib.LubinTate.formalGroupAdd_assoc`,
  `PaperLib.LubinTate.formalGroupAdd_neg`, `PaperLib.LubinTate.formalGroupNeg_add`,
  `PaperLib.LubinTate.formalGroupAdd_neg_cancel_left`,
  `PaperLib.LubinTate.formalGroupAdd_neg_cancel_right`, and `PaperLib.LubinTate.formalGroupNeg_neg`:
  group axioms on `𝓂[L]` under the formal group law `F`.
* `PaperLib.LubinTate.evalAtHom_formalGroupHom_add`,
  `PaperLib.LubinTate.algebraMap_formalGroupAdd`, and
  `PaperLib.LubinTate.algebraMap_formalGroupNeg`: compatibility with formal group homomorphisms
  and algebraic local-field extensions.
* `PaperLib.LubinTate.evalAtHom_translateSeries`,
  `PaperLib.LubinTate.constantCoeff_translateSeries`, `PaperLib.LubinTate.translateSeries_zero`,
  `PaperLib.LubinTate.substMemMaximalIdeal_translateSeries_add`,
  `PaperLib.LubinTate.substMemMaximalIdeal_translateSeries_neg_cancel`,
  `PaperLib.LubinTate.substMemMaximalIdeal_translateSeries_cancel_neg`,
  `PaperLib.LubinTate.substMemMaximalIdeal_formalGroupHom_translateSeries`, and
  `PaperLib.LubinTate.map_translateSeries`: functional equations, inversion, homomorphism
  equivariance, and base change for `translateSeries`.
* `PaperLib.LubinTate.substMemMaximalIdeal_f_translateSeries_of_evalAtHom_eq_zero`,
  `PaperLib.LubinTate.formalGroupAdd_torsionPoint`,
  `PaperLib.LubinTate.formalGroupNeg_torsionPoint`,
  `PaperLib.LubinTate.evalAtHom_f_torsionPoint_pow_pi_mul`,
  `PaperLib.LubinTate.evalAtHom_translateSeries_divisionFieldGen_succ`,
  `PaperLib.LubinTate.evalAtHom_substMemMaximalIdeal_translateSeries_divisionFieldGen_succ`, and
  `PaperLib.LubinTate.coe_coe_torsionPoint_add_one_pi_pow`: Lubin--Tate torsion translation
  invariance, torsion arithmetic, and division-tower translation formulas.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

/-! ### 1. Formal group arithmetic on `𝓂[L]` -/

section FormalGroupOps

/-- Formal group addition `x +_F y ∈ 𝓂[L]` for `x, y ∈ 𝓂[L]` over a nonarchimedean local field
`L`. -/
noncomputable def formalGroupAdd {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    𝒪[L] :=
  mvEvalAt (R := A) (L := L) hx hy F.toPowerSeries

/-- Formal group addition of elements in `𝓂[L]` lies in `𝓂[L]`. -/
theorem formalGroupAdd_mem_maximalIdeal {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    formalGroupAdd F hx hy ∈ 𝓂[L] :=
  mvEvalAt_mem_maximalIdeal hx hy F.zero_constantCoeff

/-- Formal group addition `formalGroupAdd` is independent of membership proofs. -/
theorem formalGroupAdd_congr {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x₁ x₂ y₁ y₂ : 𝒪[L]} (hx₁ : x₁ ∈ 𝓂[L])
    (hx₂ : x₂ ∈ 𝓂[L]) (hy₁ : y₁ ∈ 𝓂[L]) (hy₂ : y₂ ∈ 𝓂[L]) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    formalGroupAdd F hx₁ hy₁ = formalGroupAdd F hx₂ hy₂ :=
  mvEvalAt_congr hx₁ hx₂ hy₁ hy₂ hx hy F.toPowerSeries

/-- Zero is a right identity for formal group addition on `𝓂[L]`. -/
theorem formalGroupAdd_zero_right {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    formalGroupAdd F hx (Ideal.zero_mem 𝓂[L]) = x := by
  have h1 : F.toPowerSeries.subst ![MvPowerSeries.X (0 : Fin 2), 0] = MvPowerSeries.X 0 :=
    FormalGroup.add_zero (F := F) (.X 0)
  have h2 := congrArg (mvEvalAt (R := A) (L := L) hx (Ideal.zero_mem 𝓂[L])) h1
  rw [mvEvalAt_subst hx (Ideal.zero_mem 𝓂[L]) F.toPowerSeries (MvPowerSeries.constantCoeff_X 0)
    MvPowerSeries.constantCoeff_zero] at h2
  simp only [mvEvalAt_X_zero, map_zero] at h2
  exact h2

/-- Zero is a left identity for formal group addition on `𝓂[L]`. -/
theorem formalGroupAdd_zero_left {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    formalGroupAdd F (Ideal.zero_mem 𝓂[L]) hx = x := by
  have h1 : F.toPowerSeries.subst ![0, MvPowerSeries.X (1 : Fin 2)] = MvPowerSeries.X 1 :=
    FormalGroup.zero_add (F := F) (.X 1)
  have h2 := congrArg (mvEvalAt (R := A) (L := L) (Ideal.zero_mem 𝓂[L]) hx) h1
  rw [mvEvalAt_subst (Ideal.zero_mem 𝓂[L]) hx F.toPowerSeries MvPowerSeries.constantCoeff_zero
    (MvPowerSeries.constantCoeff_X 1)] at h2
  simp only [map_zero, mvEvalAt_X_one] at h2
  exact h2

/-- Formal group addition on `𝓂[L]` is commutative when `F` is commutative. -/
theorem formalGroupAdd_comm {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) [F.IsComm] {x y : 𝒪[L]}
    (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    formalGroupAdd F hx hy = formalGroupAdd F hy hx := by
  have h1 : F.toPowerSeries.subst ![MvPowerSeries.X (0 : Fin 2), MvPowerSeries.X 1] =
      F.toPowerSeries.subst ![MvPowerSeries.X (1 : Fin 2), MvPowerSeries.X 0] :=
    FormalGroup.comm' F (.X 0) (.X 1)
  have h2 := congrArg (mvEvalAt (R := A) (L := L) hx hy) h1
  rw [mvEvalAt_subst hx hy F.toPowerSeries (MvPowerSeries.constantCoeff_X 0)
      (MvPowerSeries.constantCoeff_X 1),
    mvEvalAt_subst hx hy F.toPowerSeries (MvPowerSeries.constantCoeff_X 1)
      (MvPowerSeries.constantCoeff_X 0)] at h2
  simp only [mvEvalAt_X_zero, mvEvalAt_X_one] at h2
  exact h2

private lemma fin2_eq_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (by omega)

private lemma fin3_eq_or (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact False.elim (by omega)

private lemma sub_dvd_aeval_sub_aeval_left {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (P : MvPolynomial (Fin 2) A) (u u' y : B) :
    u - u' ∣ MvPolynomial.aeval ![u, y] P - MvPolynomial.aeval ![u', y] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simpa [map_add, add_sub_add_comm] using dvd_add hP hQ
  | mul_X P i hP =>
    rcases fin2_eq_or i with rfl | rfl
    · simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      have hid : MvPolynomial.aeval ![u, y] P * u - MvPolynomial.aeval ![u', y] P * u' =
          (MvPolynomial.aeval ![u, y] P - MvPolynomial.aeval ![u', y] P) * u +
            MvPolynomial.aeval ![u', y] P * (u - u') := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hP u) (dvd_mul_left _ _)
    · simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one]
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left hP y

private lemma sub_dvd_aeval_sub_aeval_right {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (P : MvPolynomial (Fin 2) A) (z y y' : B) :
    y - y' ∣ MvPolynomial.aeval ![z, y] P - MvPolynomial.aeval ![z, y'] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simpa [map_add, add_sub_add_comm] using dvd_add hP hQ
  | mul_X P i hP =>
    rcases fin2_eq_or i with rfl | rfl
    · simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left hP z
    · simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hid : MvPolynomial.aeval ![z, y] P * y - MvPolynomial.aeval ![z, y'] P * y' =
          (MvPolynomial.aeval ![z, y] P - MvPolynomial.aeval ![z, y'] P) * y +
            MvPolynomial.aeval ![z, y'] P * (y - y') := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hP y) (dvd_mul_left _ _)

private lemma mvEvalAt_coe_mvPolynomial {R L : Type*} [CommRing R] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (P : MvPolynomial (Fin 2) R) :
    mvEvalAt (R := R) (L := L) hx hy (P : MvPowerSeries (Fin 2) R) =
      MvPolynomial.aeval ![x, y] P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : (MvPowerSeries.C c : MvPowerSeries (Fin 2) R) =
        algebraMap R (MvPowerSeries (Fin 2) R) c := by simp [MvPowerSeries.algebraMap_apply]
    simp only [MvPolynomial.coe_C, MvPolynomial.aeval_C, hc, AlgHom.commutes]
  | add P Q hP hQ => simp [MvPolynomial.coe_add, hP, hQ]
  | mul_X P i hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, MvPolynomial.aeval_X, hP]
    rcases fin2_eq_or i with rfl | rfl <;> simp

private lemma mvPowerSeries_subst_add {σ τ A : Type*} [CommRing A]
    {a : σ → MvPowerSeries τ A} (ha : MvPowerSeries.HasSubst a) (x y : MvPowerSeries σ A) :
    MvPowerSeries.subst a (x + y) = MvPowerSeries.subst a x + MvPowerSeries.subst a y := by
  rw [← MvPowerSeries.coe_substAlgHom ha, map_add, MvPowerSeries.coe_substAlgHom]

private lemma mvPowerSeries_subst_mul {σ τ A : Type*} [CommRing A]
    {a : σ → MvPowerSeries τ A} (ha : MvPowerSeries.HasSubst a) (x y : MvPowerSeries σ A) :
    MvPowerSeries.subst a (x * y) = MvPowerSeries.subst a x * MvPowerSeries.subst a y := by
  rw [← MvPowerSeries.coe_substAlgHom ha, map_mul, MvPowerSeries.coe_substAlgHom]

private lemma coe_mvPolynomial_rename_eq_subst {A : Type*} [CommRing A]
    (P : MvPolynomial (Fin 2) A) (k : Fin 2 → Fin 3) :
    ((MvPolynomial.rename k P : MvPolynomial (Fin 3) A) : MvPowerSeries (Fin 3) A) =
      (P : MvPowerSeries (Fin 2) A).subst (fun i ↦ MvPowerSeries.X (k i)) := by
  have hk : MvPowerSeries.HasSubst (fun i : Fin 2 ↦ (MvPowerSeries.X (k i) :
      MvPowerSeries (Fin 3) A)) :=
    MvPowerSeries.HasSubst.mk
      (fun _ ↦ by rw [MvPowerSeries.constantCoeff_X]; exact IsNilpotent.zero)
      (fun _ ↦ Set.toFinite _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, MvPolynomial.coe_C, MvPolynomial.coe_C, MvPowerSeries.subst_C]
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, MvPolynomial.coe_add, MvPolynomial.coe_add, mvPowerSeries_subst_add hk, h₁, h₂]
  | mul_X P₁ i h₁ =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.coe_mul, MvPolynomial.coe_X,
      MvPolynomial.coe_mul, MvPolynomial.coe_X, mvPowerSeries_subst_mul hk,
      MvPowerSeries.subst_X hk, h₁]

private lemma coe_mvPolynomial_bind₁_eq_subst {A : Type*} [CommRing A]
    (P : MvPolynomial (Fin 2) A) {g : Fin 2 → MvPolynomial (Fin 3) A}
    (hg : ∀ i, MvPolynomial.constantCoeff (g i) = 0) :
    ((MvPolynomial.bind₁ g P : MvPolynomial (Fin 3) A) : MvPowerSeries (Fin 3) A) =
      (P : MvPowerSeries (Fin 2) A).subst (fun i ↦ (g i : MvPowerSeries (Fin 3) A)) := by
  have hsub : MvPowerSeries.HasSubst (fun i : Fin 2 ↦ (g i : MvPowerSeries (Fin 3) A)) :=
    MvPowerSeries.HasSubst.mk (fun i ↦ by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq, hg i]
      exact IsNilpotent.zero) (fun _ ↦ Set.toFinite _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.coe_C, MvPolynomial.coe_C, MvPowerSeries.subst_C]
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, MvPolynomial.coe_add, MvPolynomial.coe_add, mvPowerSeries_subst_add hsub, h₁, h₂]
  | mul_X P₁ i h₁ =>
    rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.coe_mul, MvPolynomial.coe_mul,
      MvPolynomial.coe_X, mvPowerSeries_subst_mul hsub, MvPowerSeries.subst_X hsub, h₁]

private lemma coeff_mvPolynomial_subst_congr_of_degree_lt {A : Type*} [CommRing A] (k : ℕ)
    (a b : Fin 2 → MvPowerSeries (Fin 3) A)
    (ha : ∀ i, (a i).constantCoeff = 0) (hb : ∀ i, (b i).constantCoeff = 0)
    (hcoeff : ∀ i : Fin 2, ∀ e : Fin 3 →₀ ℕ, e.degree < k →
      MvPowerSeries.coeff e (a i) = MvPowerSeries.coeff e (b i))
    (R' : MvPolynomial (Fin 2) A) :
    ∀ e : Fin 3 →₀ ℕ, e.degree < k →
      MvPowerSeries.coeff e ((R' : MvPowerSeries (Fin 2) A).subst a) =
        MvPowerSeries.coeff e ((R' : MvPowerSeries (Fin 2) A).subst b) := by
  have hsa : MvPowerSeries.HasSubst a :=
    MvPowerSeries.HasSubst.mk
      (fun i ↦ by rw [ha i]; exact IsNilpotent.zero) (fun _ ↦ Set.toFinite _)
  have hsb : MvPowerSeries.HasSubst b :=
    MvPowerSeries.HasSubst.mk
      (fun i ↦ by rw [hb i]; exact IsNilpotent.zero) (fun _ ↦ Set.toFinite _)
  induction R' using MvPolynomial.induction_on with
  | C c =>
    intro e _
    rw [MvPolynomial.coe_C, MvPowerSeries.subst_C, MvPowerSeries.subst_C]
  | add R₁ R₂ h₁ h₂ =>
    intro e he
    rw [MvPolynomial.coe_add, mvPowerSeries_subst_add hsa, mvPowerSeries_subst_add hsb,
      map_add, map_add, h₁ e he, h₂ e he]
  | mul_X R₁ i h₁ =>
    intro e he
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, mvPowerSeries_subst_mul hsa,
      mvPowerSeries_subst_mul hsb, MvPowerSeries.subst_X hsa, MvPowerSeries.subst_X hsb,
      MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hdeg1 : p.1.degree < k := by
      have hsum : p.1.degree + p.2.degree = e.degree := by rw [← map_add, hp]
      omega
    have hdeg2 : p.2.degree < k := by
      have hsum : p.1.degree + p.2.degree = e.degree := by rw [← map_add, hp]
      omega
    rw [h₁ p.1 hdeg1, hcoeff i p.2 hdeg2]

private lemma aeval_mem_maximalIdeal_pow_of_degree_ge {A L : Type*} [CommRing A] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]]
    (Q : MvPolynomial (Fin 3) A) (M : ℕ) {z x y : 𝒪[L]}
    (hz : z ∈ 𝓂[L]) (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L])
    (hQ : ∀ d : Fin 3 →₀ ℕ, d.degree < M → Q.coeff d = 0) :
    MvPolynomial.aeval ![z, x, y] Q ∈ 𝓂[L] ^ M := by
  rw [Q.as_sum, map_sum]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hne : Q.coeff d ≠ 0 := (MvPolynomial.mem_support_iff).1 hd
  have hdeg : M ≤ d.degree := not_lt.1 fun hlt ↦ hne (hQ d hlt)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  refine Ideal.mul_mem_left _ _ ?_
  have hprod_mem : ∀ (s : Finset (Fin 3)),
      (∏ i ∈ s, MvPolynomial.aeval (R := A) ![z, x, y] (MvPolynomial.X i) ^ d i) ∈
        𝓂[L] ^ (∑ i ∈ s, d i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, pow_add, Finset.prod_insert ha]
      refine Ideal.mul_mem_mul ?_ ih
      refine Ideal.pow_mem_pow ?_ (d a)
      rw [MvPolynomial.aeval_X]
      rcases fin3_eq_or a with rfl | rfl | rfl
      · exact hz
      · exact hx
      · exact hy
  have hmem := hprod_mem d.support
  have hdeg_eq : ∑ i ∈ d.support, d i = d.degree := rfl
  rw [hdeg_eq] at hmem
  exact Ideal.pow_le_pow_right hdeg hmem

/-- Formal group addition on `𝓂[L]` is associative. -/
theorem formalGroupAdd_assoc {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {z x y : 𝒪[L]}
    (hz : z ∈ 𝓂[L]) (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    formalGroupAdd F (formalGroupAdd_mem_maximalIdeal F hz hx) hy =
      formalGroupAdd F hz (formalGroupAdd_mem_maximalIdeal F hx hy) := by
  have hcomp : IsAdicComplete 𝓂[L] 𝒪[L] := isAdicComplete_maximalIdeal_integerRing
  let _ := hcomp.toIsHausdorff
  refine sub_eq_zero.1 (IsHausdorff.haus' (I := 𝓂[L]) _ fun M ↦ ?_)
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  let zx := formalGroupAdd F hz hx
  let xy := formalGroupAdd F hx hy
  have hzx := formalGroupAdd_mem_maximalIdeal F hz hx
  have hxy := formalGroupAdd_mem_maximalIdeal F hx hy
  let P := F.toPowerSeries.truncTotal (2 * M)
  let tail := F.toPowerSeries - (P : MvPowerSeries (Fin 2) A)
  have htail_deg : ∀ d : Fin 2 →₀ ℕ, d.degree < 2 * M → MvPowerSeries.coeff d tail = 0 := by
    intro d hd
    simp [tail, P, MvPowerSeries.coeff_truncTotal_eq_ite, hd]
  have happrox : ∀ {a b : 𝒪[L]} (ha : a ∈ 𝓂[L]) (hb : b ∈ 𝓂[L]),
      formalGroupAdd F ha hb - MvPolynomial.aeval ![a, b] P ∈ 𝓂[L] ^ M := by
    intro a b ha hb
    change mvEvalAt (R := A) (L := L) ha hb F.toPowerSeries - _ ∈ _
    rw [← mvEvalAt_coe_mvPolynomial ha hb P, ← map_sub]
    exact mvEvalAt_mem_maximalIdeal_pow ha hb tail M htail_deg
  have h1 := happrox hz hx
  have h2 := happrox hx hy
  have h3 := happrox hzx hy
  have h4 := happrox hz hxy
  have hL_lip : MvPolynomial.aeval ![zx, y] P -
      MvPolynomial.aeval ![MvPolynomial.aeval ![z, x] P, y] P ∈ 𝓂[L] ^ M := by
    obtain ⟨q, hq⟩ := sub_dvd_aeval_sub_aeval_left (B := 𝒪[L]) P zx (MvPolynomial.aeval ![z, x] P) y
    rw [hq]
    exact Ideal.mul_mem_right _ _ h1
  have hR_lip : MvPolynomial.aeval ![z, xy] P -
      MvPolynomial.aeval ![z, MvPolynomial.aeval ![x, y] P] P ∈ 𝓂[L] ^ M := by
    obtain ⟨q, hq⟩ :=
      sub_dvd_aeval_sub_aeval_right (B := 𝒪[L]) P z xy (MvPolynomial.aeval ![x, y] P)
    rw [hq]
    exact Ideal.mul_mem_right _ _ h2
  let p₀₁ : MvPolynomial (Fin 3) A := MvPolynomial.rename ![0, 1] P
  let p₁₂ : MvPolynomial (Fin 3) A := MvPolynomial.rename ![1, 2] P
  let Q₁ : MvPolynomial (Fin 3) A := MvPolynomial.bind₁ ![p₀₁, MvPolynomial.X 2] P
  let Q₂ : MvPolynomial (Fin 3) A := MvPolynomial.bind₁ ![MvPolynomial.X 0, p₁₂] P
  have hp₀₁_const : MvPolynomial.constantCoeff p₀₁ = 0 := by
    rw [MvPolynomial.constantCoeff_eq, ← MvPolynomial.coeff_coe p₀₁ 0,
      coe_mvPolynomial_rename_eq_subst, MvPowerSeries.coeff_zero_eq_constantCoeff]
    refine MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.HasSubst.mk
        (fun _ ↦ by rw [MvPowerSeries.constantCoeff_X]; exact IsNilpotent.zero)
        (fun _ ↦ Set.toFinite _)) (fun _ ↦ MvPowerSeries.constantCoeff_X _) ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
      MvPowerSeries.coeff_truncTotal_eq_ite]
    simp [hMpos, F.zero_constantCoeff]
  have hp₁₂_const : MvPolynomial.constantCoeff p₁₂ = 0 := by
    rw [MvPolynomial.constantCoeff_eq, ← MvPolynomial.coeff_coe p₁₂ 0,
      coe_mvPolynomial_rename_eq_subst, MvPowerSeries.coeff_zero_eq_constantCoeff]
    refine MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.HasSubst.mk
        (fun _ ↦ by rw [MvPowerSeries.constantCoeff_X]; exact IsNilpotent.zero)
        (fun _ ↦ Set.toFinite _)) (fun _ ↦ MvPowerSeries.constantCoeff_X _) ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
      MvPowerSeries.coeff_truncTotal_eq_ite]
    simp [hMpos, F.zero_constantCoeff]
  let f₀ : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0
  let f₁ : MvPowerSeries (Fin 3) A := MvPowerSeries.X 1
  let f₂ : MvPowerSeries (Fin 3) A := MvPowerSeries.X 2
  have hF₀₁_const : (F.toPowerSeries.subst ![f₀, f₁]).constantCoeff = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_finTwo (.X 0) (.X 1))
      (fun i ↦ by rcases fin2_eq_or i with rfl | rfl <;> simp) F.zero_constantCoeff
  have hF₁₂_const : (F.toPowerSeries.subst ![f₁, f₂]).constantCoeff = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_finTwo (.X 1) (.X 2))
      (fun i ↦ by rcases fin2_eq_or i with rfl | rfl <;> simp) F.zero_constantCoeff
  have hQ₁_trunc : (Q₁ : MvPowerSeries (Fin 3) A).truncTotal (2 * M) =
      (F.toPowerSeries.subst ![F.toPowerSeries.subst ![f₀, f₁], f₂]).truncTotal (2 * M) := by
    have hconstQ1 : ∀ i : Fin 2, MvPolynomial.constantCoeff (![p₀₁, MvPolynomial.X 2] i) = 0 := by
      intro i
      rcases fin2_eq_or i with rfl | rfl
      · exact hp₀₁_const
      · simp
    rw [coe_mvPolynomial_bind₁_eq_subst P hconstQ1]
    have hbind_fn : (fun i : Fin 2 ↦ ((![p₀₁, MvPolynomial.X 2] i : MvPolynomial (Fin 3) A) :
        MvPowerSeries (Fin 3) A)) = ![(p₀₁ : MvPowerSeries (Fin 3) A), f₂] := by
      funext i; rcases fin2_eq_or i with rfl | rfl <;> simp [f₂]
    rw [hbind_fn]
    have htrF := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (k := 2 * M)
      (f := F.toPowerSeries) (a := ![F.toPowerSeries.subst ![f₀, f₁], f₂]) (fun i ↦ by
        rcases fin2_eq_or i with rfl | rfl
        · exact hF₀₁_const
        · simp [f₂])
    rw [htrF]
    ext d
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
    split_ifs with hd
    · refine coeff_mvPolynomial_subst_congr_of_degree_lt (2 * M)
        ![(p₀₁ : MvPowerSeries (Fin 3) A), f₂] ![F.toPowerSeries.subst ![f₀, f₁], f₂]
        (fun i ↦ by
          rcases fin2_eq_or i with rfl | rfl
          · dsimp
            rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
              ← MvPolynomial.constantCoeff_eq]
            exact hp₀₁_const
          · simp [f₂])
        (fun i ↦ by
          rcases fin2_eq_or i with rfl | rfl
          · exact hF₀₁_const
          · simp [f₂])
        (fun i e he ↦ ?_) P d hd
      rcases fin2_eq_or i with rfl | rfl
      · have hren := coe_mvPolynomial_rename_eq_subst P ![0, 1]
        have hren_fun : (fun j : Fin 2 ↦ (MvPowerSeries.X (![0, 1] j) :
            MvPowerSeries (Fin 3) A)) = ![f₀, f₁] := by
          funext j; rcases fin2_eq_or j with rfl | rfl <;> rfl
        rw [hren_fun] at hren
        have htr_sub := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (k := 2 * M)
          (f := F.toPowerSeries) (a := ![f₀, f₁]) (fun j ↦ by
            rcases fin2_eq_or j with rfl | rfl <;> simp [f₀, f₁])
        have htr_e := congrArg (fun p : MvPolynomial (Fin 3) A ↦ p.coeff e) htr_sub
        rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite] at htr_e
        simpa [p₀₁, hren, he] using htr_e.symm
      · rfl
    · rfl
  have hQ₂_trunc : (Q₂ : MvPowerSeries (Fin 3) A).truncTotal (2 * M) =
      (F.toPowerSeries.subst ![f₀, F.toPowerSeries.subst ![f₁, f₂]]).truncTotal (2 * M) := by
    have hconstQ2 : ∀ i : Fin 2, MvPolynomial.constantCoeff (![MvPolynomial.X 0, p₁₂] i) = 0 := by
      intro i
      rcases fin2_eq_or i with rfl | rfl
      · simp
      · exact hp₁₂_const
    rw [coe_mvPolynomial_bind₁_eq_subst P hconstQ2]
    have hbind_fn : (fun i : Fin 2 ↦ ((![MvPolynomial.X 0, p₁₂] i : MvPolynomial (Fin 3) A) :
        MvPowerSeries (Fin 3) A)) = ![f₀, (p₁₂ : MvPowerSeries (Fin 3) A)] := by
      funext i; rcases fin2_eq_or i with rfl | rfl <;> simp [f₀]
    rw [hbind_fn]
    have htrF := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (k := 2 * M)
      (f := F.toPowerSeries) (a := ![f₀, F.toPowerSeries.subst ![f₁, f₂]]) (fun i ↦ by
        rcases fin2_eq_or i with rfl | rfl
        · simp [f₀]
        · exact hF₁₂_const)
    rw [htrF]
    ext d
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
    split_ifs with hd
    · refine coeff_mvPolynomial_subst_congr_of_degree_lt (2 * M)
        ![f₀, (p₁₂ : MvPowerSeries (Fin 3) A)] ![f₀, F.toPowerSeries.subst ![f₁, f₂]]
        (fun i ↦ by
          rcases fin2_eq_or i with rfl | rfl
          · simp [f₀]
          · dsimp
            rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
              ← MvPolynomial.constantCoeff_eq]
            exact hp₁₂_const)
        (fun i ↦ by
          rcases fin2_eq_or i with rfl | rfl
          · simp [f₀]
          · exact hF₁₂_const)
        (fun i e he ↦ ?_) P d hd
      rcases fin2_eq_or i with rfl | rfl
      · rfl
      · have hren := coe_mvPolynomial_rename_eq_subst P ![1, 2]
        have hren_fun : (fun j : Fin 2 ↦ (MvPowerSeries.X (![1, 2] j) :
            MvPowerSeries (Fin 3) A)) = ![f₁, f₂] := by
          funext j; rcases fin2_eq_or j with rfl | rfl <;> rfl
        rw [hren_fun] at hren
        have htr_sub := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (k := 2 * M)
          (f := F.toPowerSeries) (a := ![f₁, f₂]) (fun j ↦ by
            rcases fin2_eq_or j with rfl | rfl <;> simp [f₁, f₂])
        have htr_e := congrArg (fun p : MvPolynomial (Fin 3) A ↦ p.coeff e) htr_sub
        rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite] at htr_e
        simpa [p₁₂, hren, he] using htr_e.symm
    · rfl
  have hQ_coeff : ∀ d : Fin 3 →₀ ℕ, d.degree < M → (Q₁ - Q₂).coeff d = 0 := by
    intro d hd
    have hassoc : F.toPowerSeries.subst ![F.toPowerSeries.subst ![f₀, f₁], f₂] =
        F.toPowerSeries.subst ![f₀, F.toPowerSeries.subst ![f₁, f₂]] :=
      F.assoc' (.X 0) (.X 1) (.X 2)
    have htr_eq : (Q₁ : MvPowerSeries (Fin 3) A).truncTotal (2 * M) =
        (Q₂ : MvPowerSeries (Fin 3) A).truncTotal (2 * M) := by
      rw [hQ₁_trunc, hQ₂_trunc, hassoc]
    have hd2 : d.degree < 2 * M := by omega
    have hce := congrArg (fun p : MvPolynomial (Fin 3) A ↦ p.coeff d) htr_eq
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite] at hce
    simp only [hd2, ↓reduceIte, MvPolynomial.coeff_coe] at hce
    rw [MvPolynomial.coeff_sub, hce, sub_self]
  have hQ_mem : MvPolynomial.aeval ![MvPolynomial.aeval ![z, x] P, y] P -
      MvPolynomial.aeval ![z, MvPolynomial.aeval ![x, y] P] P ∈ 𝓂[L] ^ M := by
    have hq1 : MvPolynomial.aeval ![z, x, y] Q₁ =
        MvPolynomial.aeval ![MvPolynomial.aeval ![z, x] P, y] P := by
      rw [MvPolynomial.aeval_bind₁]
      have harg : (fun i : Fin 2 ↦ MvPolynomial.aeval ![z, x, y] (![p₀₁, MvPolynomial.X 2] i)) =
          ![MvPolynomial.aeval ![z, x] P, y] := by
        funext i
        rcases fin2_eq_or i with rfl | rfl
        · dsimp only [p₀₁]
          rw [Matrix.cons_val_zero, MvPolynomial.aeval_rename]
          exact congrArg (fun f ↦ MvPolynomial.aeval f P) (by
            funext j; rcases fin2_eq_or j with rfl | rfl <;> rfl)
        · simp
      rw [harg]
    have hq2 : MvPolynomial.aeval ![z, x, y] Q₂ =
        MvPolynomial.aeval ![z, MvPolynomial.aeval ![x, y] P] P := by
      rw [MvPolynomial.aeval_bind₁]
      have harg : (fun i : Fin 2 ↦ MvPolynomial.aeval ![z, x, y] (![MvPolynomial.X 0, p₁₂] i)) =
          ![z, MvPolynomial.aeval ![x, y] P] := by
        funext i
        rcases fin2_eq_or i with rfl | rfl
        · simp
        · dsimp only [p₁₂]
          rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPolynomial.aeval_rename]
          exact congrArg (fun f ↦ MvPolynomial.aeval f P) (by
            funext j; rcases fin2_eq_or j with rfl | rfl <;> rfl)
      rw [harg]
    rw [← hq1, ← hq2, ← map_sub]
    exact aeval_mem_maximalIdeal_pow_of_degree_ge (Q₁ - Q₂) M hz hx hy hQ_coeff
  have hdecomp : formalGroupAdd F hzx hy - formalGroupAdd F hz hxy =
      (formalGroupAdd F hzx hy - MvPolynomial.aeval ![zx, y] P) +
        (MvPolynomial.aeval ![zx, y] P -
          MvPolynomial.aeval ![MvPolynomial.aeval ![z, x] P, y] P) +
        (MvPolynomial.aeval ![MvPolynomial.aeval ![z, x] P, y] P -
          MvPolynomial.aeval ![z, MvPolynomial.aeval ![x, y] P] P) -
        (MvPolynomial.aeval ![z, xy] P -
          MvPolynomial.aeval ![z, MvPolynomial.aeval ![x, y] P] P) -
        (formalGroupAdd F hz hxy - MvPolynomial.aeval ![z, xy] P) := by
    ring
  rw [hdecomp]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ h3 hL_lip) hQ_mem)
    hR_lip) h4

/-- Formal group negation `-_F x ∈ 𝓂[L]` for `x ∈ 𝓂[L]`. -/
noncomputable def formalGroupNeg {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) : 𝒪[L] :=
  evalAtHom (R := A) (L := L) hx F.addInvX

/-- Formal group negation of an element in `𝓂[L]` lies in `𝓂[L]`. -/
theorem formalGroupNeg_mem_maximalIdeal {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    formalGroupNeg F hx ∈ 𝓂[L] :=
  evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hx F.constantCoeff_addInvX

/-- Formal group negation `formalGroupNeg` is independent of membership proofs. -/
theorem formalGroupNeg_congr {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x₁ x₂ : 𝒪[L]} (hx₁ : x₁ ∈ 𝓂[L])
    (hx₂ : x₂ ∈ 𝓂[L]) (hx : x₁ = x₂) :
    formalGroupNeg F hx₁ = formalGroupNeg F hx₂ :=
  evalAtHom_congr hx₁ hx₂ hx F.addInvX

/-- Formal group negation is a right inverse for `formalGroupAdd` on `𝓂[L]`. -/
theorem formalGroupAdd_neg {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    formalGroupAdd F hx (formalGroupNeg_mem_maximalIdeal F hx) = 0 := by
  have h1 := FormalGroup.subst_X_addInvX_eq_zero (F := F)
  have h2 := congrArg (evalAtHom (R := A) (L := L) hx) h1
  rw [evalAtHom_mvSubst hx F.toPowerSeries PowerSeries.constantCoeff_X F.constantCoeff_addInvX,
    map_zero] at h2
  have h2' : formalGroupAdd F
      (evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hx PowerSeries.constantCoeff_X)
      (formalGroupNeg_mem_maximalIdeal F hx) = 0 := h2
  exact (formalGroupAdd_congr F hx _ (formalGroupNeg_mem_maximalIdeal F hx) _
    (evalAtHom_X hx).symm rfl).trans h2'

/-- Formal group negation is a left inverse for `formalGroupAdd` on `𝓂[L]`. -/
theorem formalGroupNeg_add {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    formalGroupAdd F (formalGroupNeg_mem_maximalIdeal F hx) hx = 0 := by
  have h1 := FormalGroup.subst_addInvX_X_eq_zero (F := F)
  have h2 := congrArg (evalAtHom (R := A) (L := L) hx) h1
  rw [evalAtHom_mvSubst hx F.toPowerSeries F.constantCoeff_addInvX PowerSeries.constantCoeff_X,
    map_zero] at h2
  have h2' : formalGroupAdd F (formalGroupNeg_mem_maximalIdeal F hx)
      (evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hx PowerSeries.constantCoeff_X) = 0 :=
    h2
  exact (formalGroupAdd_congr F _ _ hx _ rfl (evalAtHom_X hx).symm).trans h2'

/-- Formal group negation of `0` equals `0`. -/
theorem formalGroupNeg_zero {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) :
    formalGroupNeg (L := L) F (Ideal.zero_mem 𝓂[L]) = 0 := by
  apply Subtype.ext
  rw [formalGroupNeg, coe_evalAtHom_apply, Subring.coe_zero, PowerSeries.evalAt_at_zero,
    F.constantCoeff_addInvX, map_zero]

/-- Left inverse cancellation `(-_F x) +_F (x +_F y) = y` on `𝓂[L]`. -/
theorem formalGroupAdd_neg_cancel_left {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x y : 𝒪[L]}
    (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    formalGroupAdd F (formalGroupNeg_mem_maximalIdeal F hx)
        (formalGroupAdd_mem_maximalIdeal F hx hy) = y := by
  rw [← formalGroupAdd_assoc F (formalGroupNeg_mem_maximalIdeal F hx) hx hy]
  have h0 := formalGroupNeg_add F hx
  rw [formalGroupAdd_congr F _ (Ideal.zero_mem 𝓂[L]) hy hy h0 rfl, formalGroupAdd_zero_left]

/-- Right inverse cancellation `(x +_F y) +_F (-_F y) = x` on `𝓂[L]`. -/
theorem formalGroupAdd_neg_cancel_right {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x y : 𝒪[L]}
    (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    formalGroupAdd F (formalGroupAdd_mem_maximalIdeal F hx hy)
        (formalGroupNeg_mem_maximalIdeal F hy) = x := by
  rw [formalGroupAdd_assoc F hx hy (formalGroupNeg_mem_maximalIdeal F hy)]
  have h0 := formalGroupAdd_neg F hy
  rw [formalGroupAdd_congr F hx hx _ (Ideal.zero_mem 𝓂[L]) rfl h0, formalGroupAdd_zero_right]

/-- Formal group negation on `𝓂[L]` is involutive: `-_F (-_F x) = x`. -/
theorem formalGroupNeg_neg {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    formalGroupNeg F (formalGroupNeg_mem_maximalIdeal F hx) = x := by
  have h1 := formalGroupAdd_neg_cancel_right F hx (formalGroupNeg_mem_maximalIdeal F hx)
  rw [formalGroupAdd_congr F
    (formalGroupAdd_mem_maximalIdeal F hx (formalGroupNeg_mem_maximalIdeal F hx))
    (Ideal.zero_mem 𝓂[L])
    (formalGroupNeg_mem_maximalIdeal F (formalGroupNeg_mem_maximalIdeal F hx))
    (formalGroupNeg_mem_maximalIdeal F (formalGroupNeg_mem_maximalIdeal F hx))
    (formalGroupAdd_neg F hx) rfl, formalGroupAdd_zero_left] at h1
  exact h1

/-- Evaluating a formal group homomorphism at `x ∈ 𝓂[L]` yields an element of `𝓂[L]`. -/
theorem evalAtHom_formalGroupHom_mem_maximalIdeal {A L : Type*} [CommRing A] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]]
    [Algebra A L] [IsScalarTower A 𝒪[L] L] {F G : FormalGroup A}
    (φ : TauCeti.FormalGroupHom F G) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    evalAtHom (R := A) (L := L) hx φ.toPowerSeries ∈ 𝓂[L] :=
  evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hx φ.zero_constantCoeff

/-- Evaluating a formal group homomorphism `φ : FormalGroupHom F G` intertwines `formalGroupAdd`
from `F` to `G`. -/
theorem evalAtHom_formalGroupHom_add {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] {F G : FormalGroup A} (φ : TauCeti.FormalGroupHom F G)
    {x y : 𝒪[L]} (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    evalAtHom (R := A) (L := L) (formalGroupAdd_mem_maximalIdeal F hx hy) φ.toPowerSeries =
      formalGroupAdd G (evalAtHom_formalGroupHom_mem_maximalIdeal φ hx)
        (evalAtHom_formalGroupHom_mem_maximalIdeal φ hy) := by
  have h1 := φ.hom
  have h2 := congrArg (mvEvalAt (R := A) (L := L) hx hy) h1
  rw [mvEvalAt_powerSeries_subst hx hy φ.toPowerSeries F.zero_constantCoeff] at h2
  have hmv : MvPowerSeries.subst (fun i : Fin 2 ↦ φ.toPowerSeries.toMvPowerSeries i)
      G.toPowerSeries =
      G.toPowerSeries.subst ![φ.toPowerSeries.toMvPowerSeries 0,
        φ.toPowerSeries.toMvPowerSeries 1] := by
    congr 1; funext i; rcases i with ⟨_ | _ | k, hk⟩ <;> [rfl; rfl; exact False.elim (by omega)]
  rw [hmv, mvEvalAt_subst hx hy G.toPowerSeries
    (by
      rw [PowerSeries.toMvPowerSeries_eq_subst]
      exact PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 0) _
        φ.zero_constantCoeff)
    (by
      rw [PowerSeries.toMvPowerSeries_eq_subst]
      exact PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 1) _
        φ.zero_constantCoeff)] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · exact evalAtHom_congr _ (formalGroupAdd_mem_maximalIdeal F hx hy) rfl φ.toPowerSeries
  · exact mvEvalAt_congr _ _ _ _ (mvEvalAt_toMvPowerSeries_zero hx hy φ.toPowerSeries)
      (mvEvalAt_toMvPowerSeries_one hx hy φ.toPowerSeries) G.toPowerSeries

/-- Formal group addition on `𝓂` commutes with `algebraMap 𝒪[E] 𝒪[L]` along an algebraic
local-field extension `L / E`. -/
theorem algebraMap_formalGroupAdd {A E L : Type*} [CommRing A] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[E]] [Algebra A E]
    [IsScalarTower A 𝒪[E] E] [Algebra A 𝒪[L]] [Algebra A L] [IsScalarTower A 𝒪[L] L]
    [Algebra E L] [IsScalarTower A E L] [ValuativeExtension E L] [Algebra.IsAlgebraic E L]
    (F : FormalGroup A) {x y : 𝒪[E]} (hx : x ∈ 𝓂[E]) (hy : y ∈ 𝓂[E])
    (hxL : algebraMap 𝒪[E] 𝒪[L] x ∈ 𝓂[L]) (hyL : algebraMap 𝒪[E] 𝒪[L] y ∈ 𝓂[L]) :
    algebraMap 𝒪[E] 𝒪[L] (formalGroupAdd F hx hy) = formalGroupAdd F hxL hyL := by
  rw [formalGroupAdd, formalGroupAdd, mvEvalAt_apply, mvEvalAt_apply]
  have hrow_map : (mvEvalSecond (R := A) (L := E) hy F.toPowerSeries).map (algebraMap 𝒪[E] 𝒪[L]) =
      mvEvalSecond (R := A) (L := L) hyL F.toPowerSeries := by
    refine PowerSeries.ext fun i ↦ ?_
    rw [PowerSeries.coeff_map, coeff_mvEvalSecond, coeff_mvEvalSecond]
    exact algebraMap_evalAtHom hy hyL _
  rw [algebraMap_evalAtHom hx hxL, ← hrow_map, evalAtHom_map hxL]

/-- Formal group negation on `𝓂` commutes with `algebraMap 𝒪[E] 𝒪[L]` along an algebraic
local-field extension `L / E`. -/
theorem algebraMap_formalGroupNeg {A E L : Type*} [CommRing A] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[E]] [Algebra A E]
    [IsScalarTower A 𝒪[E] E] [Algebra A 𝒪[L]] [Algebra A L] [IsScalarTower A 𝒪[L] L]
    [Algebra E L] [IsScalarTower A E L] [ValuativeExtension E L] [Algebra.IsAlgebraic E L]
    (F : FormalGroup A) {x : 𝒪[E]} (hx : x ∈ 𝓂[E]) (hxL : algebraMap 𝒪[E] 𝒪[L] x ∈ 𝓂[L]) :
    algebraMap 𝒪[E] 𝒪[L] (formalGroupNeg F hx) = formalGroupNeg F hxL :=
  algebraMap_evalAtHom hx hxL F.addInvX

end FormalGroupOps

/-! ### 2. Formal translation power series `translateSeries` -/

section TranslateSeries

/-- The formal group translation series `T +_F x = F(T, x) ∈ 𝒪[L]⟦T⟧` for `x ∈ 𝓂[L]`. -/
noncomputable def translateSeries {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    PowerSeries 𝒪[L] :=
  mvEvalSecond (R := A) (L := L) hx F.toPowerSeries

/-- Evaluating the translation series `T +_F x` at `z ∈ 𝓂[L]` yields `z +_F x`. -/
@[simp]
theorem evalAtHom_translateSeries {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {z x : 𝒪[L]} (hz : z ∈ 𝓂[L]) (hx : x ∈ 𝓂[L]) :
    evalAtHom (R := 𝒪[L]) (L := L) hz (translateSeries F hx) = formalGroupAdd F hz hx :=
  (mvEvalAt_apply hz hx F.toPowerSeries).symm

/-- The constant coefficient of `translateSeries F hx` equals `x`. -/
@[simp]
theorem constantCoeff_translateSeries {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    (translateSeries F hx).constantCoeff = x := by
  have h0 : (translateSeries F hx).constantCoeff =
      evalAtHom (R := 𝒪[L]) (L := L) (Ideal.zero_mem 𝓂[L]) (translateSeries F hx) := by
    apply Subtype.ext
    rw [coe_evalAtHom_apply, Subring.coe_zero, PowerSeries.evalAt_at_zero]
    rfl
  rw [h0, evalAtHom_translateSeries, formalGroupAdd_zero_left]

/-- The constant coefficient of `translateSeries F hx` lies in `𝓂[L]`. -/
theorem mem_maximalIdeal_translateSeries {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    (translateSeries F hx).constantCoeff ∈ 𝓂[L] := by
  rw [constantCoeff_translateSeries]
  exact hx

/-- Translating by `0` gives the identity series `PowerSeries.X`. -/
@[simp]
theorem translateSeries_zero {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) :
    translateSeries (L := L) F (Ideal.zero_mem 𝓂[L]) = PowerSeries.X := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_translateSeries, formalGroupAdd_zero_right, evalAtHom_X]

/-- The translation series `translateSeries` is independent of membership proofs. -/
theorem translateSeries_congr {A L : Type*} [CommRing A] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]] [Algebra A L]
    [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x₁ x₂ : 𝒪[L]} (hx₁ : x₁ ∈ 𝓂[L])
    (hx₂ : x₂ ∈ 𝓂[L]) (hx : x₁ = x₂) :
    translateSeries F hx₁ = translateSeries F hx₂ :=
  mvEvalSecond_congr hx₁ hx₂ hx F.toPowerSeries

/-- Composing translation series satisfies `(T +_F y)(T +_F x) = T +_F (x +_F y)`. -/
theorem substMemMaximalIdeal_translateSeries_add {A L : Type*} [CommRing A] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]]
    [Algebra A L] [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x y : 𝒪[L]}
    (hx : x ∈ 𝓂[L]) (hy : y ∈ 𝓂[L]) :
    substMemMaximalIdeal (R := 𝒪[L]) (L := L) (mem_maximalIdeal_translateSeries F hx)
        (translateSeries F hy) =
      translateSeries F (formalGroupAdd_mem_maximalIdeal F hx hy) := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz (mem_maximalIdeal_translateSeries F hx)
    (translateSeries F hy)]
  trans formalGroupAdd F (formalGroupAdd_mem_maximalIdeal F hz hx) hy
  · refine (evalAtHom_congr _ (formalGroupAdd_mem_maximalIdeal F hz hx)
      (evalAtHom_translateSeries F hz hx) (translateSeries F hy)).trans ?_
    exact evalAtHom_translateSeries F (formalGroupAdd_mem_maximalIdeal F hz hx) hy
  · rw [formalGroupAdd_assoc F hz hx hy, evalAtHom_translateSeries]

/-- Right inverse cancellation `(T +_F (-_F x))(T +_F x) = T` for translation series. -/
theorem substMemMaximalIdeal_translateSeries_neg_cancel {A L : Type*} [CommRing A] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]]
    [Algebra A L] [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    substMemMaximalIdeal (R := 𝒪[L]) (L := L) (mem_maximalIdeal_translateSeries F hx)
        (translateSeries F (formalGroupNeg_mem_maximalIdeal F hx)) = PowerSeries.X := by
  rw [substMemMaximalIdeal_translateSeries_add F hx (formalGroupNeg_mem_maximalIdeal F hx),
    translateSeries_congr F _ (Ideal.zero_mem 𝓂[L]) (formalGroupAdd_neg F hx),
    translateSeries_zero]

/-- Left inverse cancellation `(T +_F x)(T +_F (-_F x)) = T` for translation series. -/
theorem substMemMaximalIdeal_translateSeries_cancel_neg {A L : Type*} [CommRing A] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]]
    [Algebra A L] [IsScalarTower A 𝒪[L] L] (F : FormalGroup A) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    substMemMaximalIdeal (R := 𝒪[L]) (L := L)
        (mem_maximalIdeal_translateSeries F (formalGroupNeg_mem_maximalIdeal F hx))
        (translateSeries F hx) = PowerSeries.X := by
  rw [substMemMaximalIdeal_translateSeries_add F (formalGroupNeg_mem_maximalIdeal F hx) hx,
    translateSeries_congr F _ (Ideal.zero_mem 𝓂[L]) (formalGroupNeg_add F hx),
    translateSeries_zero]

/-- A formal group homomorphism `φ : FormalGroupHom F G` intertwines translation series:
`φ(T +_F x) = (T +_G φ(x))(φ(T))`. -/
theorem substMemMaximalIdeal_formalGroupHom_translateSeries {A L : Type*} [CommRing A] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[L]]
    [Algebra A L] [IsScalarTower A 𝒪[L] L] {F G : FormalGroup A}
    (φ : TauCeti.FormalGroupHom F G) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    substMemMaximalIdeal (R := A) (L := L) (mem_maximalIdeal_translateSeries F hx)
        φ.toPowerSeries =
      substMemMaximalIdeal (R := 𝒪[L]) (L := L)
        (show (φ.toPowerSeries.map (algebraMap A 𝒪[L])).constantCoeff ∈ 𝓂[L] by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff, φ.zero_constantCoeff, map_zero]
          exact Ideal.zero_mem 𝓂[L])
        (translateSeries G (evalAtHom_formalGroupHom_mem_maximalIdeal φ hx)) := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz, evalAtHom_substMemMaximalIdeal hz]
  have hLHS : evalAtHom (R := A) (L := L)
      (evalAtHom_mem_maximalIdeal_of_constantCoeff_mem (R := 𝒪[L]) (L := L)
        (s := translateSeries F hx) hz (by
          rw [Algebra.algebraMap_self_apply]; exact mem_maximalIdeal_translateSeries F hx))
      φ.toPowerSeries =
      formalGroupAdd G (evalAtHom_formalGroupHom_mem_maximalIdeal φ hz)
        (evalAtHom_formalGroupHom_mem_maximalIdeal φ hx) := by
    rw [← evalAtHom_formalGroupHom_add φ hz hx]
    exact evalAtHom_congr _ (formalGroupAdd_mem_maximalIdeal F hz hx)
      (evalAtHom_translateSeries F hz hx) φ.toPowerSeries
  have hRHS : evalAtHom (R := 𝒪[L]) (L := L)
      (evalAtHom_mem_maximalIdeal_of_constantCoeff_mem (R := 𝒪[L]) (L := L)
        (s := φ.toPowerSeries.map (algebraMap A 𝒪[L])) hz (by
          rw [Algebra.algebraMap_self_apply, ← PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
            φ.zero_constantCoeff, map_zero]
          exact Ideal.zero_mem 𝓂[L]))
      (translateSeries G (evalAtHom_formalGroupHom_mem_maximalIdeal φ hx)) =
      formalGroupAdd G (evalAtHom_formalGroupHom_mem_maximalIdeal φ hz)
        (evalAtHom_formalGroupHom_mem_maximalIdeal φ hx) := by
    rw [evalAtHom_translateSeries]
    exact formalGroupAdd_congr G _ _ _ _ (evalAtHom_map hz φ.toPowerSeries) rfl
  exact hLHS.trans hRHS.symm

/-- Coefficientwise base change along an algebraic local-field extension `L / E` commutes with
`translateSeries`. -/
theorem map_translateSeries {A E L : Type*} [CommRing A] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra A 𝒪[E]] [Algebra A E]
    [IsScalarTower A 𝒪[E] E] [Algebra A 𝒪[L]] [Algebra A L] [IsScalarTower A 𝒪[L] L]
    [Algebra E L] [IsScalarTower A E L] [ValuativeExtension E L] [Algebra.IsAlgebraic E L]
    (F : FormalGroup A) {x : 𝒪[E]} (hx : x ∈ 𝓂[E]) (hxL : algebraMap 𝒪[E] 𝒪[L] x ∈ 𝓂[L]) :
    (translateSeries F hx).map (algebraMap 𝒪[E] 𝒪[L]) = translateSeries F hxL := by
  refine PowerSeries.ext fun i ↦ ?_
  rw [PowerSeries.coeff_map, translateSeries, translateSeries, coeff_mvEvalSecond,
    coeff_mvEvalSecond]
  exact algebraMap_evalAtHom hx hxL _

end TranslateSeries

/-! ### 3. Lubin--Tate torsion translation invariance and division tower -/

section LubinTateTranslation

/-- The Lubin--Tate endomorphism `[c]_f` intertwines `translateSeries` on `f.formalGroup`. -/
theorem substMemMaximalIdeal_intertwineHom_translateSeries {K₀ L : Type*} [Field K₀]
    [ValuativeRel K₀] {p r : ℕ}
    [Fact p.Prime] {π : 𝒪[K₀]} (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra 𝒪[K₀] 𝒪[L]] [Algebra 𝒪[K₀] L] [IsScalarTower 𝒪[K₀] 𝒪[L] L] (c : 𝒪[K₀])
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    substMemMaximalIdeal (R := 𝒪[K₀]) (L := L)
        (mem_maximalIdeal_translateSeries f.formalGroup hx)
        (f.intertwineHom f c).toPowerSeries =
      substMemMaximalIdeal (R := 𝒪[L]) (L := L)
        (show ((f.intertwineHom f c).toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[L])).constantCoeff ∈
            𝓂[L] by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff, (f.intertwineHom f c).zero_constantCoeff,
            map_zero]
          exact Ideal.zero_mem 𝓂[L])
        (translateSeries f.formalGroup
          (evalAtHom_formalGroupHom_mem_maximalIdeal (f.intertwineHom f c) hx)) :=
  substMemMaximalIdeal_formalGroupHom_translateSeries (f.intertwineHom f c) hx

/-- Translating a Frobenius series `f` by a root `ω ∈ 𝓂[L]` of `f` leaves `f` invariant:
`f(T +_f ω) = f(T)`. -/
theorem substMemMaximalIdeal_f_translateSeries_of_evalAtHom_eq_zero {K₀ L : Type*} [Field K₀]
    [ValuativeRel K₀] {p r : ℕ}
    [Fact p.Prime] {π : 𝒪[K₀]} (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra 𝒪[K₀] 𝒪[L]] [Algebra 𝒪[K₀] L] [IsScalarTower 𝒪[K₀] 𝒪[L] L] {ω : 𝒪[L]}
    (hω : ω ∈ 𝓂[L]) (hω_root : evalAtHom (R := 𝒪[K₀]) (L := L) hω f.toPowerSeries = 0) :
    substMemMaximalIdeal (R := 𝒪[K₀]) (L := L)
        (mem_maximalIdeal_translateSeries f.formalGroup hω) f.toPowerSeries =
      f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[L]) := by
  refine eq_of_forall_evalAtHom_eq fun {z} hz ↦ ?_
  rw [evalAtHom_substMemMaximalIdeal hz, evalAtHom_map hz]
  have hz_ω : evalAtHom (R := 𝒪[L]) (L := L) hz (translateSeries f.formalGroup hω) =
      formalGroupAdd f.formalGroup hz hω := evalAtHom_translateSeries f.formalGroup hz hω
  rw [evalAtHom_congr _ (formalGroupAdd_mem_maximalIdeal f.formalGroup hz hω) hz_ω f.toPowerSeries,
    ← f.intertwineHom_pi, evalAtHom_formalGroupHom_add (f.intertwineHom f π) hz hω]
  have hpi_ω : evalAtHom (R := 𝒪[K₀]) (L := L) hω (f.intertwineHom f π).toPowerSeries = 0 := by
    rw [f.intertwineHom_pi]
    exact hω_root
  rw [formalGroupAdd_congr f.formalGroup
    (evalAtHom_formalGroupHom_mem_maximalIdeal (f.intertwineHom f π) hz)
    (evalAtHom_formalGroupHom_mem_maximalIdeal (f.intertwineHom f π) hz)
    _ (Ideal.zero_mem 𝓂[L]) rfl hpi_ω, formalGroupAdd_zero_right]

/-- Addition of `π ^ n`-torsion points under `f.formalGroup` corresponds to addition in
`𝒪[K₀]`. -/
theorem formalGroupAdd_torsionPoint {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ) [ValuativeRel (divisionField K T n)]
    [TopologicalSpace (divisionField K T n)] [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)] [ValuativeExtension K₀ (divisionField K T n)]
    (a b : 𝒪[K₀]) :
    formalGroupAdd f.formalGroup (torsionPoint_mem_maximalIdeal f K T n a)
        (torsionPoint_mem_maximalIdeal f K T n b) =
      torsionPoint f K T n (a + b) := by
  have hv := divisionFieldGen_mem_maximalIdeal K T n
  have h1 := f.intertwineHom_add f a b
  have h2 := congrArg (evalAtHom (R := 𝒪[K₀]) (L := divisionField K T n) hv) h1
  rw [evalAtHom_mvSubst hv f.formalGroup.toPowerSeries (f.intertwineHom f a).zero_constantCoeff
    (f.intertwineHom f b).zero_constantCoeff] at h2
  have hLHS : formalGroupAdd f.formalGroup (torsionPoint_mem_maximalIdeal f K T n a)
      (torsionPoint_mem_maximalIdeal f K T n b) =
      mvEvalAt (R := 𝒪[K₀]) (L := divisionField K T n)
        (evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hv
          (f.intertwineHom f a).zero_constantCoeff)
        (evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hv
          (f.intertwineHom f b).zero_constantCoeff) f.formalGroup.toPowerSeries :=
    rfl
  exact hLHS.trans h2.symm

/-- Negation of a `π ^ n`-torsion point under `f.formalGroup` corresponds to negation in
`𝒪[K₀]`. -/
theorem formalGroupNeg_torsionPoint {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ) [ValuativeRel (divisionField K T n)]
    [TopologicalSpace (divisionField K T n)] [IsNonarchimedeanLocalField (divisionField K T n)]
    [ValuativeExtension K (divisionField K T n)] [ValuativeExtension K₀ (divisionField K T n)]
    (a : 𝒪[K₀]) :
    formalGroupNeg f.formalGroup (torsionPoint_mem_maximalIdeal f K T n a) =
      torsionPoint f K T n (-a) := by
  have hsum := formalGroupAdd_torsionPoint f K T n a (-a)
  rw [add_neg_cancel, torsionPoint_zero] at hsum
  have hcancel := formalGroupAdd_neg_cancel_left f.formalGroup
    (torsionPoint_mem_maximalIdeal f K T n a) (torsionPoint_mem_maximalIdeal f K T n (-a))
  have hzero : formalGroupAdd f.formalGroup
      (formalGroupNeg_mem_maximalIdeal f.formalGroup (torsionPoint_mem_maximalIdeal f K T n a))
      (formalGroupAdd_mem_maximalIdeal f.formalGroup (torsionPoint_mem_maximalIdeal f K T n a)
        (torsionPoint_mem_maximalIdeal f K T n (-a))) =
      formalGroupNeg f.formalGroup (torsionPoint_mem_maximalIdeal f K T n a) := by
    refine (formalGroupAdd_congr f.formalGroup
      (formalGroupNeg_mem_maximalIdeal f.formalGroup (torsionPoint_mem_maximalIdeal f K T n a))
      (formalGroupNeg_mem_maximalIdeal f.formalGroup (torsionPoint_mem_maximalIdeal f K T n a))
      _ (Ideal.zero_mem 𝓂[divisionField K T n]) rfl hsum).trans ?_
    exact formalGroupAdd_zero_right _ _
  exact hzero.symm.trans hcancel

/-- Evaluating `f` at `[π ^ k * b]_f(v_{k+1})` gives `0` in `𝒪[K_{k+1}]`. -/
theorem evalAtHom_f_torsionPoint_pow_pi_mul {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (k : ℕ) [ValuativeRel (divisionField K T (k + 1))]
    [TopologicalSpace (divisionField K T (k + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (k + 1))]
    [ValuativeExtension K (divisionField K T (k + 1))]
    [ValuativeExtension K₀ (divisionField K T (k + 1))] (b : 𝒪[K₀]) :
    evalAtHom (R := 𝒪[K₀]) (L := divisionField K T (k + 1))
        (torsionPoint_mem_maximalIdeal f K T (k + 1) (π ^ k * b)) f.toPowerSeries = 0 := by
  rw [← f.intertwineHom_pi, evalAtHom_intertwineHom_torsionPoint]
  have hmul : π * (π ^ k * b) = b * π ^ (k + 1) := by ring
  rw [hmul, ← evalAtHom_intertwineHom_torsionPoint f K T (k + 1) b (π ^ (k + 1))]
  have h0 : torsionPoint f K T (k + 1) (π ^ (k + 1)) = 0 := torsionPoint_pow_pi f K T (k + 1)
  rw [evalAtHom_congr _ (Ideal.zero_mem 𝓂[divisionField K T (k + 1)]) h0]
  apply Subtype.ext
  rw [coe_evalAtHom_apply, Subring.coe_zero, PowerSeries.evalAt_at_zero,
    (f.intertwineHom f b).zero_constantCoeff, map_zero]

/-- Evaluating the translation series `T +_f [π ^ n * b]_f(v_{n+1})` at `v_{n+1}` yields
`[1 + π ^ n * b]_f(v_{n+1})`. -/
theorem evalAtHom_translateSeries_divisionFieldGen_succ {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ) [ValuativeRel (divisionField K T (n + 1))]
    [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))]
    [ValuativeExtension K₀ (divisionField K T (n + 1))] (b : 𝒪[K₀]) :
    evalAtHom (R := 𝒪[divisionField K T (n + 1)]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        (translateSeries f.formalGroup
          (torsionPoint_mem_maximalIdeal f K T (n + 1) (π ^ n * b))) =
      torsionPoint f K T (n + 1) (1 + π ^ n * b) := by
  rw [evalAtHom_translateSeries]
  exact (formalGroupAdd_congr f.formalGroup _ _ _ _ (torsionPoint_one f K T (n + 1)).symm rfl).trans
    (formalGroupAdd_torsionPoint f K T (n + 1) 1 (π ^ n * b))

/-- Evaluating `g(T +_f [π ^ n * b]_f(v_{n+1}))` at `v_{n+1}` equals evaluating `g` at
`[1 + π ^ n * b]_f(v_{n+1})`. -/
theorem evalAtHom_substMemMaximalIdeal_translateSeries_divisionFieldGen_succ {R K₀ : Type*}
    [CommRing R] [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]} (f : FrobeniusSeries p r π)
    [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K Ω] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))]
    [ValuativeExtension K₀ (divisionField K T (n + 1))] [Algebra R 𝒪[divisionField K T (n + 1)]]
    [Algebra R (divisionField K T (n + 1))]
    [IsScalarTower R 𝒪[divisionField K T (n + 1)] (divisionField K T (n + 1))] (b : 𝒪[K₀])
    (g : PowerSeries R) :
    evalAtHom (R := 𝒪[divisionField K T (n + 1)]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        (substMemMaximalIdeal (R := R) (L := divisionField K T (n + 1))
          (mem_maximalIdeal_translateSeries f.formalGroup
            (torsionPoint_mem_maximalIdeal f K T (n + 1) (π ^ n * b))) g) =
      evalAtHom (R := R) (L := divisionField K T (n + 1))
        (torsionPoint_mem_maximalIdeal f K T (n + 1) (1 + π ^ n * b)) g := by
  rw [evalAtHom_substMemMaximalIdeal]
  exact evalAtHom_congr _ (torsionPoint_mem_maximalIdeal f K T (n + 1) (1 + π ^ n * b))
    (evalAtHom_translateSeries_divisionFieldGen_succ f K T n b) g

private lemma coe_coe_torsionPoint_add_pi_pow_aux {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (m n d : ℕ) (hmd : m + d = n)
    [ValuativeRel (divisionField K T m)] [TopologicalSpace (divisionField K T m)]
    [IsNonarchimedeanLocalField (divisionField K T m)] [ValuativeExtension K (divisionField K T m)]
    [ValuativeExtension K₀ (divisionField K T m)]
    [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)]
    [IsNonarchimedeanLocalField (divisionField K T n)] [ValuativeExtension K (divisionField K T n)]
    [ValuativeExtension K₀ (divisionField K T n)] (b : 𝒪[K₀]) :
    ((torsionPoint f K T n (π ^ d * b) : 𝒪[divisionField K T n]) : Ω) =
      ((torsionPoint f K T m b : 𝒪[divisionField K T m]) : Ω) := by
  subst hmd
  exact coe_torsionPoint_add_pi_pow_mul K T m d b

/-- Inside `Ω`, the torsion point `[π ^ n * b]_f(v_{n+1})` coincides with `[b]_f(v₁)`. -/
theorem coe_coe_torsionPoint_add_one_pi_pow {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) [IsLubinTateUniformizer p r π] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ) [ValuativeRel (divisionField K T 1)]
    [TopologicalSpace (divisionField K T 1)] [IsNonarchimedeanLocalField (divisionField K T 1)]
    [ValuativeExtension K (divisionField K T 1)] [ValuativeExtension K₀ (divisionField K T 1)]
    [ValuativeRel (divisionField K T (n + 1))] [TopologicalSpace (divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField (divisionField K T (n + 1))]
    [ValuativeExtension K (divisionField K T (n + 1))]
    [ValuativeExtension K₀ (divisionField K T (n + 1))] (b : 𝒪[K₀]) :
    ((torsionPoint f K T (n + 1) (π ^ n * b) : 𝒪[divisionField K T (n + 1)]) : Ω) =
      ((torsionPoint f K T 1 b : 𝒪[divisionField K T 1]) : Ω) :=
  coe_coe_torsionPoint_add_pi_pow_aux f K T 1 (n + 1) n (Nat.add_comm 1 n) b

end LubinTateTranslation

end PaperLib.LubinTate
