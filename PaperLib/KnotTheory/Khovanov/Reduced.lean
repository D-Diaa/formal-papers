module

public import TauCeti.KnotTheory.Khovanov.EulerCharacteristic
public import TauCeti.KnotTheory.Khovanov.Reduced

import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Reduced Khovanov Cohomology, Direct Jones Categorification, and Shumakovitch Splitting

For a planar oriented diagram `D : OrientedPDCode n` with mark `p : D.toPDCode.Mark` and ring `R`,
this module develops reduced Khovanov cohomology and Shumakovitch's splitting:

## Main declarations

* `\label{def:khovanov-reduced-homology}`: `TauCeti.OrientedPDCode.reducedKhovanovHomology`,
  `TauCeti.OrientedPDCode.reducedKhovanovQuotientHomologyIso`, degreewise `Module.Free` and
  `Module.Finite` instances, bounded support, `finite_bigradedSupport_reducedKhovanovHomology`, and
  `TauCeti.OrientedPDCode.reducedKhovanovEulerChar`.
* `\label{thm:khovanov-reduced-les-and-jones}`: `reducedKhovanovHomologyι`,
  `reducedKhovanovHomologyπ`, and `reducedKhovanovHomologyδ` form a long exact sequence;
  `mul_reducedKhovanovEulerChar_eq_khovanovEulerChar` cancels to
  `reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial` independently of `p`; and `unknot o` has
  reduced cohomology `R` in `(0, 0)` and `0` elsewhere.
* `\label{thm:khovanov-shumakovitch-char-two-splitting}`: when `(2 : R) = 0`,
  `TauCeti.Khovanov.circleShumakovitchNu` squares to zero, commutes with merges/splits, lifts to
  `TauCeti.PDCode.resolutionCubeNu` and `TauCeti.OrientedPDCode.khovanovComplexNu`, satisfies
  `ν ∘ X_p + X_p ∘ ν = id`, and splits `D.reducedKhovanovShortComplex p hD R j`, yielding
  `khovanovComplexCharTwoIso`, `khovanovHomologyCharTwoIso`, and
  `reducedKhovanovHomologyδ_eq_zero_of_two_eq_zero` (with witnesses over `ZMod 2` and `ℤ`).
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset HomologicalComplex LaurentPolynomial
  PiTensorProduct DualNumber TrivSqZeroExt

namespace TauCeti.Khovanov
universe u
private def circleMarkedPieceEquivFun (R : Type u) [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c : ι) (q : ℤ) :
    LinearMap.ker (circleX R c ∘ₗ ((circleQuantumGrading R ι).piece q).subtype) ≃ₗ[R]
      ({l : {l : ι → Bool // labelingQuantumDegree ι l = q} // l.1 c = true} → R) where
  toFun x l := (circlePieceBasis R ι q).repr x.1 l.1
  map_add' x y := by ext l; simp
  map_smul' r x := by ext l; simp
  invFun f := ⟨∑ l, f l • circlePieceBasis R ι q l.1, by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_sum, map_sum]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Submodule.coe_smul, map_smul, coe_circlePieceBasis, circleX_circleBasis,
        ite_eq_left_iff.mpr fun h ↦ absurd l.2 h, smul_zero]⟩
  left_inv x := by
    ext : 1; apply (circlePieceBasis R ι q).repr.injective; ext l
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    cases hlc : l.1 c
    · rw [Finset.sum_eq_zero fun l' _ ↦ by
        simp [show l'.1 ≠ l from fun h ↦ by have := l'.2; rw [h, hlc] at this; cases this]]
      have hsum := congrArg (fun z ↦ (circleBasis R ι).repr z (Function.update l.1 c true)) x.2
      rw [LinearMap.comp_apply, Submodule.coe_subtype, ← (circlePieceBasis R ι q).sum_repr x.1,
        Submodule.coe_sum, map_sum, map_sum] at hsum
      simp only [Submodule.coe_smul, coe_circlePieceBasis, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
      rw [Finset.sum_eq_single l] at hsum
      · rw [circleX_circleBasis, ite_eq_right_iff.mpr fun h ↦ by simp [hlc] at h,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at hsum; simpa using hsum.symm
      · intro l' _ hl'; rw [circleX_circleBasis]; split_ifs with hc'
        · simp
        · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (fun heq ↦ hl' <| Subtype.ext <|
            funext fun i ↦ by
              by_cases hi : i = c
              · subst hi; simp [hlc, show l'.1 i = false by simpa using hc']
              · simpa [hi] using congrFun heq.symm i), mul_zero]
      · simp
    · rw [Finset.sum_eq_single ⟨l, hlc⟩] <;>
        [simp; (intro l' _ hl'; simp [show l'.1 ≠ l from fun h ↦ hl' (Subtype.ext h)]); simp]
  right_inv f := by
    ext l; simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single l] <;>
      [simp; (intro l' _ hl'; simp [show l'.1 ≠ l.1 from fun h ↦ hl' (Subtype.ext h)]); simp]

section ShumakovitchNu
variable (R : Type u) [CommRing R]
/-- **Shumakovitch's `ν`-operator on a circle tensor**: the `R`-linear derivation summing `1 ↦ 0,
X ↦ 1` across all circles `c : ι`. -/
def circleShumakovitchNu {ι : Type*} [Fintype ι] : CircleTensor R ι →ₗ[R] CircleTensor R ι := by
  classical
  exact (circleBasis R ι).constr R fun l ↦
    ∑ c : ι, if l c then circleBasis R ι (Function.update l c false) else 0

/-- Evaluation of `circleShumakovitchNu` on a basis vector `circleBasis R ι l`, summing over all
circles `c` labelled `X` (`true`) and flipping each to `1` (`false`). -/
@[simp↓, grind =] theorem circleShumakovitchNu_circleBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι → Bool) : circleShumakovitchNu R (circleBasis R ι l) =
      ∑ c : ι, if l c then circleBasis R ι (Function.update l c false) else 0 := by
  rw [circleShumakovitchNu, Module.Basis.constr_basis]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hc <;> [(congr 1; funext i; by_cases hi : i = c <;> simp [hi]); rfl]

/-- Defining basis-expansion formula for `circleShumakovitchNu` on an arbitrary circle tensor. -/
theorem circleShumakovitchNu_def {ι : Type*} [Fintype ι] [DecidableEq ι] (x : CircleTensor R ι) :
    circleShumakovitchNu R x = ∑ l : ι → Bool, ((circleBasis R ι).repr x l) •
      ∑ c : ι, if l c then circleBasis R ι (Function.update l c false) else 0 := by
  conv_lhs => rw [← (circleBasis R ι).sum_repr x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, circleShumakovitchNu_circleBasis]

/-- Shumakovitch's `ν`-operator annihilates the unit element `1 : CircleTensor R ι`. -/
@[simp, grind =] theorem circleShumakovitchNu_one {ι : Type*} [Fintype ι] :
    circleShumakovitchNu R (1 : CircleTensor R ι) = 0 := by
  classical
  rw [← circleBasis_const_false, circleShumakovitchNu_circleBasis]; simp

/-- Shumakovitch's `ν`-operator on a circle tensor is homogeneous of quantum degree `+2`. -/
theorem isHomogeneous_circleShumakovitchNu {ι : Type*} [Fintype ι] :
    TauCeti.LinearMap.IsHomogeneous (circleShumakovitchNu R (ι := ι))
      (circleQuantumGrading R ι).piece (circleQuantumGrading R ι).piece 2 := by
  classical
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro q x hx
  rw [mem_circleQuantumGrading_piece_iff] at hx; rw [← (circleBasis R ι).sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun l _ ↦ ?_; rw [map_smul, circleShumakovitchNu_circleBasis]
  by_cases hl : (circleBasis R ι).repr x l = 0; · simp [hl]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_); split_ifs with hc
  · have hdeg := labelingQuantumDegree_update_true (ι := ι)
      (l := Function.update l c false) (i := c) (by simp)
    rw [Function.update_idem, ← hc, Function.update_eq_self, hx l hl] at hdeg
    rw [show q + 2 = labelingQuantumDegree ι (Function.update l c false) by omega]
    exact circleBasis_mem_circleQuantumGrading_piece _
  · exact zero_mem _
variable {R}
/-- Shumakovitch's `ν`-operator is self-adjoint with respect to `circleDuality`. -/
theorem circleDuality_circleShumakovitchNu {ι : Type*} [Fintype ι] (x y : CircleTensor R ι) :
    circleDuality R ι (circleShumakovitchNu R x) y =
      circleDuality R ι x (circleShumakovitchNu R y) := by
  classical
  refine DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.ext_basis (circleBasis R ι)
    (circleBasis R ι) (B := (circleDuality R ι).toLinearMap ∘ₗ circleShumakovitchNu R)
    (B' := ((circleDuality R ι).toLinearMap.flip ∘ₗ circleShumakovitchNu R).flip) fun l k ↦ ?_) x) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
    circleShumakovitchNu_circleBasis, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [circleDuality_comm (circleBasis R ι l)]
  cases hlc : l c <;> cases hkc : k c
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, LinearMap.zero_apply,
      circleDuality_apply_circleBasis, Module.Basis.repr_self, Finsupp.single_apply]
    exact (ite_eq_right_iff.mpr fun h ↦ by have hc := congrFun h c; simp [hlc] at hc).symm
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, LinearMap.zero_apply,
      circleDuality_apply_circleBasis, Module.Basis.repr_self, Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by have hc := congrFun h c; simp [hkc] at hc
  · simp only [↓reduceIte, circleDuality_apply_circleBasis, Module.Basis.repr_self,
      Finsupp.single_apply]; congr 1; apply propext
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ <;> by_cases hi : i = c
    · subst hi; simp [hlc]
    · have hi' := congrFun h i; rw [Function.update_of_ne hi] at hi' ⊢
      cases hli : l i <;> cases hki : k i <;> simp_all
    · subst hi; simp [hkc]
    · have hi' := congrFun h i; rw [Function.update_of_ne hi] at hi' ⊢
      cases hli : l i <;> cases hki : k i <;> simp_all

private lemma add_self_eq_zero_of_two_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (h2 : (2 : R) = 0) (m : M) : m + m = 0 := by rw [← two_smul R m, h2, zero_smul]

/-- **Clifford anticommutation on a circle tensor**: `ν ∘ X_{c₀} + X_{c₀} ∘ ν = id` for `2 = 0`. -/
theorem circleShumakovitchNu_circleX_add_circleX_circleShumakovitchNu
    {ι : Type*} [Fintype ι] [DecidableEq ι] (h2 : (2 : R) = 0) (c₀ : ι) :
    circleShumakovitchNu R ∘ₗ circleX R c₀ + circleX R c₀ ∘ₗ circleShumakovitchNu R =
      LinearMap.id := by
  refine (circleBasis R ι).ext fun l ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]; cases hc₀ : l c₀
  · rw [circleX_circleBasis, ite_eq_right_iff.mpr fun h ↦ by simp [hc₀] at h,
      circleShumakovitchNu_circleBasis, circleShumakovitchNu_circleBasis, map_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
      show (if Function.update l c₀ true c₀ = true then
        circleBasis R ι (Function.update (Function.update l c₀ true) c₀ false) else 0) =
        circleBasis R ι l by
        simp only [Function.update_self, ↓reduceIte, Function.update_idem]
        rw [← hc₀, Function.update_eq_self],
      show circleX R c₀ (if l c₀ = true then circleBasis R ι (Function.update l c₀ false) else 0) =
        0 by simp [hc₀], zero_add, add_assoc,
      show ∑ c ∈ Finset.univ.erase c₀, (if Function.update l c₀ true c = true then
          circleBasis R ι (Function.update (Function.update l c₀ true) c false) else 0) =
        ∑ c ∈ Finset.univ.erase c₀, circleX R c₀
          (if l c = true then circleBasis R ι (Function.update l c false) else 0) from
        Finset.sum_congr rfl fun c hc ↦ by
          have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
          rw [Function.update_of_ne hne]; split_ifs with hlc
          · rw [circleX_circleBasis, Function.update_of_ne hne.symm, hc₀,
              ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h, Function.update_comm hne.symm]
          · simp, add_self_eq_zero_of_two_eq_zero h2, add_zero]
  · rw [circleX_circleBasis, ite_eq_left_iff.mpr fun h ↦ absurd hc₀ h, map_zero, zero_add,
      circleShumakovitchNu_circleBasis, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
      ite_eq_left_iff.mpr fun h ↦ absurd hc₀ h, circleX_circleBasis, Function.update_self,
      ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h, Function.update_idem, ← hc₀,
      Function.update_eq_self, Finset.sum_eq_zero fun c hc ↦ by
        have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1; split_ifs with hlc
        · rw [circleX_circleBasis, Function.update_of_ne hne.symm, hc₀,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · exact map_zero _, add_zero]

private lemma circleBasis_eq_prod_single {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι → Bool) :
    circleBasis R ι l = ∏ c ∈ Finset.univ.filter (fun c ↦ l c = true),
      singleAlgHom (R := R) (A := fun _ ↦ R[ε]) c ε := by
  rw [circleBasis_apply, tprod_eq_prod_singleAlgHom,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c ↦ l c = true),
    show (∏ c ∈ Finset.univ.filter (fun c ↦ ¬ l c = true),
      singleAlgHom (R := R) (A := fun _ ↦ R[ε]) c (labelBasis R (l c))) = 1 from
      Finset.prod_eq_one fun c hc ↦ by
        cases hlc : l c
        · rw [labelBasis_false, map_one]
        · exact absurd hlc (Finset.mem_filter.mp hc).2, mul_one]
  exact Finset.prod_congr rfl fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2]

private lemma circleShumakovitchNu_singleAlgHom_eps_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h2 : (2 : R) = 0) (c : ι) (y : CircleTensor R ι) :
    circleShumakovitchNu R (singleAlgHom (R := R) (A := fun _ ↦ R[ε]) c ε * y) =
      y + singleAlgHom (R := R) (A := fun _ ↦ R[ε]) c ε * circleShumakovitchNu R y := by
  have hcl :=
    DFunLike.congr_fun (circleShumakovitchNu_circleX_add_circleX_circleShumakovitchNu h2 c) y
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, circleX_apply] at hcl
  rw [← add_zero (circleShumakovitchNu R _), ← add_self_eq_zero_of_two_eq_zero h2
    (singleAlgHom (R := R) (A := fun _ ↦ R[ε]) c ε * circleShumakovitchNu R y), ← add_assoc, hcl]

/-- When `(2 : R) = 0`, Shumakovitch's `ν`-operator on a circle tensor squares to zero. -/
theorem circleShumakovitchNu_comp_self {ι : Type*} [Fintype ι] (h2 : (2 : R) = 0) :
    circleShumakovitchNu R (ι := ι) ∘ₗ circleShumakovitchNu R = 0 := by
  classical
  refine (circleBasis R ι).ext fun l ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, circleBasis_eq_prod_single l]
  induction (Finset.univ.filter fun c ↦ l c = true) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, circleShumakovitchNu_singleAlgHom_eps_mul h2, map_add,
      circleShumakovitchNu_singleAlgHom_eps_mul h2, ih, mul_zero, add_zero,
      add_self_eq_zero_of_two_eq_zero h2]

/-- When `(2 : R) = 0`, Shumakovitch's `ν`-operator commutes with `fiberwiseMul f`. -/
theorem fiberwiseMul_circleShumakovitchNu {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (h2 : (2 : R) = 0) (f : σ → τ) (x : CircleTensor R σ) :
    fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f (circleShumakovitchNu R x) =
      circleShumakovitchNu R (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f x) := by
  classical
  refine DFunLike.congr_fun ((circleBasis R σ).ext
    (f₁ := (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f).toLinearMap ∘ₗ circleShumakovitchNu R)
    (f₂ := circleShumakovitchNu R ∘ₗ (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f).toLinearMap)
    fun l ↦ ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, circleBasis_eq_prod_single l]
  induction (Finset.univ.filter fun c ↦ l c = true) using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, circleShumakovitchNu_one, map_zero, show
      fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f (1 : CircleTensor R σ) = 1 from map_one _,
      circleShumakovitchNu_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, circleShumakovitchNu_singleAlgHom_eps_mul h2, map_add, map_mul,
      fiberwiseMul_singleAlgHom, ih, map_mul, fiberwiseMul_singleAlgHom,
      circleShumakovitchNu_singleAlgHom_eps_mul h2]

/-- When `(2 : R) = 0`, Shumakovitch's `ν`-operator commutes with `fiberwiseSplit f`. -/
theorem fiberwiseSplit_circleShumakovitchNu {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (h2 : (2 : R) = 0) (f : σ → τ) (x : CircleTensor R τ) :
    fiberwiseSplit f (circleShumakovitchNu R x) =
      circleShumakovitchNu R (fiberwiseSplit f x) := by
  apply (circleDuality R σ).injective; refine LinearMap.ext fun y ↦ ?_
  rw [circleDuality_fiberwiseSplit, circleDuality_circleShumakovitchNu,
    ← fiberwiseMul_circleShumakovitchNu h2, ← circleDuality_fiberwiseSplit,
    ← circleDuality_circleShumakovitchNu]
end ShumakovitchNu
/-- Specialization of `circleShumakovitchNu_comp_self` to `[CharP R 2]`. -/
@[simp] theorem circleShumakovitchNu_comp_self_charTwo (R : Type u) [CommRing R] [CharP R 2]
    {ι : Type*} [Fintype ι] :
    circleShumakovitchNu R (ι := ι) ∘ₗ circleShumakovitchNu R = 0 :=
  circleShumakovitchNu_comp_self (CharP.cast_eq_zero R 2)

/-- Positive witness over `ZMod 2` (`[Nontrivial (ZMod 2)]`): `(2 : ZMod 2) = 0` and `ν ∘ ν = 0`. -/
theorem circleShumakovitchNu_zmod_two_comp_self {ι : Type*} [Fintype ι] : (2 : ZMod 2) = 0 ∧
    circleShumakovitchNu (ZMod 2) (ι := ι) ∘ₗ circleShumakovitchNu (ZMod 2) = 0 :=
  ⟨CharP.cast_eq_zero (ZMod 2) 2, circleShumakovitchNu_comp_self_charTwo (ZMod 2)⟩

/-- Negative witness over `ℤ`: `circleShumakovitchNu ℤ` fails `ν ∘ ν = 0` on two circles. -/
theorem circleShumakovitchNu_comp_self_int_ne_zero :
    circleShumakovitchNu ℤ (ι := Bool) ∘ₗ circleShumakovitchNu ℤ ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun f ↦ (circleBasis ℤ Bool).repr
    (f (circleBasis ℤ Bool fun _ ↦ true)) (fun _ ↦ false)) h0
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, Finsupp.coe_zero,
    Pi.zero_apply, circleShumakovitchNu_circleBasis, Fintype.sum_bool, ↓reduceIte, map_add] at h
  simp [Function.update_self,
    show Function.update (Function.update (fun _ : Bool ↦ true) true false) false false =
      fun _ ↦ false by funext b; cases b <;> rfl,
    show Function.update (Function.update (fun _ : Bool ↦ true) false false) true false =
      fun _ ↦ false by funext b; cases b <;> rfl] at h

/-- Negative witness over `ℤ`: `circleShumakovitchNu ℤ` fails to commute with `fiberwiseSplit`. -/
theorem fiberwiseSplit_circleShumakovitchNu_int_ne :
    fiberwiseSplit (R := ℤ) (fun _ : Bool ↦ ())
        (circleShumakovitchNu ℤ (circleBasis ℤ Unit fun _ ↦ false)) ≠
      circleShumakovitchNu ℤ
        (fiberwiseSplit (R := ℤ) (fun _ : Bool ↦ ()) (circleBasis ℤ Unit fun _ ↦ false)) := by
  rw [circleShumakovitchNu_circleBasis, Fintype.sum_unique,
    ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h, map_zero, fiberwiseSplit_const_circleBasis,
    ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h, map_add, circleShumakovitchNu_circleBasis,
    circleShumakovitchNu_circleBasis]
  intro h0; have h := congrArg (fun z ↦ (circleBasis ℤ Bool).repr z (fun _ ↦ false)) h0.symm
  simp [show Function.update (id : Bool → Bool) true false = fun _ ↦ false by
      funext b; cases b <;> rfl,
    show Function.update (!· : Bool → Bool) false false = fun _ ↦ false by
      funext b; cases b <;> rfl] at h
end TauCeti.Khovanov

namespace TauCeti.PDCode
universe u
variable {n : ℕ} (D : PDCode n)
/-- Every PD-code equipped with a mark `p : D.Mark` has `0 < D.componentCount`. -/
theorem componentCount_pos_of_mark (p : D.Mark) : 0 < D.componentCount := by
  by_cases hn : n = 0
  · subst hn; have hcard : 0 < Fintype.card D.Mark := Fintype.card_pos_iff.mpr ⟨p⟩
    rw [D.card_mark, mul_zero, zero_add] at hcard; rw [D.componentCount_eq]; omega
  · exact D.componentCount_pos hn
section SaddleNu
variable {s t : Fin n → Bool} {c : Fin n} (hst : ∀ k, k ≠ c → s k = t k) (hc : s c ≠ t c)
  {R : Type u} [CommRing R]
/-- **Shumakovitch's `ν`-operator commutes with every saddle edge when `(2 : R) = 0`.** -/
theorem resolutionEdgeMap_circleShumakovitchNu (h2 : (2 : R) = 0)
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2)
    (x : Khovanov.CircleTensor R (D.ResolvedCircle s)) :
    D.resolutionEdgeMap hst hc h R (Khovanov.circleShumakovitchNu R x) =
      Khovanov.circleShumakovitchNu R (D.resolutionEdgeMap hst hc h R x) := by
  by_cases hs : #(D.circlesAt s c) = 2
  · rw [D.resolutionEdgeMap_eq_resolutionMergeMap hst hc h R hs, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, resolutionMergeMap_def,
      Khovanov.fiberwiseMul_circleShumakovitchNu h2]
  · rw [D.resolutionEdgeMap_eq_resolutionSplitMap hst hc h R (h.resolve_left hs),
      resolutionSplitMap_def, Khovanov.fiberwiseSplit_circleShumakovitchNu h2]
end SaddleNu
section CubeNu
variable (hD : D.IsPlanar) (R : Type u) [CommRing R]
private def resolutionCubeNuApp {j j' : ℤ} (hj : j' = j + 2) (S : Finset (Fin n)) :
    (D.resolutionCube hD R j).obj S ⟶ (D.resolutionCube hD R j').obj S :=
  ModuleCat.ofHom <|
    (LinearEquiv.ofInjective _ (D.resolutionCubeι_injective hD R j' S)).symm.toLinearMap ∘ₗ
      ((Khovanov.circleShumakovitchNu R) ∘ₗ (D.resolutionCubeι hD R j S).hom).codRestrict _
        fun x ↦ by
          have hx : (D.resolutionCubeι hD R j S).hom x ∈
              (Khovanov.circleQuantumGrading R (D.ResolvedCircle (cubeState S))).piece (j - #S) :=
            D.range_resolutionCubeι hD R j S ▸ LinearMap.mem_range_self _ x
          rw [D.range_resolutionCubeι]
          convert (Khovanov.isHomogeneous_circleShumakovitchNu R
            (ι := D.ResolvedCircle (cubeState S))).map_mem hx using 2; omega

@[reassoc] private theorem resolutionCubeNuApp_comp_resolutionCubeι {j j' : ℤ} (hj : j' = j + 2)
    (S : Finset (Fin n)) :
    D.resolutionCubeNuApp hD R hj S ≫ D.resolutionCubeι hD R j' S =
      D.resolutionCubeι hD R j S ≫ ModuleCat.ofHom (Khovanov.circleShumakovitchNu R) := by
  ext x; dsimp [resolutionCubeNuApp]
  exact Subtype.ext_iff.mp ((LinearEquiv.ofInjective (D.resolutionCubeι hD R j' S).hom
    (D.resolutionCubeι_injective hD R j' S)).apply_symm_apply _)

/-- **Shumakovitch's `ν`-map on the cube of resolutions** (`j' = j + 2`) when `(2 : R) = 0`. -/
def resolutionCubeNu (h2 : (2 : R) = 0) {j j' : ℤ} (hj : j' = j + 2 := by rfl) :
    D.resolutionCube hD R j ⟶ D.resolutionCube hD R j' :=
  NatTrans.ofCubeEdges (D.resolutionCubeNuApp hD R hj) fun S T h ↦ by
    obtain ⟨a, ha, rfl⟩ := h.exists_finset_insert
    have hst := cubeState_eq_of_covBy h ha (mem_insert_self a S)
    have hc := cubeState_ne_of_notMem_of_mem ha (mem_insert_self a S)
    rw [← cancel_mono (D.resolutionCubeι hD R j' (insert a S)), Category.assoc, Category.assoc,
      resolutionCubeNuApp_comp_resolutionCubeι,
      D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι_assoc hD R j ha,
      D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD R j' ha,
      resolutionCubeNuApp_comp_resolutionCubeι_assoc]
    ext x; exact (D.resolutionEdgeMap_circleShumakovitchNu hst hc h2
      (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) _).symm

/-- On each vertex `S`, `resolutionCubeNu` acts on the circle tensor by `circleShumakovitchNu`. -/
@[reassoc] theorem resolutionCubeNu_app_comp_resolutionCubeι (h2 : (2 : R) = 0) {j j' : ℤ}
    (hj : j' = j + 2) (S : Finset (Fin n)) :
    (D.resolutionCubeNu hD R h2 hj).app S ≫ D.resolutionCubeι hD R j' S =
      D.resolutionCubeι hD R j S ≫ ModuleCat.ofHom (Khovanov.circleShumakovitchNu R) := by
  rw [resolutionCubeNu, NatTrans.ofCubeEdges_app]
  exact D.resolutionCubeNuApp_comp_resolutionCubeι hD R hj S

/-- Shumakovitch's `ν`-map on the cube of resolutions squares to zero when `(2 : R) = 0`. -/
@[reassoc (attr := simp)] theorem resolutionCubeNu_comp_self (h2 : (2 : R) = 0) {j j' j'' : ℤ}
    (hj : j' = j + 2) (hj' : j'' = j' + 2) :
    D.resolutionCubeNu hD R h2 hj ≫ D.resolutionCubeNu hD R h2 hj' = 0 := by
  ext S : 2; rw [NatTrans.comp_app, NatTrans.app_zero,
    ← cancel_mono (D.resolutionCubeι hD R j'' S), Category.assoc,
    resolutionCubeNu_app_comp_resolutionCubeι, resolutionCubeNu_app_comp_resolutionCubeι_assoc,
    Limits.zero_comp]
  ext x; simpa using DFunLike.congr_fun (Khovanov.circleShumakovitchNu_comp_self h2)
    ((D.resolutionCubeι hD R j S).hom x)
end CubeNu
end TauCeti.PDCode

namespace TauCeti.OrientedPDCode
universe u
variable {n : ℕ} (D : OrientedPDCode n) (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar)
  (R : Type u) [CommRing R]
private theorem reducedKhovanovShortComplex_mk_shortExact (j : ℤ) :
    (ShortComplex.mk (D.reducedKhovanovComplexι p hD R j) (D.reducedKhovanovComplexπ p hD R j)
      (D.reducedKhovanovComplexι_π p hD R j)).ShortExact :=
  D.reducedKhovanovShortComplex_def p hD R j ▸ D.reducedKhovanovShortComplex_shortExact p hD R j

/-- **Reduced Khovanov cohomology** `Kh_red^{i, j}(D, p; R)` in cochain degree `i`. -/
abbrev reducedKhovanovHomology (i j : ℤ) : ModuleCat.{u} R :=
  (D.reducedKhovanovComplex p hD R j).homology i

/-- Defining equation for `reducedKhovanovHomology`. -/
theorem reducedKhovanovHomology_def (i j : ℤ) :
    D.reducedKhovanovHomology p hD R i j = (D.reducedKhovanovComplex p hD R j).homology i := (rfl)

/-- **Quotient-model isomorphism** `(D.reducedKhovanovQuotientComplex p hD R j).homology i ≅
D.reducedKhovanovHomology p hD R i j`. -/
def reducedKhovanovQuotientHomologyIso (i j : ℤ) :
    (D.reducedKhovanovQuotientComplex p hD R j).homology i ≅
      D.reducedKhovanovHomology p hD R i j :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
    (D.reducedKhovanovQuotientIso p hD R j)

/-- Forward morphism of `reducedKhovanovQuotientHomologyIso` is `homologyMap` of
`(D.reducedKhovanovQuotientIso p hD R j).hom`. -/
@[simp] theorem reducedKhovanovQuotientHomologyIso_hom (i j : ℤ) :
    (D.reducedKhovanovQuotientHomologyIso p hD R i j).hom =
      homologyMap (D.reducedKhovanovQuotientIso p hD R j).hom i := (rfl)

/-- Inverse morphism of `reducedKhovanovQuotientHomologyIso` is `homologyMap` of
`(D.reducedKhovanovQuotientIso p hD R j).inv`. -/
@[simp] theorem reducedKhovanovQuotientHomologyIso_inv (i j : ℤ) :
    (D.reducedKhovanovQuotientHomologyIso p hD R i j).inv =
      homologyMap (D.reducedKhovanovQuotientIso p hD R j).inv i := (rfl)

@[reassoc] private theorem reducedKhovanovComplexπ_comp_ι {k b : ℤ} (hb : b = k - 2) :
    D.reducedKhovanovComplexπ p hD R k ≫
      eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (show k - 1 = b + 1 by omega)) ≫
      D.reducedKhovanovComplexι p hD R b = D.khovanovComplexMarkX p hD R hb := by
  rw [D.reducedKhovanovComplexπ_def, D.reducedKhovanovComplexι_def]
  have haux (a : ℤ) (ha : a = k - 1) :
      eqToHom (D.reducedKhovanovComplex_apply p hD R (k - 1)).symm ≫
        eqToHom (congrArg (D.reducedKhovanovComplex p hD R) ha.symm) ≫
        eqToHom (D.reducedKhovanovComplex_apply p hD R a) ≫
        image.ι (D.khovanovComplexMarkX p hD R (j := a + 1) (j' := a - 1) (by omega)) ≫
        eqToHom (congrArg (D.khovanovComplex hD R) (show a - 1 = b by omega)) =
      image.ι (D.khovanovComplexMarkX p hD R (j := k - 1 + 1) (j' := k - 1 - 1) (by omega)) ≫
        eqToHom (congrArg (D.khovanovComplex hD R) (show k - 1 - 1 = b by omega)) := by
    subst ha; simp
  simp only [Category.assoc]; rw [haux (b + 1) (by omega), ← Category.assoc (factorThruImage _),
    image.fac]
  have hmark (x y : ℤ) (hx : x = k) (hy : y = b) (hxy : y = x - 2) :
      eqToHom (congrArg (D.khovanovComplex hD R) hx.symm) ≫
        D.khovanovComplexMarkX p hD R (j := x) (j' := y) hxy ≫
        eqToHom (congrArg (D.khovanovComplex hD R) hy) = D.khovanovComplexMarkX p hD R hb := by
    subst hx hy; simp
  exact hmark (k - 1 + 1) (k - 1 - 1) (by omega) (by omega) (by omega)

private def reducedKhovanovComplexXEquivPi (i j : ℤ) :
    ((D.reducedKhovanovComplex p hD R j).X i) ≃ₗ[R]
      ∀ T : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount},
        ({l : {l : D.toPDCode.ResolvedCircle (PDCode.cubeState T.1) → Bool //
            Khovanov.labelingQuantumDegree _ l =
              (j - 1) - D.positiveCrossingCount + 2 * D.negativeCrossingCount - #T.1} //
            l.1 (p.resolvedCircle (PDCode.cubeState T.1)) = true} → R) := by
  have hS : ((ShortComplex.mk (D.reducedKhovanovComplexι p hD R (j - 1))
      (D.reducedKhovanovComplexπ p hD R (j - 1))
      (D.reducedKhovanovComplexι_π p hD R (j - 1))).map
      (eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i)).ShortExact :=
    (reducedKhovanovShortComplex_mk_shortExact D p hD R (j - 1)).map_of_exact _
  let b := D.khovanovComplexMarkX p hD R (j := j - 1) (j' := j - 3) (by omega)
  have hkerEq : LinearMap.ker ((D.reducedKhovanovComplexπ p hD R (j - 1)).f i).hom =
      LinearMap.ker (b.f i).hom := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker]
    let m := (eqToHom (congrArg (D.reducedKhovanovComplex p hD R)
        (show j - 1 - 1 = j - 3 + 1 by omega)) ≫ D.reducedKhovanovComplexι p hD R (j - 3)).f i
    have hm : Function.Injective m.hom := by
      rw [← ModuleCat.mono_iff_injective]; dsimp [m]; infer_instance
    rw [show (b.f i).hom x = m.hom (((D.reducedKhovanovComplexπ p hD R (j - 1)).f i).hom x) by
      simpa [m, HomologicalComplex.comp_f, ModuleCat.hom_comp] using
        congrArg (fun g ↦ (g.f i).hom x)
          (reducedKhovanovComplexπ_comp_ι D p hD R (k := j - 1) (b := j - 3) (by omega)).symm]
    exact ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ hm (by rw [h0, map_zero])⟩
  let I := {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}
  let q := (j - 1) - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  let q' := (j - 3) - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  let fS (T : I) := Khovanov.circleX R (p.resolvedCircle (PDCode.cubeState T.1)) ∘ₗ
    ((Khovanov.circleQuantumGrading R _).piece (q - #T.1)).subtype
  let eV (T : I) := D.toPDCode.resolutionCubeVertexEquiv hD R q T.1
  let ePi : LinearMap.ker (b.f i).hom ≃ₗ[R] ∀ T : I, LinearMap.ker (fS T) :=
    { toFun := fun x T ↦ ⟨eV T ((D.khovanovComplexπ hD R (j - 1) T).hom x.1), by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
          PDCode.coe_resolutionCubeVertexEquiv]
        have hx0 : (b.f i ≫ D.khovanovComplexπ hD R (j - 3) T).hom x.1 = 0 := by
          simp [ModuleCat.hom_comp, LinearMap.mem_ker.mp x.2]
        have hcomp : (b.f i ≫ D.khovanovComplexπ hD R (j - 3) T) ≫
            D.toPDCode.resolutionCubeι hD R q' T.1 =
            D.khovanovComplexπ hD R (j - 1) T ≫ D.toPDCode.resolutionCubeι hD R q T.1 ≫
              ModuleCat.ofHom (Khovanov.circleX R (p.resolvedCircle (PDCode.cubeState T.1))) := by
          dsimp only [b]; rw [D.khovanovComplexMarkX_f_khovanovComplexπ, Category.assoc,
            D.toPDCode.resolutionCubeMarkX_app_comp_resolutionCubeι p hD R
              (j := q) (j' := q') (by omega) T.1]
        simpa [ModuleCat.hom_comp, hx0] using congrArg (fun g ↦ g.hom x.1) hcomp.symm⟩
      map_add' := fun x y ↦ by ext T : 2; simp
      map_smul' := fun r x ↦ by ext T : 2; simp
      invFun := fun g ↦ ⟨∑ T : I, (D.khovanovComplexι hD R (j - 1) T).hom ((eV T).symm (g T).1), by
        rw [LinearMap.mem_ker, map_sum]; refine Finset.sum_eq_zero fun T _ ↦ ?_
        have h1 := congrArg (fun f ↦ f.hom ((eV T).symm (g T).1))
          (D.khovanovComplexι_khovanovComplexMarkX_f p hD R (j := j - 1) (j' := j - 3) (by omega) T)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1; change (b.f i).hom _ = 0
        rw [h1]; suffices h0 : (D.toPDCode.resolutionCubeMarkX p hD R
            (j := q) (j' := q') (by omega)).app T.1 ((eV T).symm (g T).1) = 0 by rw [h0, map_zero]
        apply D.toPDCode.resolutionCubeι_injective hD R q' T.1
        have h2 := congrArg (fun f ↦ f.hom ((eV T).symm (g T).1))
          (D.toPDCode.resolutionCubeMarkX_app_comp_resolutionCubeι p hD R
            (j := q) (j' := q') (by omega) T.1)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, map_zero] at h2 ⊢
        rw [h2, ← PDCode.coe_resolutionCubeVertexEquiv, LinearEquiv.apply_symm_apply]
        exact LinearMap.mem_ker.mp (g T).2⟩
      left_inv := fun x ↦ by
        ext : 1; simp only [eV, LinearEquiv.symm_apply_apply]
        simpa only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
          LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using
          congrArg (fun f ↦ f.hom x.1) (D.khovanovComplex_total hD R (j - 1) i)
      right_inv := fun g ↦ by
        ext T : 2; apply (eV T).symm.injective
        simp only [eV, LinearEquiv.symm_apply_apply, map_sum]; rw [Finset.sum_eq_single T]
        · simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
            LinearMap.id_apply] using congrArg (fun f ↦ f.hom ((eV T).symm (g T).1))
            (D.khovanovComplexι_π_self hD R (j - 1) T)
        · intro S' _ hST
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] using congrArg (fun f ↦ f.hom ((eV S').symm (g S').1))
            (D.khovanovComplexι_π_of_ne hD R (j - 1) hST)
        · simp }
  exact (eqToIso (congrArg (fun C ↦ C.X i) (congrArg (D.reducedKhovanovComplex p hD R)
      (by omega)))).toLinearEquiv ≪≫ₗ LinearEquiv.ofInjective _ hS.moduleCat_injective_f ≪≫ₗ
    LinearEquiv.ofEq _ _ (hS.exact.moduleCat_range_eq_ker.trans hkerEq) ≪≫ₗ ePi ≪≫ₗ
    LinearEquiv.piCongrRight fun T : I ↦
      Khovanov.circleMarkedPieceEquivFun R (p.resolvedCircle (PDCode.cubeState T.1)) (q - #T.1)

/-- Every reduced cochain module `(D.reducedKhovanovComplex p hD R j).X i` is free over `R`. -/
instance instFreeReducedKhovanovComplexX (i j : ℤ) :
    Module.Free R ((D.reducedKhovanovComplex p hD R j).X i) :=
  Module.Free.of_equiv (D.reducedKhovanovComplexXEquivPi p hD R i j).symm

/-- Every cochain module `(D.reducedKhovanovComplex p hD R j).X i` is finitely generated. -/
instance instFiniteReducedKhovanovComplexX (i j : ℤ) :
    Module.Finite R ((D.reducedKhovanovComplex p hD R j).X i) :=
  Module.Finite.equiv (D.reducedKhovanovComplexXEquivPi p hD R i j).symm

/-- Over a Noetherian commutative ring `R`, reduced Khovanov cohomology is finitely generated. -/
instance instFiniteReducedKhovanovHomology [IsNoetherianRing R] (i j : ℤ) :
    Module.Finite R (D.reducedKhovanovHomology p hD R i j) := by
  let : Module.Finite R ((D.reducedKhovanovComplex p hD R j).sc i).X₂ :=
    inferInstanceAs (Module.Finite R ((D.reducedKhovanovComplex p hD R j).X i))
  exact ((D.reducedKhovanovComplex p hD R j).sc i).finite_homology

/-- No reduced cochain terms occur below `-n₋`. -/
instance instIsStrictlyGEReducedKhovanovComplex (j : ℤ) :
    (D.reducedKhovanovComplex p hD R j).IsStrictlyGE (-(D.negativeCrossingCount : ℤ)) := by
  rw [CochainComplex.isStrictlyGE_iff]; intro i hi
  exact IsZero.of_iso (IsZero.of_mono ((D.reducedKhovanovComplexι p hD R (j - 1)).f i)
    (CochainComplex.isZero_of_isStrictlyGE _ (-(D.negativeCrossingCount : ℤ)) i hi))
    (eqToIso (congrArg (fun C ↦ C.X i) (congrArg (D.reducedKhovanovComplex p hD R) (by omega))))

/-- No reduced cochain terms occur above `n₊`. -/
instance instIsStrictlyLEReducedKhovanovComplex (j : ℤ) :
    (D.reducedKhovanovComplex p hD R j).IsStrictlyLE D.positiveCrossingCount := by
  rw [CochainComplex.isStrictlyLE_iff]; intro i hi
  exact IsZero.of_iso (IsZero.of_mono ((D.reducedKhovanovComplexι p hD R (j - 1)).f i)
    (CochainComplex.isZero_of_isStrictlyLE _ D.positiveCrossingCount i hi))
    (eqToIso (congrArg (fun C ↦ C.X i) (congrArg (D.reducedKhovanovComplex p hD R) (by omega))))

/-- Reduced Khovanov cochain modules vanish outside `[-n₋, n₊]`. -/
theorem isZero_reducedKhovanovComplex_X_of_cochain_notMem_Icc {i : ℤ}
    (hi : i ∉ Set.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount) (j : ℤ) :
    IsZero ((D.reducedKhovanovComplex p hD R j).X i) :=
  (D.reducedKhovanovComplex p hD R j).isZero_X_of_notMem_Icc
    (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount (by simpa using hi)

/-- Reduced Khovanov cohomology vanishes outside `[-n₋, n₊]`. -/
theorem isZero_reducedKhovanovHomology_of_cochain_notMem_Icc {i : ℤ}
    (hi : i ∉ Set.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount) (j : ℤ) :
    IsZero (D.reducedKhovanovHomology p hD R i j) :=
  (D.reducedKhovanovComplex p hD R j).isZero_homology_of_notMem_Icc
    (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount (by simpa using hi)

/-- The reduced quantum-component complex vanishes outside `[n₊ - 2n₋ - k_A + 1, n₊ - 2n₋ + n +
k_B - 1]`. -/
theorem isZero_reducedKhovanovComplex_of_quantum_notMem_Icc {j : ℤ}
    (hj : j ∉ Set.Icc
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount -
        D.toPDCode.stateLoopCount (PDCode.cubeState ∅) + 1)
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount + n +
        D.toPDCode.stateLoopCount (PDCode.cubeState Finset.univ) - 1)) :
    IsZero (D.reducedKhovanovComplex p hD R j) := by
  by_cases hlow : j < (D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount -
      D.toPDCode.stateLoopCount (PDCode.cubeState ∅) + 1
  · exact IsZero.of_iso (IsZero.of_mono (D.reducedKhovanovComplexι p hD R (j - 1))
      (D.isZero_khovanovComplex_of_quantum_notMem_Icc hD R fun ⟨hl, _⟩ ↦ by omega))
      (eqToIso (congrArg (D.reducedKhovanovComplex p hD R) (by omega)))
  · have hz : IsZero (D.khovanovComplex hD R (j + 1)) :=
      D.isZero_khovanovComplex_of_quantum_notMem_Icc hD R fun ⟨_, hu⟩ ↦ hj ⟨by omega, by omega⟩
    have hz' : IsZero (D.reducedKhovanovComplex p hD R (j + 1 - 1)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (D.reducedKhovanovComplexπ p hD R (j + 1)),
        Category.comp_id, Limits.comp_zero]; exact hz.eq_of_src _ _
    exact IsZero.of_iso hz' (eqToIso (congrArg (D.reducedKhovanovComplex p hD R) (by omega)))

/-- Reduced Khovanov cohomology vanishes outside the shifted extreme-resolution quantum interval. -/
theorem isZero_reducedKhovanovHomology_of_quantum_notMem_Icc {j : ℤ}
    (hj : j ∉ Set.Icc
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount -
        D.toPDCode.stateLoopCount (PDCode.cubeState ∅) + 1)
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount + n +
        D.toPDCode.stateLoopCount (PDCode.cubeState Finset.univ) - 1)) (i : ℤ) :
    IsZero (D.reducedKhovanovHomology p hD R i j) :=
  (ExactAt.of_isZero ((eval _ _ i).map_isZero
    (D.isZero_reducedKhovanovComplex_of_quantum_notMem_Icc p hD R hj))).isZero_homology

/-- Only finitely many quantum components of the reduced Khovanov cochain complex are nonzero. -/
theorem finite_quantumSupport_reducedKhovanovComplex :
    {j : ℤ | ¬ IsZero (D.reducedKhovanovComplex p hD R j)}.Finite :=
  (Set.finite_Icc _ _).subset fun _ hj ↦ by
    by_contra h; exact hj (D.isZero_reducedKhovanovComplex_of_quantum_notMem_Icc p hD R h)

/-- Reduced Khovanov cohomology is supported in a finite rectangle in `(i, j) ∈ ℤ × ℤ` jointly. -/
theorem finite_bigradedSupport_reducedKhovanovHomology :
    {q : ℤ × ℤ | ¬ IsZero (D.reducedKhovanovHomology p hD R q.1 q.2)}.Finite := by
  refine ((Set.finite_Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount).prod
    (Set.finite_Icc ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount -
      D.toPDCode.stateLoopCount (PDCode.cubeState ∅) + 1) ((D.positiveCrossingCount : ℤ) -
      2 * D.negativeCrossingCount + n + D.toPDCode.stateLoopCount (PDCode.cubeState Finset.univ) -
      1))).subset ?_
  rintro ⟨i, j⟩ h; refine ⟨?_, ?_⟩
  · by_contra hi; exact h (D.isZero_reducedKhovanovHomology_of_cochain_notMem_Icc p hD R hi j)
  · by_contra hj; exact h (D.isZero_reducedKhovanovHomology_of_quantum_notMem_Icc p hD R hj i)

/-- Induced map `ι_* : Kh_red^{i, j + 1}(D, p; R) ⟶ Kh^{i, j}(D; R)` in cohomology. -/
abbrev reducedKhovanovHomologyι (i j : ℤ) :
    D.reducedKhovanovHomology p hD R i (j + 1) ⟶ D.khovanovHomology hD R i j :=
  homologyMap (D.reducedKhovanovComplexι p hD R j) i

/-- Induced map `π_* : Kh^{i, j}(D; R) ⟶ Kh_red^{i, j - 1}(D, p; R)` in cohomology. -/
abbrev reducedKhovanovHomologyπ (i j : ℤ) :
    D.khovanovHomology hD R i j ⟶ D.reducedKhovanovHomology p hD R i (j - 1) :=
  homologyMap (D.reducedKhovanovComplexπ p hD R j) i

/-- **Connecting homomorphism** `δ : Kh_red^{i, j - 1}(D, p; R) ⟶ Kh_red^{i + 1, j + 1}(D, p; R)`
of bidegree `(+1, +2)`. -/
def reducedKhovanovHomologyδ (i j : ℤ) :
    D.reducedKhovanovHomology p hD R i (j - 1) ⟶
      D.reducedKhovanovHomology p hD R (i + 1) (j + 1) :=
  (reducedKhovanovShortComplex_mk_shortExact D p hD R j).δ i (i + 1) rfl

private theorem eqToHom_shortExact_δ {S T : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)}
    (h : S = T) (hS : S.ShortExact) (i : ℤ) : (h ▸ hS).δ i (i + 1) rfl =
      eqToHom (congrArg (fun C ↦ C.homology i) (congrArg ShortComplex.X₃ h)).symm ≫
        hS.δ i (i + 1) rfl ≫
        eqToHom (congrArg (fun C ↦ C.homology (i + 1)) (congrArg ShortComplex.X₁ h)) := by
  subst h; simp

/-- Unfolding of `reducedKhovanovHomologyδ` via `reducedKhovanovShortComplex`. -/
theorem reducedKhovanovHomologyδ_def (i j : ℤ) :
    D.reducedKhovanovHomologyδ p hD R i j =
      eqToHom (congrArg (fun C ↦ C.homology i) (D.reducedKhovanovShortComplex_X₃ p hD R j)).symm ≫
        (D.reducedKhovanovShortComplex_shortExact p hD R j).δ i (i + 1) rfl ≫
        eqToHom (congrArg (fun C ↦ C.homology (i + 1))
          (D.reducedKhovanovShortComplex_X₁ p hD R j)) :=
  eqToHom_shortExact_δ R (D.reducedKhovanovShortComplex_def p hD R j)
    (D.reducedKhovanovShortComplex_shortExact p hD R j) i

/-- Composing `reducedKhovanovHomologyι` with `reducedKhovanovHomologyπ` is zero. -/
@[reassoc (attr := simp)] theorem reducedKhovanovHomologyι_comp_π (i j : ℤ) :
    D.reducedKhovanovHomologyι p hD R i j ≫ D.reducedKhovanovHomologyπ p hD R i j = 0 := by
  rw [← homologyMap_comp, D.reducedKhovanovComplexι_π, homologyMap_zero]

/-- Composing `reducedKhovanovHomologyπ` with `reducedKhovanovHomologyδ` is zero. -/
@[reassoc (attr := simp)] theorem reducedKhovanovHomologyπ_comp_δ (i j : ℤ) :
    D.reducedKhovanovHomologyπ p hD R i j ≫ D.reducedKhovanovHomologyδ p hD R i j = 0 :=
  (reducedKhovanovShortComplex_mk_shortExact D p hD R j).comp_δ i (i + 1) rfl

/-- Composing `reducedKhovanovHomologyδ` with `reducedKhovanovHomologyι` is zero. -/
@[reassoc (attr := simp)] theorem reducedKhovanovHomologyδ_comp_ι (i j : ℤ) :
    D.reducedKhovanovHomologyδ p hD R i j ≫ D.reducedKhovanovHomologyι p hD R (i + 1) j = 0 :=
  (reducedKhovanovShortComplex_mk_shortExact D p hD R j).δ_comp i (i + 1) rfl

/-- Exactness of the unreduced–reduced cohomology sequence at `Kh^{i, j}(D; R)`. -/
theorem reducedKhovanovHomology_exact_middle (i j : ℤ) :
    (ShortComplex.mk (D.reducedKhovanovHomologyι p hD R i j)
      (D.reducedKhovanovHomologyπ p hD R i j)
      (D.reducedKhovanovHomologyι_comp_π p hD R i j)).Exact :=
  (reducedKhovanovShortComplex_mk_shortExact D p hD R j).homology_exact₂ i

/-- Exactness of the unreduced–reduced cohomology sequence at `Kh_red^{i, j - 1}(D, p; R)`. -/
theorem reducedKhovanovHomology_exact_right (i j : ℤ) :
    (ShortComplex.mk (D.reducedKhovanovHomologyπ p hD R i j)
      (D.reducedKhovanovHomologyδ p hD R i j)
      (D.reducedKhovanovHomologyπ_comp_δ p hD R i j)).Exact :=
  (reducedKhovanovShortComplex_mk_shortExact D p hD R j).homology_exact₃ i (i + 1) rfl

/-- Exactness of the unreduced–reduced cohomology sequence at `Kh_red^{i + 1, j + 1}(D, p; R)`. -/
theorem reducedKhovanovHomology_exact_left (i j : ℤ) :
    (ShortComplex.mk (D.reducedKhovanovHomologyδ p hD R i j)
      (D.reducedKhovanovHomologyι p hD R (i + 1) j)
      (D.reducedKhovanovHomologyδ_comp_ι p hD R i j)).Exact :=
  (reducedKhovanovShortComplex_mk_shortExact D p hD R j).homology_exact₁ i (i + 1) rfl
section EulerCharacteristic
section Nontrivial
variable [Nontrivial R]
/-- Only finitely many quantum degrees have nonzero reduced Khovanov Euler characteristic. -/
theorem finite_support_homologyEulerChar_reducedKhovanovComplex :
    (Function.support fun j ↦ (D.reducedKhovanovComplex p hD R j).homologyEulerChar).Finite := by
  refine (D.finite_quantumSupport_reducedKhovanovComplex p hD R).subset fun j hj hK ↦ hj ?_
  exact finsum_eq_zero_of_forall_eq_zero fun i ↦ by
    rw [ModuleCat.finrank_eq_zero_of_isZero
      (ExactAt.of_isZero ((eval _ _ i).map_isZero hK)).isZero_homology, Nat.cast_zero, mul_zero]

/-- **Reduced graded Khovanov Euler characteristic** `χ_q Kh_red(D, p; R) ∈ ℤ[T;T⁻¹]`. -/
def reducedKhovanovEulerChar : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite
    (fun j ↦ (D.reducedKhovanovComplex p hD R j).homologyEulerChar)
    (finite_support_homologyEulerChar_reducedKhovanovComplex D p hD R)

/-- Defining equation for `reducedKhovanovEulerChar`. -/
theorem reducedKhovanovEulerChar_def :
    D.reducedKhovanovEulerChar p hD R = AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
      (fun j ↦ (D.reducedKhovanovComplex p hD R j).homologyEulerChar)
      (finite_support_homologyEulerChar_reducedKhovanovComplex D p hD R)) := (rfl)

/-- The `j`-th coefficient of `reducedKhovanovEulerChar` is the Euler characteristic in degree
`j`. -/
@[simp, grind =] theorem coeff_reducedKhovanovEulerChar (j : ℤ) :
    (D.reducedKhovanovEulerChar p hD R).coeff j =
      (D.reducedKhovanovComplex p hD R j).homologyEulerChar := by
  rw [reducedKhovanovEulerChar_def, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]

/-- Honest finite alternating-sum formula for each coefficient of `reducedKhovanovEulerChar`. -/
theorem coeff_reducedKhovanovEulerChar_eq_sum (j : ℤ) :
    (D.reducedKhovanovEulerChar p hD R).coeff j =
      ∑ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
        (i.negOnePow : ℤ) * Module.finrank R (D.reducedKhovanovHomology p hD R i j) := by
  rw [coeff_reducedKhovanovEulerChar, homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ _
    (finrankSupport_homology_subset_Icc (D.reducedKhovanovComplex p hD R j)
      (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [ComplexShape.eulerCharSignsUpInt_χ]
end Nontrivial
variable [IsNoetherianRing R] [HasRankNullity.{u} R]
/-- Multiplying `reducedKhovanovEulerChar` by `T 1 + T (-1)` gives `khovanovEulerChar`. -/
theorem mul_reducedKhovanovEulerChar_eq_khovanovEulerChar :
    (T 1 + T (-1)) * D.reducedKhovanovEulerChar p hD R = D.khovanovEulerChar hD R := by
  ext j; rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul, coeff_T_mul,
    sub_neg_eq_add, coeff_reducedKhovanovEulerChar, coeff_reducedKhovanovEulerChar,
    coeff_khovanovEulerChar, add_comm]
  let a := -(D.negativeCrossingCount : ℤ); let b := (D.positiveCrossingCount : ℤ)
  rw [← CochainComplex.eulerChar_eq_homologyEulerChar _ (fun _ ↦ inferInstance) a b,
      ← CochainComplex.eulerChar_eq_homologyEulerChar _ (fun _ ↦ inferInstance) a b,
      ← CochainComplex.eulerChar_eq_homologyEulerChar _ (fun _ ↦ inferInstance) a b,
      eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ (finrankSupport_X_subset_Icc _ a b),
      eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ (finrankSupport_X_subset_Icc _ a b),
      eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ (finrankSupport_X_subset_Icc _ a b),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hse : ((ShortComplex.mk (D.reducedKhovanovComplexι p hD R j)
      (D.reducedKhovanovComplexπ p hD R j) (D.reducedKhovanovComplexι_π p hD R j)).map
      (eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i)).ShortExact :=
    (reducedKhovanovShortComplex_mk_shortExact D p hD R j).map_of_exact _
  let : Module.Finite R ((ShortComplex.mk (D.reducedKhovanovComplexι p hD R j)
      (D.reducedKhovanovComplexπ p hD R j) (D.reducedKhovanovComplexι_π p hD R j)).map
      (eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i)).X₂ :=
    inferInstanceAs (Module.Finite R ((D.khovanovComplex hD R j).X i))
  rw [show Module.finrank R ((D.khovanovComplex hD R j).X i) =
      Module.finrank R ((D.reducedKhovanovComplex p hD R (j + 1)).X i) +
        Module.finrank R ((D.reducedKhovanovComplex p hD R (j - 1)).X i) from
    hse.moduleCat_finrank_eq_add, Nat.cast_add, mul_add]

/-- **Direct categorification of the Jones polynomial by reduced Khovanov cohomology**: over any
Noetherian commutative ring `R` with rank-nullity, `χ_q Kh_red = J(D)` at `-q`. -/
theorem reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial :
    D.reducedKhovanovEulerChar p hD R =
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-genericUnit ℤ) D.jonesPolynomial := by
  refine mul_left_cancel₀ (a := (T 1 + T (-1) : ℤ[T;T⁻¹])) (fun h0 ↦ by
    have hc := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 1) h0; simp [AddMonoidAlgebra.coeff_add] at hc)
    ?_
  rw [D.mul_reducedKhovanovEulerChar_eq_khovanovEulerChar p hD R,
    D.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial hD R (D.toPDCode.componentCount_pos_of_mark p)]

/-- **Mark independence of the reduced graded Euler characteristic**. -/
theorem reducedKhovanovEulerChar_eq_of_mark (p' : D.toPDCode.Mark) :
    D.reducedKhovanovEulerChar p hD R = D.reducedKhovanovEulerChar p' hD R := by
  rw [D.reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial p hD R,
    D.reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial p' hD R]
end EulerCharacteristic
section Unknot
/-- The canonical mark on the unique circle of the crossing-free unknot `unknot o`. -/
def unknotMark (o : Bool) : (unknot o).toPDCode.Mark :=
  PDCode.Mark.onCircle (unknot o).toPDCode ⟨0, by
    rw [← card_crossinglessComponents, crossinglessComponents_unknot, Multiset.card_singleton]
    omega⟩

/-- Unfolding of `unknotMark` as the mark on the unique crossing-free circle of `unknot o`. -/
theorem unknotMark_def (o : Bool) :
    unknotMark o = PDCode.Mark.onCircle (unknot o).toPDCode ⟨0, by
      rw [← card_crossinglessComponents, crossinglessComponents_unknot, Multiset.card_singleton]
      omega⟩ := (rfl)

/-- Evaluation of `(unknotMark o).resolvedCircle` at the empty smoothing state. -/
@[simp] theorem resolvedCircle_unknotMark (o : Bool) (s : Fin 0 → Bool) :
    (unknotMark o).resolvedCircle s = Sum.inr ⟨0, by
      rw [← card_crossinglessComponents, crossinglessComponents_unknot, Multiset.card_singleton]
      omega⟩ :=
  PDCode.Mark.resolvedCircle_onCircle (D := (unknot o).toPDCode) _ s

/-- The crossing-free unknot `unknot o` has a unique combinatorial mark, namely `unknotMark o`. -/
instance instUniqueMarkUnknot (o : Bool) : Unique (unknot o).toPDCode.Mark where
  default := unknotMark o
  uniq m := Fintype.card_le_one_iff.mp (by
    rw [PDCode.card_mark, mul_zero, zero_add, ← card_crossinglessComponents,
      crossinglessComponents_unknot, Multiset.card_singleton]) m (unknotMark o)

private theorem isZero_khovanovComplex_unknot (o : Bool) (hU : (unknot o).toPDCode.IsPlanar)
    {j : ℤ} (hj : j ≠ 1 ∧ j ≠ -1) : IsZero ((unknot o).khovanovComplex hU R j) := by
  rw [IsZero.iff_id_eq_zero]; ext i : 1; by_cases hi : i = 0
  · subst hi; exact (IsZero.of_iso (IsZero.of_iso
      (isZero_homology_khovanovComplex_unknot R o hU (Or.inr hj))
      (khovanovComplexHomologyZeroIso (unknot o) hU R j).symm)
      (khovanovComplexXZeroIso (unknot o) hU R j)).eq_of_src _ _
  · exact (isZero_khovanovComplex_X (unknot o) hU R j hi).eq_of_src _ _

private theorem isZero_reducedKhovanovComplex_unknot_of_ne_zero (o : Bool)
    (p₀ : (unknot o).toPDCode.Mark) (hU : (unknot o).toPDCode.IsPlanar) {j : ℤ} (hj : j ≠ 0) :
    IsZero ((unknot o).reducedKhovanovComplex p₀ hU R j) := by
  by_cases hj2 : j = -2
  · subst hj2; exact IsZero.of_mono ((unknot o).reducedKhovanovComplexι p₀ hU R (-3))
      (isZero_khovanovComplex_unknot R o hU ⟨by omega, by omega⟩)
  · have hsup : IsZero ((unknot o).khovanovComplex hU R (j + 1)) :=
      isZero_khovanovComplex_unknot R o hU ⟨by omega, by omega⟩
    have hz : IsZero ((unknot o).reducedKhovanovComplex p₀ hU R (j + 1 - 1)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi ((unknot o).reducedKhovanovComplexπ p₀ hU R (j + 1)),
        Category.comp_id, Limits.comp_zero]; exact hsup.eq_of_src _ _
    exact IsZero.of_iso hz (eqToIso (congrArg
      ((unknot o).reducedKhovanovComplex p₀ hU R) (by omega)))

/-- **Reduced Khovanov cohomology of `unknot o` in bidegree `(0, 0)`**: `Kh_red^{0, 0} ≅ R`. -/
def reducedKhovanovHomologyUnknotIso (o : Bool) (p₀ : (unknot o).toPDCode.Mark)
    (hU : (unknot o).toPDCode.IsPlanar) :
    (unknot o).reducedKhovanovHomology p₀ hU R 0 0 ≅ ModuleCat.of R R := by
  have hse := reducedKhovanovShortComplex_mk_shortExact (unknot o) p₀ hU R 1
  have hz1 : IsZero ((unknot o).reducedKhovanovComplex p₀ hU R (1 + 1)) :=
    isZero_reducedKhovanovComplex_unknot_of_ne_zero R o p₀ hU (by omega)
  have hqi : QuasiIso ((unknot o).reducedKhovanovComplexπ p₀ hU R 1) :=
    hse.quasiIso_g_iff.mpr fun k ↦ ExactAt.of_isZero ((eval _ _ k).map_isZero hz1)
  let : IsIso (homologyMap ((unknot o).reducedKhovanovComplexπ p₀ hU R 1) 0) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]; exact (quasiIso_iff _).mp hqi 0
  exact (asIso (homologyMap ((unknot o).reducedKhovanovComplexπ p₀ hU R 1) 0)).symm ≪≫
    khovanovComplexHomologyUnknotIso R o hU (Or.inl rfl)

/-- **Reduced Khovanov cohomology of `unknot o` vanishes outside `(0, 0)`.** -/
theorem isZero_reducedKhovanovHomology_unknot (o : Bool) (p₀ : (unknot o).toPDCode.Mark)
    (hU : (unknot o).toPDCode.IsPlanar) {i j : ℤ} (hij : (i, j) ≠ (0, 0)) :
    IsZero ((unknot o).reducedKhovanovHomology p₀ hU R i j) := by
  by_cases hj : j = 0
  · subst hj; refine (unknot o).isZero_reducedKhovanovHomology_of_cochain_notMem_Icc p₀ hU R ?_ 0
    have h0 := (unknot o).positiveCrossingCount_add_negativeCrossingCount
    simp [show (unknot o).negativeCrossingCount = 0 by omega,
      show (unknot o).positiveCrossingCount = 0 by omega,
      show i ≠ 0 from fun h ↦ hij (by rw [h])]
  · exact (ExactAt.of_isZero ((eval _ _ i).map_isZero
      (isZero_reducedKhovanovComplex_unknot_of_ne_zero R o p₀ hU hj))).isZero_homology
end Unknot
section ShumakovitchSplitting
/-- **Shumakovitch's normalized `ν`-cochain map** `ν : C^{•, j}(D; R) ⟶ C^{•, j'}(D; R)` (`j' =
j + 2`) when `(2 : R) = 0`. -/
def khovanovComplexNu (h2 : (2 : R) = 0) {j j' : ℤ} (hj : j' = j + 2 := by rfl) :
    D.khovanovComplex hD R j ⟶ D.khovanovComplex hD R j' :=
  eqToHom (D.khovanovComplex_apply hD R j) ≫
    ((ComplexShape.embeddingUp'Add (1 : ℤ) D.negativeCrossingCount).restrictionFunctor
      (ModuleCat.{u} R)).map (NatTrans.cubeComplexMap (D.toPDCode.resolutionCubeNu hD R h2
        (by omega))) ≫ eqToHom (D.khovanovComplex_apply hD R j').symm

/-- Defining equation for `khovanovComplexNu`. -/
theorem khovanovComplexNu_def (h2 : (2 : R) = 0) {j j' : ℤ} (hj : j' = j + 2) :
    D.khovanovComplexNu hD R h2 hj = eqToHom (D.khovanovComplex_apply hD R j) ≫
      ((ComplexShape.embeddingUp'Add (1 : ℤ) D.negativeCrossingCount).restrictionFunctor
        (ModuleCat.{u} R)).map (NatTrans.cubeComplexMap (D.toPDCode.resolutionCubeNu hD R h2
          (by omega))) ≫ eqToHom (D.khovanovComplex_apply hD R j').symm := (rfl)

/-- On each state summand `S`, `khovanovComplexNu` acts by `resolutionCubeNu`. -/
@[reassoc (attr := simp)] theorem khovanovComplexι_khovanovComplexNu_f (h2 : (2 : R) = 0)
    {j j' : ℤ} (hj : j' = j + 2) {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R j S ≫ (D.khovanovComplexNu hD R h2 hj).f i =
      (D.toPDCode.resolutionCubeNu hD R h2 (by omega)).app S.1 ≫
        D.khovanovComplexι hD R j' S := by
  rw [khovanovComplexNu, D.khovanovComplexι_def, D.khovanovComplexι_def]
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
    HomologicalComplex.eqToHom_f, ComplexShape.Embedding.restrictionFunctor_map,
    HomologicalComplex.restrictionMap_f]
  simp only [eqToHom_trans_assoc, Category.assoc]
  erw [eqToHom_refl, Category.id_comp, NatTrans.ι_cubeComplexMap_f_assoc]; rfl

/-- Shumakovitch's `ν`-cochain map squares to zero when `(2 : R) = 0`. -/
@[reassoc (attr := simp)] theorem khovanovComplexNu_comp_self (h2 : (2 : R) = 0) {j j' j'' : ℤ}
    (hj : j' = j + 2) (hj' : j'' = j' + 2) :
    D.khovanovComplexNu hD R h2 hj ≫ D.khovanovComplexNu hD R h2 hj' = 0 := by
  ext i : 1; refine D.khovanovComplex_hom_ext hD R j fun S ↦ ?_
  rw [HomologicalComplex.comp_f, khovanovComplexι_khovanovComplexNu_f_assoc,
    khovanovComplexι_khovanovComplexNu_f, ← NatTrans.comp_app_assoc,
    PDCode.resolutionCubeNu_comp_self, NatTrans.app_zero, Limits.zero_comp,
    HomologicalComplex.zero_f, Limits.comp_zero]

/-- **Clifford anticommutation on the normalized Khovanov cochain complex**: `ν ∘ X_p + X_p ∘ ν =
id` when `(2 : R) = 0`. -/
theorem khovanovComplexNu_comp_markX_add_markX_comp_nu (h2 : (2 : R) = 0) (j : ℤ) :
    D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl ≫
        D.khovanovComplexMarkX p hD R (j := j + 2) (j' := j) (by omega) +
      D.khovanovComplexMarkX p hD R (j := j) (j' := j - 2) rfl ≫
        D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega) =
      𝟙 (D.khovanovComplex hD R j) := by
  ext i : 1; refine D.khovanovComplex_hom_ext hD R j fun S ↦ ?_
  rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
    khovanovComplexι_khovanovComplexNu_f_assoc, D.khovanovComplexι_khovanovComplexMarkX_f,
    D.khovanovComplexι_khovanovComplexMarkX_f_assoc, khovanovComplexι_khovanovComplexNu_f]
  simp only [← Category.assoc]; rw [← Preadditive.add_comp]
  let q := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  suffices hsum :
      (D.toPDCode.resolutionCubeNu hD R h2
        (j := q) (j' := j + 2 - D.positiveCrossingCount + 2 * D.negativeCrossingCount)
        (by omega)).app S.1 ≫ (D.toPDCode.resolutionCubeMarkX p hD R (by omega)).app S.1 +
      (D.toPDCode.resolutionCubeMarkX p hD R
        (j := q) (j' := j - 2 - D.positiveCrossingCount + 2 * D.negativeCrossingCount)
        (by omega)).app S.1 ≫ (D.toPDCode.resolutionCubeNu hD R h2 (by omega)).app S.1 = 𝟙 _ by
    rw [hsum, Category.id_comp]
  rw [← cancel_mono (D.toPDCode.resolutionCubeι hD R q S.1), Preadditive.add_comp, Category.id_comp,
    Category.assoc, Category.assoc, D.toPDCode.resolutionCubeMarkX_app_comp_resolutionCubeι,
    PDCode.resolutionCubeNu_app_comp_resolutionCubeι_assoc,
    PDCode.resolutionCubeNu_app_comp_resolutionCubeι,
    D.toPDCode.resolutionCubeMarkX_app_comp_resolutionCubeι_assoc,
    ← Preadditive.comp_add, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
    ← ModuleCat.ofHom_add, add_comm (Khovanov.circleX R _ ∘ₗ _),
    Khovanov.circleShumakovitchNu_circleX_add_circleX_circleShumakovitchNu h2,
    ModuleCat.ofHom_id, Category.comp_id]

private def mkShortComplexSplitting
    {X₁ X₂ X₃ : CochainComplex (ModuleCat.{u} R) ℤ} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    (hzero : f ≫ g = 0) [Mono f] [Epi g] (r : X₂ ⟶ X₁) (s : X₃ ⟶ X₂)
    (hid : r ≫ f + g ≫ s = 𝟙 X₂) : (ShortComplex.mk f g hzero).Splitting where
  r := r; s := s; id := hid
  f_r := by
    rw [← cancel_mono f, Category.id_comp, Category.assoc]
    simpa only [Preadditive.comp_add, Category.comp_id, ← Category.assoc f g s, hzero,
      Limits.zero_comp, add_zero] using congrArg (fun m ↦ f ≫ m) hid
  s_g := by
    rw [← cancel_epi g, Category.comp_id, ← Category.assoc]
    simpa only [Preadditive.add_comp, Category.id_comp, Category.assoc r f g, hzero,
      Limits.comp_zero, zero_add] using congrArg (fun m ↦ m ≫ g) hid

private def reducedKhovanovMkSplitting (h2 : (2 : R) = 0) (j : ℤ) :
    (ShortComplex.mk (D.reducedKhovanovComplexι p hD R j) (D.reducedKhovanovComplexπ p hD R j)
      (D.reducedKhovanovComplexι_π p hD R j)).Splitting :=
  mkShortComplexSplitting R (D.reducedKhovanovComplexι_π p hD R j)
    (D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl ≫
      D.reducedKhovanovComplexπ p hD R (j + 2) ≫
      eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)))
    (eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) ≫
      D.reducedKhovanovComplexι p hD R (j - 2) ≫
      D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega)) <| by
    simp only [Category.assoc]
    rw [reducedKhovanovComplexπ_comp_ι D p hD R (k := j + 2) (b := j) (by omega),
      reducedKhovanovComplexπ_comp_ι_assoc D p hD R (k := j) (b := j - 2) rfl]
    exact D.khovanovComplexNu_comp_markX_add_markX_comp_nu p hD R h2 j

/-- Shumakovitch's characteristic-two splitting (`r = ν ≫ π`, `s = ι ≫ ν`) when `2 = 0`. -/
def reducedKhovanovShortComplexSplitting (h2 : (2 : R) = 0) (j : ℤ) :
    (D.reducedKhovanovShortComplex p hD R j).Splitting :=
  (D.reducedKhovanovShortComplex_def p hD R j).symm ▸ reducedKhovanovMkSplitting D p hD R h2 j

private theorem eqToHom_splitting_r {S T : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)}
    (h : S = T) (spl : T.Splitting) : eqToHom (congrArg ShortComplex.X₂ h).symm ≫
      (h.symm ▸ spl).r ≫ eqToHom (congrArg ShortComplex.X₁ h) = spl.r := by subst h; simp

private theorem eqToHom_splitting_s {S T : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)}
    (h : S = T) (spl : T.Splitting) : eqToHom (congrArg ShortComplex.X₃ h).symm ≫
      (h.symm ▸ spl).s ≫ eqToHom (congrArg ShortComplex.X₂ h) = spl.s := by subst h; simp

/-- Explicit retraction formula `r = ν ≫ π` for Shumakovitch's splitting. -/
theorem reducedKhovanovShortComplexSplitting_r (h2 : (2 : R) = 0) (j : ℤ) :
    eqToHom (D.reducedKhovanovShortComplex_X₂ p hD R j).symm ≫
        (D.reducedKhovanovShortComplexSplitting p hD R h2 j).r ≫
        eqToHom (D.reducedKhovanovShortComplex_X₁ p hD R j) =
      D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl ≫
        D.reducedKhovanovComplexπ p hD R (j + 2) ≫
        eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) :=
  eqToHom_splitting_r R (D.reducedKhovanovShortComplex_def p hD R j) _

/-- Explicit section formula `s = ι ≫ ν` for Shumakovitch's splitting. -/
theorem reducedKhovanovShortComplexSplitting_s (h2 : (2 : R) = 0) (j : ℤ) :
    eqToHom (D.reducedKhovanovShortComplex_X₃ p hD R j).symm ≫
        (D.reducedKhovanovShortComplexSplitting p hD R h2 j).s ≫
        eqToHom (D.reducedKhovanovShortComplex_X₂ p hD R j) =
      eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) ≫
        D.reducedKhovanovComplexι p hD R (j - 2) ≫
        D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega) :=
  eqToHom_splitting_s R (D.reducedKhovanovShortComplex_def p hD R j) _

/-- Characteristic-two cochain biproduct decomposition (`2 = 0`). -/
def khovanovComplexCharTwoIso (h2 : (2 : R) = 0) (j : ℤ) :
    D.khovanovComplex hD R j ≅
      D.reducedKhovanovComplex p hD R (j + 1) ⊞ D.reducedKhovanovComplex p hD R (j - 1) :=
  (reducedKhovanovMkSplitting D p hD R h2 j).isoBinaryBiproduct

/-- First projection of `khovanovComplexCharTwoIso` is `ν ≫ π`. -/
@[reassoc (attr := simp)] theorem khovanovComplexCharTwoIso_hom_fst (h2 : (2 : R) = 0) (j : ℤ) :
    (D.khovanovComplexCharTwoIso p hD R h2 j).hom ≫ biprod.fst =
      D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl ≫
        D.reducedKhovanovComplexπ p hD R (j + 2) ≫
        eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) := biprod.lift_fst _ _

/-- Second projection of `khovanovComplexCharTwoIso` is `π`. -/
@[reassoc (attr := simp)] theorem khovanovComplexCharTwoIso_hom_snd (h2 : (2 : R) = 0) (j : ℤ) :
    (D.khovanovComplexCharTwoIso p hD R h2 j).hom ≫ biprod.snd =
      D.reducedKhovanovComplexπ p hD R j := biprod.lift_snd _ _

/-- First inclusion into the inverse of `khovanovComplexCharTwoIso` is `ι`. -/
@[reassoc (attr := simp)] theorem inl_khovanovComplexCharTwoIso_inv (h2 : (2 : R) = 0) (j : ℤ) :
    biprod.inl ≫ (D.khovanovComplexCharTwoIso p hD R h2 j).inv =
      D.reducedKhovanovComplexι p hD R j := biprod.inl_desc _ _

/-- Second inclusion into the inverse of `khovanovComplexCharTwoIso` is `ι ≫ ν`. -/
@[reassoc (attr := simp)] theorem inr_khovanovComplexCharTwoIso_inv (h2 : (2 : R) = 0) (j : ℤ) :
    biprod.inr ≫ (D.khovanovComplexCharTwoIso p hD R h2 j).inv =
      eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) ≫
        D.reducedKhovanovComplexι p hD R (j - 2) ≫
        D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega) := biprod.inr_desc _ _

/-- Convenience specialization of `khovanovComplexCharTwoIso` for `[CharP R 2]`. -/
abbrev khovanovComplexCharTwoIsoOfCharTwo [CharP R 2] (j : ℤ) :
    D.khovanovComplex hD R j ≅
      D.reducedKhovanovComplex p hD R (j + 1) ⊞ D.reducedKhovanovComplex p hD R (j - 1) :=
  D.khovanovComplexCharTwoIso p hD R (CharP.cast_eq_zero R 2) j

/-- Characteristic-two Khovanov cohomology biproduct decomposition (`2 = 0`). -/
def khovanovHomologyCharTwoIso (h2 : (2 : R) = 0) (i j : ℤ) :
    D.khovanovHomology hD R i j ≅
      D.reducedKhovanovHomology p hD R i (j + 1) ⊞ D.reducedKhovanovHomology p hD R i (j - 1) :=
  ((reducedKhovanovMkSplitting D p hD R h2 j).map
    (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i)).isoBinaryBiproduct

/-- First projection of `khovanovHomologyCharTwoIso` is `homologyMap (ν ≫ π)`. -/
@[reassoc (attr := simp)] theorem khovanovHomologyCharTwoIso_hom_fst (h2 : (2 : R) = 0) (i j : ℤ) :
    (D.khovanovHomologyCharTwoIso p hD R h2 i j).hom ≫ biprod.fst =
      homologyMap (D.khovanovComplexNu hD R h2 (j := j) (j' := j + 2) rfl ≫
        D.reducedKhovanovComplexπ p hD R (j + 2) ≫
        eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega))) i := biprod.lift_fst _ _

/-- Second projection of `khovanovHomologyCharTwoIso` is `reducedKhovanovHomologyπ`. -/
@[reassoc (attr := simp)] theorem khovanovHomologyCharTwoIso_hom_snd (h2 : (2 : R) = 0) (i j : ℤ) :
    (D.khovanovHomologyCharTwoIso p hD R h2 i j).hom ≫ biprod.snd =
      D.reducedKhovanovHomologyπ p hD R i j := biprod.lift_snd _ _

/-- First inclusion into the inverse of `khovanovHomologyCharTwoIso` is `reducedKhovanovHomologyι`.
-/
@[reassoc (attr := simp)] theorem inl_khovanovHomologyCharTwoIso_inv (h2 : (2 : R) = 0) (i j : ℤ) :
    biprod.inl ≫ (D.khovanovHomologyCharTwoIso p hD R h2 i j).inv =
      D.reducedKhovanovHomologyι p hD R i j := biprod.inl_desc _ _

/-- Second inclusion into the inverse of `khovanovHomologyCharTwoIso` is `homologyMap (ι ≫ ν)`. -/
@[reassoc (attr := simp)] theorem inr_khovanovHomologyCharTwoIso_inv (h2 : (2 : R) = 0) (i j : ℤ) :
    biprod.inr ≫ (D.khovanovHomologyCharTwoIso p hD R h2 i j).inv =
      homologyMap (eqToHom (congrArg (D.reducedKhovanovComplex p hD R) (by omega)) ≫
        D.reducedKhovanovComplexι p hD R (j - 2) ≫
        D.khovanovComplexNu hD R h2 (j := j - 2) (j' := j) (by omega)) i := biprod.inr_desc _ _

/-- Convenience specialization of `khovanovHomologyCharTwoIso` for `[CharP R 2]`. -/
abbrev khovanovHomologyCharTwoIsoOfCharTwo [CharP R 2] (i j : ℤ) :
    D.khovanovHomology hD R i j ≅
      D.reducedKhovanovHomology p hD R i (j + 1) ⊞ D.reducedKhovanovHomology p hD R i (j - 1) :=
  D.khovanovHomologyCharTwoIso p hD R (CharP.cast_eq_zero R 2) i j

/-- When `(2 : R) = 0`, the connecting homomorphism `reducedKhovanovHomologyδ` vanishes. -/
theorem reducedKhovanovHomologyδ_eq_zero_of_two_eq_zero (h2 : (2 : R) = 0) (i j : ℤ) :
    D.reducedKhovanovHomologyδ p hD R i j = 0 := by
  have hsec : homologyMap (reducedKhovanovMkSplitting D p hD R h2 j).s i ≫
      D.reducedKhovanovHomologyπ p hD R i j = 𝟙 _ := by
    rw [← homologyMap_comp, (reducedKhovanovMkSplitting D p hD R h2 j).s_g, homologyMap_id]
  rw [← Category.id_comp (D.reducedKhovanovHomologyδ p hD R i j), ← hsec,
    Category.assoc, D.reducedKhovanovHomologyπ_comp_δ, Limits.comp_zero]

/-- Specialization of `reducedKhovanovHomologyδ_eq_zero_of_two_eq_zero` to `[CharP R 2]`. -/
@[simp] theorem reducedKhovanovHomologyδ_eq_zero_of_charTwo [CharP R 2] (i j : ℤ) :
    D.reducedKhovanovHomologyδ p hD R i j = 0 :=
  D.reducedKhovanovHomologyδ_eq_zero_of_two_eq_zero p hD R (CharP.cast_eq_zero R 2) i j
end ShumakovitchSplitting
end TauCeti.OrientedPDCode
