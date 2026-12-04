module

public import PaperLib.NumberTheory.DiophantineApproximation.HilbertBezout

import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Projective Torus Stabilizers and the Moreau–Philippon Toric Zero Estimate

This module develops the projective torus action on $R[X_0, \dots, X_m]$, torus-relevant ideals,
the multiplicative stabilizer subgroup $H(P) \le (R^\times)^m$, the Dedekind character-rank bound
for stabilizers of torus-relevant homogeneous prime ideals over $\mathbb{C}$, and the
Moreau–Philippon projective Bézout zero estimate on $(\mathbb{C}^\times)^m$.

## Main declarations

- `MvPolynomial.torusTranslate`: projective torus automorphism $T_\gamma$ fixing $X_0$ and scaling
  $X_{i+1} \mapsto \gamma_i X_{i+1}$, with `torusTranslate_def`, `torusTranslate_X_zero`,
  `torusTranslate_X_succ`, `torusTranslate_one`, `torusTranslate_mul`, `torusTranslate_symm_eq`,
  `eval_torusTranslate`, `isHomogeneous_torusTranslate`, `isHomogeneous_map_torusTranslate`,
  `hilbertFunction_map_torusTranslate`, and `hasHilbertDimDeg_map_torusTranslate`.
- `MvPolynomial.IsTorusRelevant`: predicate $X_j \notin I$ for all $0 \le j \le m$, with
  `isTorusRelevant_def`, `isTorusRelevant_iff`, `isTorusRelevant_map_torusTranslate`, and
  witnesses `isTorusRelevant_bot_rat`, `not_isTorusRelevant_span_X_zero_rat`.
- `MvPolynomial.torusStabilizer`: stabilizer subgroup $H(I) = \{\gamma : T_\gamma(I) = I\}$, with
  `torusStabilizer_def`, `mem_torusStabilizer_iff`, `mem_torusStabilizer_iff_map_le`,
  `torusStabilizer_map_torusTranslate`, and witnesses `torusStabilizer_bot_eq_top`,
  `notMem_torusStabilizer_span_X_one_sub_X_zero`.
- `MvPolynomial.exists_linearIndependent_int_char_of_torusStabilizer`: Dedekind character-rank
  bound yielding $m - d$ $\mathbb{Q}$-linearly independent integer characters annihilating $H(P)$.
- `Complex.exists_linearIndependent_int_char_card_le_of_mvPolynomial_eval_exp_eq_zero`:
  Moreau–Philippon zero estimate on $(\mathbb{C}^\times)^m$, with non-vacuity witness
  `Complex.toric_zero_estimate_nonvacuous`.
-/

public section

open Filter Topology

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

/-! ### Part 1: Projective Torus Action, Torus-Relevant Ideals, and Stabilizer Subgroups -/

section TorusAction

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The projective torus automorphism $T_\gamma$ of $R[X_0, X_1, \dots, X_m]$ associated to
$\gamma \in (R^\times)^m$, fixing $X_0$ and sending $X_{i+1} \mapsto \gamma_i X_{i+1}$. -/
noncomputable def torusTranslate (γ : Fin m → Rˣ) :
    MvPolynomial (Fin (m + 1)) R ≃ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  AlgEquiv.ofAlgHom
    (aeval (Fin.cons (X 0) (fun i ↦ C (γ i).val * X i.succ)))
    (aeval (Fin.cons (X 0) (fun i ↦ C (γ i)⁻¹.val * X i.succ)))
    (MvPolynomial.algHom_ext fun j ↦
      Fin.cases (by simp) (fun i ↦ by simp [← mul_assoc, ← C_mul]) j)
    (MvPolynomial.algHom_ext fun j ↦
      Fin.cases (by simp) (fun i ↦ by simp [← mul_assoc, ← C_mul]) j)

/-- Unfolding formula for `MvPolynomial.torusTranslate` on polynomials. -/
theorem torusTranslate_def (γ : Fin m → Rˣ) (f : MvPolynomial (Fin (m + 1)) R) :
    torusTranslate γ f = aeval (Fin.cons (X 0) (fun i ↦ C (γ i).val * X i.succ)) f := by rfl

/-- `torusTranslate γ` fixes the homogenizing variable `X 0`. -/
@[simp, grind =]
theorem torusTranslate_X_zero (γ : Fin m → Rˣ) :
    torusTranslate γ (X (0 : Fin (m + 1))) = X 0 := by simp [torusTranslate_def]

/-- `torusTranslate γ` scales `X i.succ` by `γ i`. -/
@[simp, grind =]
theorem torusTranslate_X_succ (γ : Fin m → Rˣ) (i : Fin m) :
    torusTranslate γ (X i.succ) = C (γ i).val * X i.succ := by simp [torusTranslate_def]

/-- The inverse of `torusTranslate γ` is `torusTranslate γ⁻¹`. -/
@[simp, grind =]
theorem torusTranslate_symm_eq (γ : Fin m → Rˣ) :
    (torusTranslate γ).symm = torusTranslate γ⁻¹ :=
  AlgEquiv.ext fun f ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext fun j ↦
    Fin.cases (by simp [torusTranslate]) (fun i ↦ by simp [torusTranslate]) j :
      (torusTranslate γ).symm.toAlgHom = (torusTranslate γ⁻¹).toAlgHom) f

/-- The identity torus element acts trivially. -/
@[simp]
theorem torusTranslate_one : torusTranslate (1 : Fin m → Rˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun f ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext fun j ↦
    Fin.cases (by simp) (fun i ↦ by simp) j :
      (torusTranslate (1 : Fin m → Rˣ)).toAlgHom = AlgEquiv.refl.toAlgHom) f

/-- Composition of projective torus automorphisms corresponds to multiplication in `(Rˣ)^m`. -/
theorem torusTranslate_mul (γ δ : Fin m → Rˣ) (f : MvPolynomial (Fin (m + 1)) R) :
    torusTranslate (γ * δ) f = torusTranslate γ (torusTranslate δ f) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun j ↦ Fin.cases (by simp) (fun i ↦ by
    change torusTranslate (γ * δ) (X i.succ) = torusTranslate γ (torusTranslate δ (X i.succ))
    simp only [torusTranslate_X_succ, Pi.mul_apply, Units.val_mul, map_mul]
    rw [show torusTranslate γ (C (δ i).val) = C (δ i).val from by simp [torusTranslate_def]]
    ring) j : (torusTranslate (γ * δ)).toAlgHom =
      (torusTranslate γ).toAlgHom.comp (torusTranslate δ).toAlgHom) f

/-- Evaluation of `torusTranslate γ f` at `x` scales the coordinates `x i.succ` by `γ i`. -/
theorem eval_torusTranslate (γ : Fin m → Rˣ) (x : Fin (m + 1) → R)
    (f : MvPolynomial (Fin (m + 1)) R) :
    eval x (torusTranslate γ f) = eval (Fin.cons (x 0) (fun i ↦ (γ i).val * x i.succ)) f :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp [torusTranslate_def])
    (fun j ↦ Fin.cases (by simp) (fun i ↦ by simp) j) :
      (eval x).comp (torusTranslate γ).toRingHom = _) f

private lemma map_torusTranslate_one (I : Ideal (MvPolynomial (Fin (m + 1)) R)) :
    I.map (torusTranslate (1 : Fin m → Rˣ)).toRingHom = I := by
  rw [torusTranslate_one]; exact Ideal.map_id I

private lemma map_torusTranslate_map (γ δ : Fin m → Rˣ)
    (I : Ideal (MvPolynomial (Fin (m + 1)) R)) :
    (I.map (torusTranslate δ).toRingHom).map (torusTranslate γ).toRingHom =
      I.map (torusTranslate (γ * δ)).toRingHom := by
  rw [Ideal.map_map]; congr 1
  exact MvPolynomial.ringHom_ext (fun r ↦ by simp [torusTranslate_def])
    (fun j ↦ (torusTranslate_mul γ δ (X j)).symm)

private lemma mem_map_torusTranslate_iff (γ : Fin m → Rˣ)
    (I : Ideal (MvPolynomial (Fin (m + 1)) R)) (g : MvPolynomial (Fin (m + 1)) R) :
    g ∈ I.map (torusTranslate γ).toRingHom ↔ torusTranslate γ⁻¹ g ∈ I :=
  ⟨fun hg ↦ by
    have h := Ideal.mem_map_of_mem (torusTranslate γ⁻¹).toRingHom hg
    rwa [map_torusTranslate_map, inv_mul_cancel, map_torusTranslate_one] at h,
   fun hg ↦ by
    have hEq : torusTranslate γ (torusTranslate γ⁻¹ g) = g := by
      rw [← torusTranslate_mul, mul_inv_cancel, torusTranslate_one]; rfl
    exact hEq ▸ Ideal.mem_map_of_mem (torusTranslate γ).toRingHom hg⟩

private lemma coeff_torusTranslate (γ : Fin m → Rˣ) (f : MvPolynomial (Fin (m + 1)) R)
    (s : Fin (m + 1) →₀ ℕ) :
    (torusTranslate γ f).coeff s = (∏ i : Fin m, (γ i).val ^ (s i.succ)) * f.coeff s := by
  induction f using MvPolynomial.induction_on' with
  | monomial u r =>
    have hmon : torusTranslate γ (monomial u r) =
        monomial u ((∏ i : Fin m, (γ i).val ^ (u i.succ)) * r) := by
      rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
        show torusTranslate γ (C r) = C r from by simp [torusTranslate_def],
        Fin.prod_univ_succ, map_pow, torusTranslate_X_zero]
      simp_rw [map_pow, torusTranslate_X_succ, mul_pow, ← map_pow, Finset.prod_mul_distrib,
        ← map_prod]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ, map_mul]; ring
    rw [hmon, coeff_monomial, coeff_monomial]; split_ifs with h <;> simp [h]
  | add p q hp hq => simp [map_add, hp, hq, mul_add]

/-- `torusTranslate γ` preserves polynomial homogeneity of every degree `d`. -/
@[simp]
theorem isHomogeneous_torusTranslate (γ : Fin m → Rˣ) {d : ℕ}
    (f : MvPolynomial (Fin (m + 1)) R) :
    (torusTranslate γ f).IsHomogeneous d ↔ f.IsHomogeneous d :=
  have hfwd : ∀ (δ : Fin m → Rˣ) {g : MvPolynomial (Fin (m + 1)) R},
      g.IsHomogeneous d → (torusTranslate δ g).IsHomogeneous d := fun δ _ hg s hs ↦
    hg (by rw [coeff_torusTranslate] at hs; exact right_ne_zero_of_mul hs)
  ⟨fun h ↦ by simpa [← torusTranslate_symm_eq] using hfwd γ⁻¹ h, hfwd γ⟩

private lemma decompose_torusTranslate (γ : Fin m → Rˣ)
    (f : MvPolynomial (Fin (m + 1)) R) (t : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin (m + 1)) R) (torusTranslate γ f) t :
      MvPolynomial (Fin (m + 1)) R) =
      torusTranslate γ (DirectSum.decompose (homogeneousSubmodule (Fin (m + 1)) R) f t :
        MvPolynomial (Fin (m + 1)) R) := by
  rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply,
    MvPolynomial.decomposition.decompose'_apply]
  ext s; simp only [coeff_homogeneousComponent, coeff_torusTranslate]; split_ifs <;> simp

/-- Ideal pushforward along `torusTranslate γ` preserves ideal homogeneity. -/
theorem isHomogeneous_map_torusTranslate (γ : Fin m → Rˣ)
    (I : Ideal (MvPolynomial (Fin (m + 1)) R)) :
    (I.map (torusTranslate γ).toRingHom).IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) R) ↔
      I.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) R) := by
  have hfwd : ∀ (δ : Fin m → Rˣ) (J : Ideal (MvPolynomial (Fin (m + 1)) R)),
      J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) R) →
      (J.map (torusTranslate δ).toRingHom).IsHomogeneous
        (homogeneousSubmodule (Fin (m + 1)) R) := fun δ J hJ t g hg ↦ by
    rw [mem_map_torusTranslate_iff] at hg ⊢
    rw [← decompose_torusTranslate δ⁻¹ g t]; exact hJ t hg
  refine ⟨fun h ↦ ?_, hfwd γ I⟩
  have h' := hfwd γ⁻¹ _ h
  rwa [map_torusTranslate_map, inv_mul_cancel, map_torusTranslate_one] at h'

/-- An ideal $I \subseteq R[X_0, \dots, X_m]$ is torus-relevant if it contains no coordinate
indeterminate $X_j$ ($0 \le j \le m$). -/
def IsTorusRelevant (I : Ideal (MvPolynomial (Fin (m + 1)) R)) : Prop :=
  ∀ j : Fin (m + 1), X j ∉ I

/-- Unfolding equation for `MvPolynomial.IsTorusRelevant`. -/
theorem isTorusRelevant_def (I : Ideal (MvPolynomial (Fin (m + 1)) R)) :
    IsTorusRelevant I = (∀ j : Fin (m + 1), X j ∉ I) := by rfl

/-- Characterization of `MvPolynomial.IsTorusRelevant`. -/
@[simp, grind =]
theorem isTorusRelevant_iff (I : Ideal (MvPolynomial (Fin (m + 1)) R)) :
    IsTorusRelevant I ↔ ∀ j : Fin (m + 1), X j ∉ I := Iff.rfl

/-- Pushforward along `torusTranslate γ` preserves torus-relevance. -/
theorem isTorusRelevant_map_torusTranslate (γ : Fin m → Rˣ)
    (I : Ideal (MvPolynomial (Fin (m + 1)) R)) :
    IsTorusRelevant (I.map (torusTranslate γ).toRingHom) ↔ IsTorusRelevant I := by
  simp only [isTorusRelevant_iff, mem_map_torusTranslate_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · cases j using Fin.cases with
    | zero => exact h 0 (by simpa using hj)
    | succ i => exact h i.succ (by rw [torusTranslate_X_succ]; exact I.mul_mem_left _ hj)
  · cases j using Fin.cases with
    | zero => exact h 0 (by simpa using hj)
    | succ i =>
      rw [torusTranslate_X_succ] at hj
      exact h i.succ (by simpa [← mul_assoc, ← map_mul] using I.mul_mem_left (C (γ i).val) hj)

/-- The multiplicative stabilizer subgroup $H(I) = \{\gamma \in (R^\times)^m : T_\gamma(I) = I\}$
of an ideal $I \subseteq R[X_0, \dots, X_m]$. -/
def torusStabilizer (I : Ideal (MvPolynomial (Fin (m + 1)) R)) : Subgroup (Fin m → Rˣ) where
  carrier := {γ : Fin m → Rˣ | I.map (torusTranslate γ).toRingHom = I}
  one_mem' := map_torusTranslate_one I
  mul_mem' {γ δ} hγ hδ := by
    change I.map (torusTranslate (γ * δ)).toRingHom = I; rw [← map_torusTranslate_map, hδ, hγ]
  inv_mem' {γ} hγ := by
    change I.map (torusTranslate γ⁻¹).toRingHom = I
    have h := congrArg (fun J : Ideal _ ↦ J.map (torusTranslate γ⁻¹).toRingHom) hγ
    rw [map_torusTranslate_map, inv_mul_cancel, map_torusTranslate_one] at h; exact h.symm

/-- Unfolding equation for membership in `MvPolynomial.torusStabilizer`. -/
theorem torusStabilizer_def (I : Ideal (MvPolynomial (Fin (m + 1)) R)) :
    (torusStabilizer I : Set (Fin m → Rˣ)) =
      {γ : Fin m → Rˣ | I.map (torusTranslate γ).toRingHom = I} := by rfl

/-- Membership characterization for `MvPolynomial.torusStabilizer`. -/
@[simp, grind =]
theorem mem_torusStabilizer_iff (I : Ideal (MvPolynomial (Fin (m + 1)) R)) (γ : Fin m → Rˣ) :
    γ ∈ torusStabilizer I ↔ I.map (torusTranslate γ).toRingHom = I := Iff.rfl

/-- Translating an ideal by any torus element preserves its stabilizer subgroup. -/
theorem torusStabilizer_map_torusTranslate (γ : Fin m → Rˣ)
    (I : Ideal (MvPolynomial (Fin (m + 1)) R)) :
    torusStabilizer (I.map (torusTranslate γ).toRingHom) = torusStabilizer I := by
  ext δ
  rw [mem_torusStabilizer_iff, mem_torusStabilizer_iff, map_torusTranslate_map, mul_comm δ γ,
    ← map_torusTranslate_map]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (fun J : Ideal _ ↦ J.map (torusTranslate γ⁻¹).toRingHom) h
  rwa [map_torusTranslate_map, map_torusTranslate_map, map_torusTranslate_map,
    inv_mul_cancel, one_mul, map_torusTranslate_one] at h'

end TorusAction

section TorusFieldAction

variable {m : ℕ} {K : Type*} [Field K]

private noncomputable def torusTranslateHomogEquiv (γ : Fin m → Kˣ) (t : ℕ) :
    homogeneousSubmodule (Fin (m + 1)) K t ≃ₗ[K] homogeneousSubmodule (Fin (m + 1)) K t where
  toFun f := ⟨torusTranslate γ f.1, (mem_homogeneousSubmodule t _).mpr
    ((isHomogeneous_torusTranslate γ f.1).mpr ((mem_homogeneousSubmodule t _).mp f.2))⟩
  invFun f := ⟨torusTranslate γ⁻¹ f.1, (mem_homogeneousSubmodule t _).mpr
    ((isHomogeneous_torusTranslate γ⁻¹ f.1).mpr ((mem_homogeneousSubmodule t _).mp f.2))⟩
  map_add' f g := Subtype.ext (map_add (torusTranslate γ) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (torusTranslate γ) c f.1)
  left_inv f := Subtype.ext (by simp [← torusTranslate_symm_eq])
  right_inv f := Subtype.ext (by simp [← torusTranslate_symm_eq])

/-- Pushforward along `torusTranslate γ` preserves the Hilbert function over any field `K`. -/
theorem hilbertFunction_map_torusTranslate (γ : Fin m → Kˣ)
    (I : Ideal (MvPolynomial (Fin (m + 1)) K)) (t : ℕ) :
    hilbertFunction (I.map (torusTranslate γ).toRingHom) t = hilbertFunction I t := by
  let I' := I.map (torusTranslate γ).toRingHom; let e := torusTranslateHomogEquiv γ t
  have hmap : Submodule.map e.toLinearMap (idealHomogeneousSubmodule I t) =
      idealHomogeneousSubmodule I' t := by
    ext ⟨g, hg⟩
    simp only [Submodule.mem_map, mem_idealHomogeneousSubmodule_iff, LinearEquiv.coe_coe,
      I', mem_map_torusTranslate_iff]
    refine ⟨fun ⟨f, hfI, hfeq⟩ ↦ ?_,
      fun hgI ↦ ⟨e.symm ⟨g, hg⟩, hgI, e.apply_symm_apply _⟩⟩
    have h1 : torusTranslate γ⁻¹ g = f.1 := by
      simpa [e, torusTranslateHomogEquiv, ← torusTranslate_symm_eq] using
        (congrArg (fun x : homogeneousSubmodule (Fin (m + 1)) K t ↦
          torusTranslate γ⁻¹ x.1) hfeq).symm
    exact h1 ▸ hfI
  rw [hilbertFunction_def, hilbertFunction_def]
  exact (Submodule.Quotient.equiv (idealHomogeneousSubmodule I t) (idealHomogeneousSubmodule I' t)
    e hmap).finrank_eq.symm

/-- Pushforward along `torusTranslate γ` preserves `HasHilbertDimDeg` over any field `K`. -/
theorem hasHilbertDimDeg_map_torusTranslate (γ : Fin m → Kˣ)
    (I : Ideal (MvPolynomial (Fin (m + 1)) K)) (d deg : ℕ) :
    HasHilbertDimDeg (I.map (torusTranslate γ).toRingHom) d deg ↔ HasHilbertDimDeg I d deg := by
  simp only [hasHilbertDimDeg_iff, hilbertFunction_map_torusTranslate]

/-- For a homogeneous ideal `I` over a field `K`, containment `T_γ(I) ≤ I` is equivalent to
equality `γ ∈ torusStabilizer I`. -/
theorem mem_torusStabilizer_iff_map_le {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) K)) (γ : Fin m → Kˣ) :
    γ ∈ torusStabilizer I ↔ I.map (torusTranslate γ).toRingHom ≤ I := by
  classical
  let I' := I.map (torusTranslate γ).toRingHom
  refine ⟨fun h ↦ le_of_eq h, fun hle ↦ le_antisymm hle fun f hf ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin (m + 1)) K) f]
  refine Ideal.sum_mem _ fun t _ ↦ ?_
  have hsub_le : idealHomogeneousSubmodule I' t ≤ idealHomogeneousSubmodule I t := fun g hg ↦
    (mem_idealHomogeneousSubmodule_iff I t g).mpr
      (hle ((mem_idealHomogeneousSubmodule_iff I' t g).mp hg))
  have hfin_eq : Module.finrank K (idealHomogeneousSubmodule I' t) =
      Module.finrank K (idealHomogeneousSubmodule I t) := by
    have h1 := Submodule.finrank_quotient_add_finrank (idealHomogeneousSubmodule I' t)
    have h2 := Submodule.finrank_quotient_add_finrank (idealHomogeneousSubmodule I t)
    have hq : Module.finrank K (GradedQuotient I' t) = Module.finrank K (GradedQuotient I t) := by
      simpa only [hilbertFunction_def] using hilbertFunction_map_torusTranslate γ I t
    change Module.finrank K (GradedQuotient I' t) + _ = _ at h1
    change Module.finrank K (GradedQuotient I t) + _ = _ at h2; omega
  have hmemI : DirectSum.decompose (homogeneousSubmodule (Fin (m + 1)) K) f t ∈
      idealHomogeneousSubmodule I t := (mem_idealHomogeneousSubmodule_iff I t _).mpr (hI t hf)
  rwa [← Submodule.eq_of_le_of_finrank_eq hsub_le hfin_eq,
    mem_idealHomogeneousSubmodule_iff] at hmemI

end TorusFieldAction

section Witnesses

/-- Positive witness on `ℚ[X₀, X₁]`: the zero ideal is torus-relevant. -/
theorem isTorusRelevant_bot_rat : IsTorusRelevant (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) :=
  fun j h ↦ X_ne_zero j (Ideal.mem_bot.mp h)

/-- Negative witness on `ℚ[X₀, X₁]`: the ideal `(X₀)` is not torus-relevant. -/
theorem not_isTorusRelevant_span_X_zero_rat :
    ¬ IsTorusRelevant (Ideal.span {X (0 : Fin 2)} : Ideal (MvPolynomial (Fin 2) ℚ)) :=
  fun h ↦ h 0 (Ideal.subset_span (Set.mem_singleton _))

/-- Positive witness on `ℚ[X₀, X₁]`: the stabilizer of `⊥` is `(ℚˣ)^1`. -/
theorem torusStabilizer_bot_eq_top :
    torusStabilizer (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) = ⊤ := by ext γ; simp

/-- Negative witness on `ℚ[X₀, X₁]`: scaling by `2` does not stabilize `(X₁ - X₀)`. -/
theorem notMem_torusStabilizer_span_X_one_sub_X_zero :
    (fun _ : Fin 1 ↦ Units.mk0 (2 : ℚ) (by norm_num)) ∉
      torusStabilizer (Ideal.span {X (1 : Fin 2) - X 0} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
  intro hmem; let γ : Fin 1 → ℚˣ := fun _ ↦ Units.mk0 (2 : ℚ) (by norm_num)
  have h1 : torusTranslate γ (X (0 : Fin 1).succ - X 0) ∈
      (Ideal.span {X (1 : Fin 2) - X 0} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
    rw [← hmem]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ))) hq
  rw [map_sub, torusTranslate_X_succ, torusTranslate_X_zero] at hev
  simp only [map_sub, map_mul, eval_C, eval_X, γ, Units.val_mk0, sub_self, zero_mul] at hev
  norm_num at hev

end Witnesses

/-! ### Part 2: Dedekind Character-Rank Bound for Toric Stabilizers -/

section StabilizerCharacters

private lemma exists_torus_zero_of_isTorusRelevant {m : ℕ}
    {P : Ideal (MvPolynomial (Fin (m + 1)) ℂ)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) ℂ))
    (hPPrime : P.IsPrime) (hPRel : IsTorusRelevant P) :
    ∃ x : Fin m → ℂˣ, Fin.cons (1 : ℂ) (fun i ↦ (x i : ℂ)) ∈ zeroLocus ℂ P := by
  classical
  have hprod : (∏ j : Fin (m + 1), (X j : MvPolynomial (Fin (m + 1)) ℂ)) ∉ P := fun h ↦ by
    rcases hPPrime.prod_mem_iff.mp h with ⟨j, -, hj⟩; exact hPRel j hj
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
    mem_vanishingIdeal_iff] at hprod
  push Not at hprod; rcases hprod with ⟨z, hzP, hzprod⟩; rw [map_prod] at hzprod
  have hz_ne : ∀ j : Fin (m + 1), z j ≠ 0 := fun j hj ↦
    hzprod (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]))
  let x : Fin m → ℂˣ := fun i ↦
    Units.mk0 ((z 0)⁻¹ * z i.succ) (mul_ne_zero (inv_ne_zero (hz_ne 0)) (hz_ne i.succ))
  refine ⟨x, fun f hfP ↦ ?_⟩
  have hcons : Fin.cons (1 : ℂ) (fun i ↦ (x i : ℂ)) = (z 0)⁻¹ • z := by
    ext j; exact Fin.cases (by simp [hz_ne 0]) (fun i ↦ by simp [x]) j
  change eval (Fin.cons (1 : ℂ) (fun i ↦ (x i : ℂ))) f = 0
  rw [hcons, ← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin (m + 1)) ℂ) f,
    map_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hht := (mem_homogeneousSubmodule t _).mp (Subtype.prop
    (DirectSum.decompose (homogeneousSubmodule (Fin (m + 1)) ℂ) f t))
  have htz : eval z (DirectSum.decompose (homogeneousSubmodule (Fin (m + 1)) ℂ) f t :
      MvPolynomial (Fin (m + 1)) ℂ) = 0 := hzP _ (hPHom t hfP)
  have hsc : ∀ {g : MvPolynomial (Fin (m + 1)) ℂ}, g.IsHomogeneous t →
      eval ((z 0)⁻¹ • z) g = (z 0)⁻¹ ^ t * eval z g := fun {g} hg ↦ by
    rw [g.as_sum, map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg : ∑ j : Fin (m + 1), s j = t := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hg (mem_support_iff.mp hs)
    rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp)]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]; ring
  rw [hsc hht, htz, mul_zero]

private lemma exists_fin_embedding_of_lt_finrank {m d : ℕ}
    (Λ : Submodule ℚ (Fin m → ℚ)) (hlt : Module.finrank ℚ Λ < m - d) :
    ∃ ι : Fin (d + 1) ↪ Fin m,
      LinearIndependent ℚ (fun r : Fin (d + 1) ↦ Λ.mkQ (Pi.single (ι r) (1 : ℚ))) := by
  classical
  let v : Fin m → (Fin m → ℚ) ⧸ Λ := fun i ↦ Λ.mkQ (Pi.single i (1 : ℚ))
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨w, rfl⟩ := Λ.mkQ_surjective x
    have hw : w = ∑ i : Fin m, w i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]; exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℚ v
  have : Finite κ := Finite.of_injective a ha_inj; let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Module.finrank ℚ ((Fin m → ℚ) ⧸ Λ) :=
    (Module.finrank_eq_card_basis (Module.Basis.mk ha_li (by rw [ha_span, hspan]))).symm
  have hsum := Submodule.finrank_quotient_add_finrank Λ; rw [Module.finrank_fin_fun ℚ] at hsum
  let emb : Fin (d + 1) ↪ κ := (Fin.castLEEmb (by omega : d + 1 ≤ Fintype.card κ)).trans
    (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨emb.trans ⟨a, ha_inj⟩, ha_li.comp emb emb.injective⟩

private lemma hilbertFunction_lower_bound_of_indep_coords {m d : ℕ}
    {P' : Ideal (MvPolynomial (Fin (m + 1)) ℂ)}
    (hvan : ∀ f ∈ P', ∀ γ ∈ torusStabilizer P',
      eval (Fin.cons (1 : ℂ) (fun i ↦ (γ i : ℂ))) f = 0)
    (ι : Fin (d + 1) ↪ Fin m)
    (hinj : ∀ α β : Fin (d + 1) → ℕ,
      (∀ γ ∈ torusStabilizer P',
        ∏ r : Fin (d + 1), (γ (ι r)) ^ (α r) = ∏ r : Fin (d + 1), (γ (ι r)) ^ (β r)) →
      α = β)
    (t : ℕ) : (t / (d + 1) + 1) ^ (d + 1) ≤ hilbertFunction P' t := by
  classical
  set q := t / (d + 1); let H := torusStabilizer P'; let E := Fin (d + 1) → Fin (q + 1)
  have hsum_le : ∀ e : E, (∑ r : Fin (d + 1), (e r : ℕ)) ≤ t := fun e ↦
    (Finset.sum_le_sum fun r _ ↦ Nat.lt_succ_iff.mp (e r).isLt).trans
      (by simpa using Nat.mul_div_le t (d + 1))
  let mon : E → homogeneousSubmodule (Fin (m + 1)) ℂ t := fun e ↦
    ⟨X (0 : Fin (m + 1)) ^ (t - ∑ r : Fin (d + 1), (e r : ℕ)) *
        ∏ r : Fin (d + 1), X (ι r).succ ^ (e r : ℕ), by
      rw [mem_homogeneousSubmodule]
      have h1 := isHomogeneous_X_pow (R := ℂ) (0 : Fin (m + 1))
        (t - ∑ r : Fin (d + 1), (e r : ℕ))
      have h2 : (∏ r : Fin (d + 1), (X (ι r).succ ^ (e r : ℕ) :
          MvPolynomial (Fin (m + 1)) ℂ)).IsHomogeneous (∑ r : Fin (d + 1), (e r : ℕ)) :=
        IsHomogeneous.prod _ _ _ fun r _ ↦ isHomogeneous_X_pow (ι r).succ (e r : ℕ)
      have hmul := h1.mul h2; rwa [Nat.sub_add_cancel (hsum_le e)] at hmul⟩
  let χ : E → (H →* ℂ) := fun e ↦
    { toFun := fun γ ↦ ∏ r : Fin (d + 1), ((γ.1 (ι r) : ℂ) ^ (e r : ℕ))
      map_one' := by simp
      map_mul' := fun γ₁ γ₂ ↦ by simp [mul_pow, Finset.prod_mul_distrib] }
  have hχ_inj : Function.Injective χ := fun e₁ e₂ heq ↦ by
    have hval := hinj (fun r ↦ (e₁ r : ℕ)) (fun r ↦ (e₂ r : ℕ)) fun γ hγ ↦
      Units.ext <| by
        simpa [χ, map_prod (Units.coeHom ℂ), map_pow (Units.coeHom ℂ)] using
          DFunLike.congr_fun heq ⟨γ, hγ⟩
    ext r; exact congrFun hval r
  have hmon_li : LinearIndependent ℂ (fun e : E ↦ mkGradedQuotient P' t (mon e)) :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hmem : (∑ e : E, c e • (mon e).1) ∈ P' := by
        have h0 : mkGradedQuotient P' t (∑ e : E, c e • mon e) = 0 := by
          simpa [map_sum, map_smul] using hc
        rw [mkGradedQuotient_eq_zero_iff] at h0; simpa [Submodule.coe_sum] using h0
      refine Fintype.linearIndependent_iff.mp
        ((linearIndependent_monoidHom H ℂ).comp χ hχ_inj) c ?_
      ext ⟨γ, hγ⟩; have hev := hvan _ hmem γ hγ
      simp only [map_sum, smul_eq_C_mul, map_mul, eval_C] at hev
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, χ, eval_pow, eval_X] using hev
  rw [hilbertFunction_def]
  simpa [E, Fintype.card_fun, Fintype.card_fin, q] using hmon_li.fintype_card_le_finrank

private lemma not_forall_div_pow_le_hilbertFunction {m d deg : ℕ}
    {P' : Ideal (MvPolynomial (Fin (m + 1)) ℂ)} (hP' : HasHilbertDimDeg P' d deg)
    (hlow : ∀ t : ℕ, (t / (d + 1) + 1) ^ (d + 1) ≤ hilbertFunction P' t) : False := by
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp
    (hP'.tendsto.eventually (gt_mem_nhds (by linarith : (deg : ℝ) < (deg : ℝ) + 1)))
  set C : ℝ := ((deg : ℝ) + 1) * ((d + 1 : ℝ) ^ (d + 1)) / (d.factorial : ℝ)
  set t : ℕ := max (max t₁ 1) (Nat.ceil C + 1)
  have ht_pos : (0 : ℝ) < (t : ℝ) :=
    Nat.cast_pos.mpr (le_trans (le_max_right t₁ 1) (le_max_left _ _))
  have hC_mul :
      ((deg : ℝ) + 1) * ((d + 1 : ℝ) ^ (d + 1)) < (t : ℝ) * (d.factorial : ℝ) :=
    (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp (lt_of_le_of_lt (Nat.le_ceil C)
      (by exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right (max t₁ 1) _))))
  have hpow_le : ((t : ℝ) / (d + 1 : ℝ)) ^ (d + 1) ≤ (hilbertFunction P' t : ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ (by positivity)).mpr
        (show (t : ℝ) ≤ ((t / (d + 1) + 1 : ℕ) : ℝ) * (d + 1) by
          exact_mod_cast (mul_comm (d + 1) _ ▸ (Nat.lt_mul_div_succ t (Nat.succ_pos d)).le)))
      (d + 1)).trans (by exact_mod_cast hlow t)
  have h1 : ((deg : ℝ) + 1) * (t : ℝ) ^ d * (d + 1 : ℝ) ^ (d + 1) <
      (hilbertFunction P' t : ℝ) * (d.factorial : ℝ) * (d + 1 : ℝ) ^ (d + 1) := by
    calc ((deg : ℝ) + 1) * (t : ℝ) ^ d * (d + 1 : ℝ) ^ (d + 1)
        = ((deg : ℝ) + 1) * ((d + 1 : ℝ) ^ (d + 1)) * (t : ℝ) ^ d := by ring
      _ < (t : ℝ) * (d.factorial : ℝ) * (t : ℝ) ^ d :=
          mul_lt_mul_of_pos_right hC_mul (by positivity)
      _ = ((t : ℝ) / (d + 1 : ℝ)) ^ (d + 1) * (d + 1 : ℝ) ^ (d + 1) *
            (d.factorial : ℝ) := by
          rw [div_pow, div_mul_cancel₀ _ (by positivity), pow_succ]; ring
      _ ≤ (hilbertFunction P' t : ℝ) * (d + 1 : ℝ) ^ (d + 1) * (d.factorial : ℝ) := by
          gcongr
      _ = (hilbertFunction P' t : ℝ) * (d.factorial : ℝ) * (d + 1 : ℝ) ^ (d + 1) := by ring
  have hstep := (lt_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ d)).mpr
    (lt_of_mul_lt_mul_right h1 (by positivity))
  linarith [ht₁ t (le_trans (le_max_left t₁ 1) (le_max_left _ _))]

/-- **Dedekind character-rank bound for toric stabilizers**: if $P \subseteq \mathbb{C}[X_0, \dots,
X_m]$ is a torus-relevant homogeneous prime ideal with asymptotic Hilbert dimension $d$ and
projective degree $\mathrm{deg} \ge 1$, then there exist $m - d$ $\mathbb{Q}$-linearly independent
integer character vectors $a^{(1)}, \dots, a^{(m - d)} \in \mathbb{Z}^m$ annihilating the
stabilizer subgroup $H(P)$. -/
theorem exists_linearIndependent_int_char_of_torusStabilizer {m d deg : ℕ}
    {P : Ideal (MvPolynomial (Fin (m + 1)) ℂ)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) ℂ))
    (hPPrime : P.IsPrime) (hPRel : IsTorusRelevant P) (hPDim : HasHilbertDimDeg P d deg) :
    ∃ a : Fin (m - d) → Fin m → ℤ,
      LinearIndependent ℚ (fun (s : Fin (m - d)) (i : Fin m) ↦ (a s i : ℚ)) ∧
      ∀ γ ∈ torusStabilizer P, ∀ s : Fin (m - d),
        ∏ i : Fin m, (γ i) ^ (a s i) = 1 := by
  classical
  obtain ⟨xStar, hxStar⟩ := exists_torus_zero_of_isTorusRelevant hPHom hPPrime hPRel
  let P' := P.map (torusTranslate xStar).toRingHom
  have hP'_dim := (hasHilbertDimDeg_map_torusTranslate xStar P d deg).mpr hPDim
  have hP'_stab := torusStabilizer_map_torusTranslate xStar P
  have hP'_van : ∀ f ∈ P', ∀ γ ∈ torusStabilizer P',
      eval (Fin.cons (1 : ℂ) (fun i ↦ (γ i : ℂ))) f = 0 := fun f hfP' γ hγ ↦ by
    have hgP := (mem_map_torusTranslate_iff xStar P _).mp
      ((mem_torusStabilizer_iff P' γ).mp hγ ▸ Ideal.mem_map_of_mem _ hfP')
    have hEq : torusTranslate xStar (torusTranslate xStar⁻¹ (torusTranslate γ f)) =
        torusTranslate γ f := by
      rw [← torusTranslate_mul, mul_inv_cancel, torusTranslate_one]; rfl
    have h1 := eval_torusTranslate xStar (Fin.cons 1 fun _ ↦ (1 : ℂ))
      (torusTranslate xStar⁻¹ (torusTranslate γ f))
    have h2 := eval_torusTranslate γ (Fin.cons 1 fun _ ↦ (1 : ℂ)) f
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one] at h1 h2
    rw [← h2, ← hEq, h1]; exact hxStar _ hgP
  let S_int : Set (Fin m → ℤ) :=
    {c : Fin m → ℤ | ∀ γ ∈ torusStabilizer P, ∏ i : Fin m, (γ i) ^ (c i) = 1}
  let intToRat : (Fin m → ℤ) → (Fin m → ℚ) := fun c i ↦ (c i : ℚ)
  let Λ : Submodule ℚ (Fin m → ℚ) := Submodule.span ℚ (intToRat '' S_int)
  have hrank : m - d ≤ Module.finrank ℚ Λ := by
    by_contra hlt; push Not at hlt
    obtain ⟨ι, hι_li⟩ := exists_fin_embedding_of_lt_finrank Λ hlt
    refine not_forall_div_pow_le_hilbertFunction hP'_dim
      (hilbertFunction_lower_bound_of_indep_coords hP'_van ι fun α β heq ↦ ?_)
    let c : Fin m → ℤ :=
      ∑ r : Fin (d + 1), ((α r : ℤ) - (β r : ℤ)) • Pi.single (ι r) (1 : ℤ)
    have hc_mem : c ∈ S_int := fun γ hγ ↦ by
      rw [← hP'_stab] at hγ
      have hprod : ∏ i : Fin m, (γ i) ^ (c i) =
          ∏ r : Fin (d + 1), (γ (ι r)) ^ ((α r : ℤ) - (β r : ℤ)) := by
        have hci : ∀ i : Fin m, (γ i) ^ (c i) = ∏ r : Fin (d + 1),
            (γ i) ^ (if i = ι r then (α r : ℤ) - (β r : ℤ) else 0) := fun i ↦ by
          have hz : ∀ (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → ℤ),
              ∏ r ∈ s, (γ i) ^ f r = (γ i) ^ ∑ r ∈ s, f r := fun s f ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
          rw [hz]; congr 1
          simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
        simp_rw [hci]; rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Finset.prod_eq_single (ι r) (fun i _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      rw [hprod]; simp_rw [zpow_sub, zpow_natCast]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, heq γ hγ, mul_inv_cancel]
    have hc_rat : intToRat c =
        ∑ r : Fin (d + 1), ((α r : ℚ) - (β r : ℚ)) • Pi.single (ι r) (1 : ℚ) := by
      ext i; simp only [intToRat, c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
    have hmk0 : Λ.mkQ (intToRat c) = 0 :=
      (Submodule.Quotient.mk_eq_zero Λ).mpr (Submodule.subset_span ⟨c, hc_mem, rfl⟩)
    rw [hc_rat, map_sum] at hmk0
    have hcoeff := Fintype.linearIndependent_iff.mp hι_li _ (by simpa [map_smul] using hmk0)
    ext r; exact_mod_cast sub_eq_zero.mp (hcoeff r)
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent ℚ (intToRat '' S_int)
  have : Finite B := hB_li.finite; let : Fintype B := Fintype.ofFinite B
  have hB_card : m - d ≤ Fintype.card B := by
    have h := finrank_span_set_eq_card (R := ℚ) (s := B) hB_li
    rw [hB_span, Set.toFinset_card] at h; exact h ▸ hrank
  let emb : Fin (m - d) ↪ B :=
    (Fin.castLEEmb hB_card).trans (Fintype.equivFin B).symm.toEmbedding
  choose a ha_mem ha_eq using fun s : Fin (m - d) ↦ hB_sub (emb s).2
  refine ⟨a, ?_, fun γ hγ s ↦ ha_mem s γ hγ⟩
  have hfun : (fun (s : Fin (m - d)) (i : Fin m) ↦ (a s i : ℚ)) =
      ((↑) : B → Fin m → ℚ) ∘ emb := by ext s i; exact congrFun (ha_eq s) i
  rw [hfun]; exact hB_li.comp emb emb.injective

end StabilizerCharacters

/-! ### Part 3: Homogenization and Krull-Dimension Equality Helpers -/

section ToricBezoutHelpers

private noncomputable def homogenizeFin {m : ℕ} (D : ℕ) (F₀ : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin (m + 1)) ℂ :=
  ∑ s ∈ F₀.support,
    monomial (Finsupp.single (0 : Fin (m + 1)) (D - s.sum fun _ e ↦ e) + s.mapDomain Fin.succ)
      (F₀.coeff s)

private lemma isHomogeneous_homogenizeFin {m D : ℕ} {F₀ : MvPolynomial (Fin m) ℂ}
    (hdeg : F₀.totalDegree ≤ D) : (homogenizeFin D F₀).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  apply isHomogeneous_monomial
  rw [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain, Finsupp.degree_apply]
  exact Nat.sub_add_cancel (le_trans (MvPolynomial.le_totalDegree hs) hdeg)

private lemma eval_cons_one_homogenizeFin {m D : ℕ} (F₀ : MvPolynomial (Fin m) ℂ)
    (x : Fin m → ℂ) : eval (Fin.cons (1 : ℂ) x) (homogenizeFin D F₀) = eval x F₀ := by
  rw [homogenizeFin, map_sum]; conv_rhs => rw [F₀.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eval_monomial, eval_monomial]; congr 1
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Fin.cons_zero, one_pow, one_mul,
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp only [Fin.cons_succ]

private lemma homogenizeFin_ne_zero {m D : ℕ} {F₀ : MvPolynomial (Fin m) ℂ}
    (hF₀ : F₀ ≠ 0) : homogenizeFin D F₀ ≠ 0 := by
  intro hz; rcases MvPolynomial.support_nonempty.mpr hF₀ with ⟨s₀, hs₀⟩
  let e₀ : Fin (m + 1) →₀ ℕ :=
    Finsupp.single (0 : Fin (m + 1)) (D - s₀.sum fun _ e ↦ e) + s₀.mapDomain Fin.succ
  have hc := congrArg (fun p : MvPolynomial (Fin (m + 1)) ℂ ↦ p.coeff e₀) hz
  rw [homogenizeFin, coeff_sum, show (0 : MvPolynomial (Fin (m + 1)) ℂ).coeff e₀ = 0 from rfl,
    Finset.sum_eq_single_of_mem s₀ hs₀] at hc
  · exact MvPolynomial.mem_support_iff.mp hs₀ (by simpa [coeff_monomial, e₀] using hc)
  · intro s _ hne; rw [coeff_monomial]; split_ifs with heq
    · exfalso; apply hne; ext i; have hi := DFunLike.congr_fun heq i.succ
      simp only [e₀, Finsupp.add_apply, Finsupp.single_apply, (Fin.succ_ne_zero i).symm,
        ↓reduceIte, zero_add] at hi
      rwa [Finsupp.mapDomain_apply' Set.univ s (Set.subset_univ _) (Fin.succ_injective m).injOn
          (Set.mem_univ i),
        Finsupp.mapDomain_apply' Set.univ s₀ (Set.subset_univ _) (Fin.succ_injective m).injOn
          (Set.mem_univ i)] at hi
    · rfl

private lemma eq_of_le_of_hasHilbertDimDeg {M d deg₁ deg₂ : ℕ}
    {P Q : Ideal (MvPolynomial (Fin M) ℂ)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) ℂ)) (hPPrime : P.IsPrime)
    (hPRel : ∃ i : Fin M, X i ∉ P) (hPDim : HasHilbertDimDeg P d deg₁)
    (hQHom : Q.IsHomogeneous (homogeneousSubmodule (Fin M) ℂ)) (hQPrime : Q.IsPrime)
    (hQRel : ∃ i : Fin M, X i ∉ Q) (hQDim : HasHilbertDimDeg Q d deg₂) (hle : P ≤ Q) :
    P = Q := by
  by_contra hne
  have hkrull := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_of_ne hle hne)
  rw [ringKrullDim_quotient_eq_hilbertDim_add_one hPHom hPPrime hPRel hPDim,
    ringKrullDim_quotient_eq_hilbertDim_add_one hQHom hQPrime hQRel hQDim] at hkrull
  have hle_nat : (d + 1) + 1 ≤ d + 1 := by exact_mod_cast hkrull
  omega

private lemma le_of_hilbertDim_zero_le_torusRelevant {m D : ℕ}
    {P Q₀ J : Ideal (MvPolynomial (Fin (m + 1)) ℂ)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) ℂ)) (hPPrime : P.IsPrime)
    (hPRel : IsTorusRelevant P) {deg : ℕ} (hPDim : HasHilbertDimDeg P 0 deg)
    (hQ₀Prime : Q₀.IsPrime) (hQ₀Rel : IsTorusRelevant Q₀)
    (hPQ₀ : P ≤ Q₀) (hJQ₀ : J ≤ Q₀)
    (hJspan : ∃ S : Set (MvPolynomial (Fin (m + 1)) ℂ),
      (∀ G ∈ S, G.IsHomogeneous D) ∧ J = Ideal.span S) : J ≤ P := by
  by_contra hnot; rcases hJspan with ⟨S, hShom, rfl⟩
  rw [Ideal.span_le, Set.not_subset] at hnot; rcases hnot with ⟨G, hGS, hGP⟩
  have hJ'Hom : (P ⊔ Ideal.span {G}).IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) ℂ) :=
    hPHom.sup fun t f hf ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply,
        mul_comm G q, (hShom G hGS).homogeneousComponent_mul_right q t]
      split_ifs
      · exact Ideal.mem_span_singleton.mpr ⟨homogeneousComponent (t - D) q, mul_comm _ _⟩
      · exact Ideal.zero_mem _
  obtain ⟨M, hMmin, hMQ₀⟩ := Ideal.exists_minimalPrimes_le (sup_le hPQ₀
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hJQ₀ (Ideal.subset_span hGS)))))
  have hMHom := hJ'Hom.isHomogeneous_of_mem_minimalPrimes hMmin
  have hMPrime : M.IsPrime := hMmin.1.1
  have hPM_lt : P < M := lt_of_le_of_ne (le_trans le_sup_left hMmin.1.2) fun heq ↦
    hGP (heq ▸ (le_trans le_sup_right hMmin.1.2) (Ideal.subset_span (Set.mem_singleton G)))
  let 𝔪 : Ideal (MvPolynomial (Fin (m + 1)) ℂ) :=
    RingHom.ker (MvPolynomial.eval (0 : Fin (m + 1) → ℂ))
  have hMle𝔪 : M ≤ 𝔪 := fun f hf ↦ by
    rw [RingHom.mem_ker]; have h0 := hMHom 0 hf
    have hcomp0 : (DirectSum.decompose (homogeneousSubmodule (Fin (m + 1)) ℂ) f 0 :
        MvPolynomial (Fin (m + 1)) ℂ) = C (eval 0 f) := by
      rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply]
      ext s; simp only [coeff_homogeneousComponent, coeff_C, Finsupp.degree_eq_zero_iff]
      by_cases hs : s = 0
      · subst hs; simp [eval_zero, constantCoeff_eq]
      · simp [hs, Ne.symm hs]
    rw [hcomp0] at h0; by_contra hev
    have hmul := M.mul_mem_left (C (eval 0 f)⁻¹) h0
    rw [← map_mul, inv_mul_cancel₀ hev, map_one] at hmul
    exact hMPrime.ne_top (Ideal.eq_top_of_isUnit_mem M hmul isUnit_one)
  have h𝔪_dim : ringKrullDim (MvPolynomial (Fin (m + 1)) ℂ ⧸ 𝔪) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (fun r ↦ ⟨C r, by simp⟩))]
    exact ringKrullDim_eq_zero_of_field ℂ
  have hP_dim := ringKrullDim_quotient_eq_hilbertDim_add_one hPHom hPPrime ⟨0, hPRel 0⟩ hPDim
  have hMeq𝔪 : M = 𝔪 := by
    by_contra hne
    have h3 := le_trans
      (add_le_add (TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_of_ne hMle𝔪 hne))
        le_rfl) (TauCeti.ringKrullDim_quotient_add_one_le_of_lt hPM_lt)
    rw [h𝔪_dim, hP_dim] at h3; have hbad : (2 : ℕ) ≤ 1 := by exact_mod_cast h3
    omega
  exact hQ₀Rel 0 (hMQ₀ (hMeq𝔪.symm ▸ (by simp [𝔪])))

end ToricBezoutHelpers

end MvPolynomial

/-! ### Part 4: Moreau–Philippon Projective Bézout Zero Estimate on $(\mathbb{C}^\times)^m$ -/

namespace Complex

open MvPolynomial

private noncomputable def expTorusPt {m N : ℕ} (v : Fin N → Fin m → ℂ) (u : Fin N → ℕ) :
    Fin m → ℂˣ :=
  fun i ↦ Units.mk0 (Complex.exp (∑ k : Fin N, (u k : ℂ) * v k i)) (Complex.exp_ne_zero _)

private noncomputable def expBoxSet {m N : ℕ} (v : Fin N → Fin m → ℂ) (M : ℕ) :
    Set (Fin m → ℂˣ) :=
  {γ | ∃ u : Fin N → ℕ, (∀ k, u k < M) ∧ expTorusPt v u = γ}

private noncomputable def toricShiftIdeal {m N : ℕ} (v : Fin N → Fin m → ℂ) (S : ℕ)
    (F : MvPolynomial (Fin (m + 1)) ℂ) (k : ℕ) : Ideal (MvPolynomial (Fin (m + 1)) ℂ) :=
  if k = 0 then ⊥
  else Ideal.span {G | ∃ γ ∈ expBoxSet v (k * S), G = torusTranslate γ F}

private lemma toricShiftIdeal_mono {m N : ℕ} (v : Fin N → Fin m → ℂ) (S : ℕ)
    (F : MvPolynomial (Fin (m + 1)) ℂ) (k : ℕ) :
    toricShiftIdeal v S F k ≤ toricShiftIdeal v S F (k + 1) := by
  by_cases hk : k = 0
  · simp [toricShiftIdeal, hk]
  · simp only [toricShiftIdeal, hk, Nat.succ_ne_zero, ↓reduceIte]
    refine Ideal.span_mono ?_; rintro G ⟨γ, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨expTorusPt v u, ⟨u, fun j ↦ lt_of_lt_of_le (hu j)
      (Nat.mul_le_mul_right S (Nat.le_succ k)), rfl⟩, rfl⟩

private lemma toricShiftIdeal_map_le {m N : ℕ} (v : Fin N → Fin m → ℂ) (S : ℕ)
    (F : MvPolynomial (Fin (m + 1)) ℂ) {k : ℕ} (hk : 1 ≤ k) {δ : Fin m → ℂˣ}
    (hδ : δ ∈ expBoxSet v S) :
    (toricShiftIdeal v S F k).map (torusTranslate δ).toRingHom ≤
      toricShiftIdeal v S F (k + 1) := by
  have hk0 : k ≠ 0 := by omega
  simp only [toricShiftIdeal, hk0, Nat.succ_ne_zero, ↓reduceIte, Ideal.map_span]
  refine Ideal.span_le.mpr ?_; rintro _ ⟨G, ⟨γ, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
  rcases hδ with ⟨w, hw, rfl⟩
  refine Ideal.subset_span ⟨expTorusPt v (w + u), ⟨w + u, fun j ↦ ?_, rfl⟩, ?_⟩
  · have := hw j; have := hu j; simp only [Pi.add_apply]; nlinarith
  · have hadd : expTorusPt v (w + u) = expTorusPt v w * expTorusPt v u := by
      ext i; simp [expTorusPt, add_mul, Finset.sum_add_distrib, Complex.exp_add]
    rw [hadd, torusTranslate_mul]; rfl

private def ToricPrimeCover (m D k : ℕ) (J : Ideal (MvPolynomial (Fin (m + 1)) ℂ))
    (Pset : Finset (Ideal (MvPolynomial (Fin (m + 1)) ℂ)))
    (degOf : Ideal (MvPolynomial (Fin (m + 1)) ℂ) → ℕ) : Prop :=
  (∀ P ∈ Pset,
    P.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) ℂ) ∧ P.IsPrime ∧
    IsTorusRelevant P ∧ HasHilbertDimDeg P (m - k) (degOf P)) ∧
  (∑ P ∈ Pset, degOf P) ≤ D ^ k ∧
  ∀ Q : Ideal (MvPolynomial (Fin (m + 1)) ℂ),
    Q.IsPrime → IsTorusRelevant Q → J ≤ Q → ∃ P ∈ Pset, P ≤ Q

private lemma toric_bezout_slice_step {m D k : ℕ} (hk : k < m)
    {Jnext Jcur : Ideal (MvPolynomial (Fin (m + 1)) ℂ)} (hJmono : Jcur ≤ Jnext)
    {Sgen : Set (MvPolynomial (Fin (m + 1)) ℂ)}
    (hShom : ∀ G ∈ Sgen, G.IsHomogeneous D) (hJnext : Jnext = Ideal.span Sgen)
    {Pset : Finset (Ideal (MvPolynomial (Fin (m + 1)) ℂ))}
    {degOf : Ideal (MvPolynomial (Fin (m + 1)) ℂ) → ℕ}
    (hcov : ToricPrimeCover m D k Jcur Pset degOf) (hnot : ∀ P ∈ Pset, ¬ Jnext ≤ P) :
    ∃ Pset' degOf', ToricPrimeCover m D (k + 1) Jnext Pset' degOf' := by
  classical
  obtain ⟨hPinfo, hsum, hcovQ⟩ := hcov
  have hbez : ∀ P : Pset,
      ∃ (G : MvPolynomial (Fin (m + 1)) ℂ)
        (Qset : Finset (Ideal (MvPolynomial (Fin (m + 1)) ℂ)))
        (dQ : Ideal (MvPolynomial (Fin (m + 1)) ℂ) → ℕ),
        G ∈ Jnext ∧ (∀ P', P' ∈ (P.1 ⊔ Ideal.span {G}).minimalPrimes → P' ∈ Qset) ∧
        (∀ P' ∈ Qset, P'.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) ℂ) ∧
          P'.IsPrime ∧ HasHilbertDimDeg P' (m - (k + 1)) (dQ P')) ∧
        (∑ P' ∈ Qset, dQ P') ≤ degOf P.1 * D := fun ⟨P, hP⟩ ↦ by
    have hnotP := hnot P hP; rw [hJnext, Ideal.span_le, Set.not_subset] at hnotP
    rcases hnotP with ⟨G, hGS, hGP⟩; obtain ⟨hPHom, hPPrime, hPRel, hPDim⟩ := hPinfo P hP
    obtain ⟨Qset, dQ, -, hmin_mem, hQinfo, hQsum, -⟩ :=
      exists_minimalPrimes_bezout_decomp hPHom hPPrime ⟨0, hPRel 0⟩ hPDim
        (by omega : 1 ≤ m - k) (hShom G hGS) hGP
    refine ⟨G, Qset, dQ, hJnext ▸ Ideal.subset_span hGS, hmin_mem, fun P' hP' ↦ ?_, hQsum⟩
    obtain ⟨h1, h2, -, -, -, h6⟩ := hQinfo P' hP'
    exact ⟨h1, h2, by rwa [Nat.sub_sub] at h6⟩
  choose Gof Qof dQof hG_mem hmin_mem hQinfo hQsum using hbez
  let Tof (P : Pset) := (Qof P).filter (fun P' ↦ IsTorusRelevant P')
  let Pset' := Pset.attach.biUnion Tof
  have hP'info : ∀ P' ∈ Pset',
      P'.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) ℂ) ∧ P'.IsPrime ∧
      IsTorusRelevant P' ∧ ∃ d, HasHilbertDimDeg P' (m - (k + 1)) d := fun P' hP' ↦ by
    rcases Finset.mem_biUnion.mp hP' with ⟨P, _, hP'T⟩
    obtain ⟨h1, h2, h3⟩ := hQinfo P P' (Finset.mem_filter.mp hP'T).1
    exact ⟨h1, h2, (Finset.mem_filter.mp hP'T).2, _, h3⟩
  let degOf' P' := if hP' : P' ∈ Pset' then (hP'info P' hP').2.2.2.choose else 0
  have hdegOf'_spec : ∀ P' (hP' : P' ∈ Pset'),
      HasHilbertDimDeg P' (m - (k + 1)) (degOf' P') := fun P' hP' ↦ by
    simpa [degOf', hP'] using (hP'info P' hP').2.2.2.choose_spec
  refine ⟨Pset', degOf', fun P' hP' ↦ by
      obtain ⟨h1, h2, h3, -⟩ := hP'info P' hP'; exact ⟨h1, h2, h3, hdegOf'_spec P' hP'⟩, ?_,
    fun Q hQPrime hQRel hJQ ↦ ?_⟩
  · calc ∑ P' ∈ Pset', degOf' P'
        ≤ ∑ P ∈ Pset.attach, ∑ P' ∈ Tof P, degOf' P' := by
          dsimp only [Pset']; refine Finset.induction_on Pset.attach (by simp) fun a s ha ih ↦ ?_
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have huni := Finset.sum_union_inter (s₁ := Tof a) (s₂ := s.biUnion Tof) (f := degOf')
          omega
      _ = ∑ P ∈ Pset.attach, ∑ P' ∈ Tof P, dQof P P' :=
          Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun P' hP' ↦
            (hdegOf'_spec P' (Finset.mem_biUnion.mpr ⟨P, Finset.mem_attach _ P, hP'⟩)).deg_eq
              (hQinfo P P' (Finset.mem_filter.mp hP').1).2.2
      _ ≤ ∑ P ∈ Pset.attach, ∑ P' ∈ Qof P, dQof P P' :=
          Finset.sum_le_sum fun P _ ↦ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ P ∈ Pset.attach, degOf P.1 * D := Finset.sum_le_sum fun P _ ↦ hQsum P
      _ = (∑ P ∈ Pset, degOf P) * D := by
          rw [Finset.sum_attach (f := fun P ↦ degOf P * D), Finset.sum_mul]
      _ ≤ D ^ k * D := Nat.mul_le_mul_right D hsum
      _ = D ^ (k + 1) := by rw [pow_succ]
  · obtain ⟨P, hP, hPQ⟩ := hcovQ Q hQPrime hQRel (le_trans hJmono hJQ)
    obtain ⟨P', hP'min, hP'Q⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hPQ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hJQ (hG_mem ⟨P, hP⟩)))))
    exact ⟨P', Finset.mem_biUnion.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr
      ⟨hmin_mem ⟨P, hP⟩ P' hP'min, fun j hj ↦ hQRel j (hP'Q hj)⟩⟩, hP'Q⟩

private lemma toric_bezout_stopping {m N D S : ℕ} (hm : 1 ≤ m) (hS : 1 ≤ S)
    (v : Fin N → Fin m → ℂ) {F : MvPolynomial (Fin (m + 1)) ℂ}
    (hF_hom : F.IsHomogeneous D) (hF_ne : F ≠ 0)
    (hF_van : ∀ γ ∈ expBoxSet v ((m + 1) * S),
      eval (Fin.cons (1 : ℂ) (fun i ↦ (γ i : ℂ))) F = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ ∃ Pset degOf, ∃ P ∈ Pset,
      toricShiftIdeal v S F (k + 1) ≤ P ∧
      ToricPrimeCover m D k (toricShiftIdeal v S F k) Pset degOf := by
  classical
  let J := toricShiftIdeal v S F
  let Done : Prop := ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ m ∧ ∃ Pset degOf, ∃ P ∈ Pset,
    J (k' + 1) ≤ P ∧ ToricPrimeCover m D k' (J k') Pset degOf
  have hbot_hom : (⊥ : Ideal (MvPolynomial (Fin (m + 1)) ℂ)).IsHomogeneous
      (homogeneousSubmodule (Fin (m + 1)) ℂ) := fun _ _ hf ↦ by rw [Ideal.mem_bot.mp hf]; simp
  have hbot_prime : (⊥ : Ideal (MvPolynomial (Fin (m + 1)) ℂ)).IsPrime :=
    ⟨by simp, fun {a b} hab ↦ by simpa using mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩
  have hstep : ∀ k ≤ m, Done ∨ ∃ Pset degOf, ToricPrimeCover m D k (J k) Pset degOf := by
    intro k; induction k with
    | zero =>
      intro _; right; refine ⟨{⊥}, fun _ ↦ 1, fun P hP ↦ ?_, by simp,
        fun _ _ _ _ ↦ ⟨⊥, Finset.mem_singleton_self _, bot_le⟩⟩
      rw [Finset.mem_singleton.mp hP]
      exact ⟨hbot_hom, hbot_prime, fun j hj ↦ X_ne_zero j (Ideal.mem_bot.mp hj),
        by simpa using hasHilbertDimDeg_bot_fin ℂ (Nat.succ_pos m)⟩
    | succ k ih =>
      intro hkm; rcases ih (by omega) with hdone | ⟨Pset, degOf, hcov⟩
      · exact Or.inl hdone
      · by_cases hex : ∃ P ∈ Pset, J (k + 1) ≤ P
        · rcases hex with ⟨P, hPmem, hJP⟩; by_cases hk0 : k = 0
          · subst hk0; exfalso; have hP0 := hcov.1 P hPmem
            have hPbot : P = ⊥ := (MvPolynomial.eq_of_le_of_hasHilbertDimDeg hbot_hom hbot_prime
              ⟨0, fun h ↦ X_ne_zero 0 (Ideal.mem_bot.mp h)⟩
              (by simpa using hasHilbertDimDeg_bot_fin ℂ (Nat.succ_pos m))
              hP0.1 hP0.2.1 ⟨0, hP0.2.2.1 0⟩ hP0.2.2.2 bot_le).symm
            have hFmem : F ∈ J 1 := by
              simp only [J, toricShiftIdeal, Nat.one_ne_zero, ↓reduceIte]
              exact Ideal.subset_span
                ⟨1, ⟨0, fun _ ↦ by simp; omega, by ext i; simp [expTorusPt]⟩, by simp⟩
            exact hF_ne (Ideal.mem_bot.mp (hPbot ▸ hJP hFmem))
          · exact Or.inl ⟨k, by omega, by omega, Pset, degOf, P, hPmem, hJP, hcov⟩
        · push Not at hex
          exact Or.inr (toric_bezout_slice_step
            (Sgen := {G | ∃ γ ∈ expBoxSet v ((k + 1) * S), G = torusTranslate γ F})
            (by omega) (toricShiftIdeal_mono v S F k)
            (fun G ⟨γ, _, hG⟩ ↦ hG ▸ (isHomogeneous_torusTranslate γ F).mpr hF_hom)
            (by simp [J, toricShiftIdeal]) hcov hex)
  rcases hstep m le_rfl with hdone | ⟨Pset, degOf, hcov⟩
  · exact hdone
  · let Q₀ : Ideal (MvPolynomial (Fin (m + 1)) ℂ) :=
      RingHom.ker (MvPolynomial.eval (Fin.cons (1 : ℂ) (fun _ : Fin m ↦ (1 : ℂ))))
    have hQ₀Rel : IsTorusRelevant Q₀ := fun j hj ↦
      Fin.cases (by simp) (fun i ↦ by simp) j (RingHom.mem_ker.mp hj)
    have hJ_le_Q₀ : J (m + 1) ≤ Q₀ := by
      simp only [J, toricShiftIdeal, Nat.succ_ne_zero, ↓reduceIte, Ideal.span_le]
      rintro G ⟨γ, hγ, rfl⟩
      simpa [Q₀, RingHom.mem_ker, eval_torusTranslate] using hF_van γ hγ
    obtain ⟨P, hPmem, hPQ₀⟩ := hcov.2.2 Q₀ (RingHom.ker_isPrime _) hQ₀Rel
      (le_trans (toricShiftIdeal_mono v S F m) hJ_le_Q₀)
    obtain ⟨hPHom, hPPrime, hPRel, hPDim⟩ := hcov.1 P hPmem; rw [Nat.sub_self] at hPDim
    exact ⟨m, hm, le_rfl, Pset, degOf, P, hPmem,
      MvPolynomial.le_of_hilbertDim_zero_le_torusRelevant hPHom hPPrime hPRel hPDim
        (RingHom.ker_isPrime _) hQ₀Rel hPQ₀ hJ_le_Q₀
        ⟨{G | ∃ γ ∈ expBoxSet v ((m + 1) * S), G = torusTranslate γ F},
          fun G ⟨γ, _, hG⟩ ↦ hG ▸ (isHomogeneous_torusTranslate γ F).mpr hF_hom,
          by simp [toricShiftIdeal]⟩, hcov⟩

/-- **Moreau–Philippon Projective Bézout Zero Estimate on $(\mathbb{C}^\times)^m$**: if a nonzero
polynomial $F_0 \in \mathbb{C}[x_1, \dots, x_m]$ of total degree at most $D$ vanishes on
$\Gamma((m + 1) S)$ with $m, S \ge 1$, then there exist $1 \le r \le m$ and $\mathbb{Q}$-linearly
independent integer character vectors $a^{(1)}, \dots, a^{(r)} \in \mathbb{Z}^m$ such that at most
$D^r$ distinct cosets of $\bigcap_{s=1}^r \ker \chi_{a^{(s)}}$ meet $\Gamma(S)$. -/
theorem exists_linearIndependent_int_char_card_le_of_mvPolynomial_eval_exp_eq_zero
    {m N D S : ℕ} (hm : 1 ≤ m) (hS : 1 ≤ S)
    (v : Fin N → Fin m → ℂ) (F₀ : MvPolynomial (Fin m) ℂ)
    (hF₀_ne : F₀ ≠ 0) (hF₀_deg : F₀.totalDegree ≤ D)
    (hvan : ∀ u : Fin N → ℕ, (∀ k, u k < (m + 1) * S) →
      MvPolynomial.eval (fun i ↦ Complex.exp (∑ k : Fin N, (u k : ℂ) * v k i)) F₀ = 0) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ m ∧ ∃ a : Fin r → Fin m → ℤ,
      LinearIndependent ℚ (fun (s : Fin r) (i : Fin m) ↦ (a s i : ℚ)) ∧
      ∀ U : Finset (Fin N → ℕ), (∀ u ∈ U, ∀ k, u k < S) →
        Set.InjOn (fun (u : Fin N → ℕ) (s : Fin r) ↦
          Complex.exp (∑ i : Fin m, (a s i : ℂ) * ∑ k : Fin N, (u k : ℂ) * v k i))
          (U : Set (Fin N → ℕ)) →
        U.card ≤ D ^ r := by
  classical
  let F := MvPolynomial.homogenizeFin D F₀
  obtain ⟨k, hk1, hkm, Pset, degOf, P, hPmem, hJP, hPinfo, hsum, hcov⟩ :=
    toric_bezout_stopping hm hS v (MvPolynomial.isHomogeneous_homogenizeFin hF₀_deg)
      (MvPolynomial.homogenizeFin_ne_zero hF₀_ne) (by
        rintro γ ⟨u, hu, rfl⟩
        simpa [expTorusPt, F, MvPolynomial.eval_cons_one_homogenizeFin] using hvan u hu)
  obtain ⟨hPHom, hPPrime, hPRel, hPDim⟩ := hPinfo P hPmem
  obtain ⟨a', ha'_li, ha'_ann⟩ :=
    exists_linearIndependent_int_char_of_torusStabilizer hPHom hPPrime hPRel hPDim
  have hmk : m - (m - k) = k := by omega
  let a : Fin k → Fin m → ℤ := fun s ↦ a' (Fin.cast hmk.symm s)
  refine ⟨k, hk1, hkm, a, ha'_li.comp _ (Fin.cast_injective hmk.symm), fun U hU hInj ↦ ?_⟩
  let Qof (u : Fin N → ℕ) := P.map (torusTranslate (expTorusPt v u)⁻¹).toRingHom
  have hQof_mem : ∀ u ∈ U, Qof u ∈ Pset := fun u hu ↦ by
    let δ := expTorusPt v u
    have hQ_prime := Ideal.map_isPrime_of_equiv (torusTranslate δ⁻¹).toRingEquiv (I := P)
    obtain ⟨P', hP'mem, hP'le⟩ := hcov (Qof u) hQ_prime
      ((isTorusRelevant_map_torusTranslate δ⁻¹ P).mpr hPRel) (fun g hg ↦ by
        rw [mem_map_torusTranslate_iff, inv_inv]
        exact hJP (toricShiftIdeal_map_le v S F hk1 ⟨u, hU u hu, rfl⟩
          (Ideal.mem_map_of_mem _ hg)))
    obtain ⟨hP'Hom, hP'Prime, hP'Rel, hP'Dim⟩ := hPinfo P' hP'mem
    have hEq := MvPolynomial.eq_of_le_of_hasHilbertDimDeg hP'Hom hP'Prime ⟨0, hP'Rel 0⟩ hP'Dim
      ((isHomogeneous_map_torusTranslate δ⁻¹ P).mpr hPHom) hQ_prime
      ⟨0, (isTorusRelevant_map_torusTranslate δ⁻¹ P).mpr hPRel 0⟩
      ((hasHilbertDimDeg_map_torusTranslate δ⁻¹ P (m - k) (degOf P)).mpr hPDim) hP'le
    change P.map (torusTranslate δ⁻¹).toRingHom ∈ Pset; exact hEq ▸ hP'mem
  have hQof_inj : Set.InjOn Qof (U : Set (Fin N → ℕ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hstab : expTorusPt v u₂ * (expTorusPt v u₁)⁻¹ ∈ torusStabilizer P := by
      rw [mem_torusStabilizer_iff]
      have h1 := congrArg
        (fun I : Ideal _ ↦ I.map (torusTranslate (expTorusPt v u₂)).toRingHom) heq
      dsimp only [Qof] at h1
      rwa [MvPolynomial.map_torusTranslate_map, MvPolynomial.map_torusTranslate_map,
        mul_inv_cancel, MvPolynomial.map_torusTranslate_one] at h1
    apply hInj hu₁ hu₂; ext s
    have hprod1 := congrArg (Units.coeHom ℂ) (ha'_ann _ hstab (Fin.cast hmk.symm s))
    simp only [map_one, map_prod, map_zpow, Units.coeHom_apply, Pi.mul_apply, Pi.inv_apply,
      Units.val_mul, Units.val_inv_eq_inv_val] at hprod1
    have hexp_eq : ∀ u : Fin N → ℕ,
        Complex.exp (∑ i : Fin m, (a s i : ℂ) * ∑ j : Fin N, (u j : ℂ) * v j i) =
          ∏ i : Fin m, (expTorusPt v u i : ℂ) ^ (a s i) := fun u ↦ by
      rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.exp_int_mul]; rfl
    dsimp only; rw [hexp_eq u₁, hexp_eq u₂]; refine (eq_of_mul_inv_eq_one ?_).symm
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    simpa [a, mul_zpow, inv_zpow] using hprod1
  calc U.card
      = (U.image Qof).card := (Finset.card_image_of_injOn hQof_inj).symm
    _ ≤ Pset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hQof_mem)
    _ ≤ ∑ P' ∈ Pset, degOf P' := by
        simpa using Finset.sum_le_sum fun P' hP' ↦ (hPinfo P' hP').2.2.2.one_le_deg
    _ ≤ D ^ k := hsum

/-- Non-vacuity witness on $\mathbb{C}$: the nonzero degree-$1$ polynomial $X_0 - 1$ satisfies
all hypotheses of the toric zero estimate at $m = N = D = S = 1$ with $v = 0$. -/
theorem toric_zero_estimate_nonvacuous :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 1 ∧ ∃ a : Fin r → Fin 1 → ℤ,
      LinearIndependent ℚ (fun (s : Fin r) (i : Fin 1) ↦ (a s i : ℚ)) ∧
      ∀ U : Finset (Fin 1 → ℕ), (∀ u ∈ U, ∀ k, u k < 1) →
        Set.InjOn (fun (u : Fin 1 → ℕ) (s : Fin r) ↦
          Complex.exp (∑ i : Fin 1, (a s i : ℂ) * ∑ k : Fin 1, (u k : ℂ) * (0 : ℂ)))
          (U : Set (Fin 1 → ℕ)) →
        U.card ≤ 1 ^ r := by
  refine exists_linearIndependent_int_char_card_le_of_mvPolynomial_eval_exp_eq_zero
    (m := 1) (N := 1) (D := 1) (S := 1) le_rfl le_rfl (fun _ _ ↦ 0)
    (MvPolynomial.X 0 - 1) ?_ ?_ ?_
  · intro h; have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℂ))) h; simp at hev
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  · intro u _; simp

end Complex
