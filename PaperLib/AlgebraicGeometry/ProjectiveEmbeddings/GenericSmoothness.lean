module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Irreducibility, Expected Secant Bounds, and Generic Smoothness

This module develops parametrization-free foundations for irreducible projective varieties
`X ⊆ ℙ K (ι → K)` (modeled by `(MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime`):
primality of product and secant vanishing ideals, expected secant dimension upper bounds,
function-field derivations, generic smoothness in characteristic zero, tangent-space dimension
lower bounds, and local polynomial tangent bases.

## Main declarations

- `MvPolynomial.isPrime_vanishingIdeal_prod`, `MvPolynomial.isPrime_vanishingIdeal_piFin`,
  `Projectivization.isPrime_vanishingIdeal_affineCone_secantVariety`,
  `Projectivization.isPrime_vanishingIdeal_affineCone_of_param`: primality of vanishing ideals of
  products, finite powers, higher secant varieties, and dense polynomial-cone parametrizations.
- `Projectivization.affineConeDim_secantVariety_le_mul`,
  `Projectivization.projDim_secantVariety_le_expectedSecantDim_of_isPrime`: arbitrary-field
  multiplicative cone dimension bound and expected secant dimension upper bound for irreducible
  projective varieties.
- `MvPolynomial.exists_generic_smooth_data`,
  `MvPolynomial.exists_notMem_vanishingIdeal_finrank_zariskiTangentSubspace_eq`,
  `MvPolynomial.ringKrullDim_le_finrank_zariskiTangentSubspace_of_isPrime`,
  `Projectivization.affineConeDim_le_finrank_affineTangentSpace_of_isPrime`,
  `MvPolynomial.exists_local_poly_tangentBasis_of_finrank_eq`: characteristic-zero generic
  smoothness, universal tangent dimension lower bound, and local polynomial tangent frames.
-/

public section


open Function MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

section PrivateHelpers

private lemma eval_aeval_eq_eval {R σ ι : Type*} [CommSemiring R] (p : ι → MvPolynomial σ R)
    (f : MvPolynomial ι R) (x : σ → R) :
    MvPolynomial.eval x (aeval p f) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (p i)) f := by
  simpa [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun (comp_aeval p (aeval x)) f

private lemma pderiv_rename_of_notMem_range {R α β : Type*} [CommSemiring R]
    {f : α → β} {b : β} (hb : b ∉ Set.range f) (g : MvPolynomial α R) :
    pderiv b (rename f g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X _ k ih =>
    have hne : f k ≠ b := fun h ↦ hb ⟨k, h⟩
    simp [map_mul, rename_X, ih, pderiv_X, hne]

private def piFinSuccEquiv (ι : Type*) (k : ℕ) : (Fin k × ι) ⊕ ι ≃ Fin (k + 1) × ι where
  toFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun i ↦ (Fin.last k, i))
  invFun := fun p ↦ Fin.lastCases (Sum.inr p.2) (fun r ↦ Sum.inl (r, p.2)) p.1
  left_inv := by rintro (⟨r, i⟩ | i) <;> simp
  right_inv := by rintro ⟨r, i⟩; refine Fin.lastCases ?_ ?_ r <;> simp

private lemma eval₂_sumRingEquiv {K α₂ α₁ : Type*} [CommSemiring K]
    (v : α₁ → K) (w : α₂ → K) (P : MvPolynomial (α₂ ⊕ α₁) K) :
    eval₂ (MvPolynomial.eval v) w (MvPolynomial.sumRingEquiv K α₂ α₁ P) =
      MvPolynomial.eval (Sum.elim w v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [sumRingEquiv_C]
  | add f g ihf ihg => simp [ihf, ihg]
  | mul_X f s ih => cases s <;> simp [ih, sumRingEquiv_X_inl, sumRingEquiv_X_inr]

private lemma exists_intermediateFieldAdjoinEquivFractionRing {K L α : Type*} [Field K]
    [Field L] [Algebra K L] (y : α → L) (hy : AlgebraicIndependent K y) :
    ∃ e : FractionRing (MvPolynomial α K) ≃ₐ[K] IntermediateField.adjoin K (Set.range y),
      ∀ a : α, (e (algebraMap (MvPolynomial α K) (FractionRing (MvPolynomial α K))
        (MvPolynomial.X a)) : L) = y a := by
  let R := MvPolynomial α K; let F := FractionRing R
  let E : IntermediateField K L := IntermediateField.adjoin K (Set.range y)
  let fR : R →ₐ[K] E := aeval fun a : α ↦ (⟨y a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩ : E)
  have hfR_X : ∀ a : α, (fR (MvPolynomial.X a) : L) = y a := fun a ↦ by
    change ((aeval fun b : α ↦ (⟨y b, _⟩ : E)) (MvPolynomial.X a) : L) = y a; rw [aeval_X]
  have hfR_val : E.val.comp fR = aeval y :=
    MvPolynomial.algHom_ext fun a ↦ by simp [AlgHom.comp_apply, aeval_X, hfR_X]
  have hfR_inj : Injective fR := fun _ _ h ↦
    hy (by simpa [← AlgHom.comp_apply, hfR_val] using congrArg E.val h)
  let φ : F →+* E := IsFractionRing.lift hfR_inj
  have hφ_surj : Surjective φ := by
    let imF : IntermediateField K L :=
      { carrier := Set.range (fun x : F ↦ (φ x : L))
        mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩; exact ⟨x * z, by simp⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩; exact ⟨x + z, by simp⟩
        zero_mem' := ⟨0, by simp⟩
        inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x⁻¹, by simp⟩
        algebraMap_mem' := fun c ↦ ⟨algebraMap R F (MvPolynomial.C c), by
          dsimp only; rw [IsFractionRing.lift_algebraMap]
          change (fR (algebraMap K R c) : L) = algebraMap K L c; rw [fR.commutes]; rfl⟩ }
    have hE_le : E ≤ imF := IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ ↦
      ⟨algebraMap R F (MvPolynomial.X a), by
        dsimp only; rw [IsFractionRing.lift_algebraMap]
        change (fR (MvPolynomial.X a) : L) = _; rw [hfR_X, ha]⟩
    intro z; obtain ⟨x, hx⟩ := hE_le z.2; exact ⟨x, Subtype.ext hx⟩
  refine ⟨AlgEquiv.ofBijective { φ with
      commutes' := fun c ↦ by
        change φ (algebraMap R F (algebraMap K R c)) = algebraMap K E c
        rw [IsFractionRing.lift_algebraMap]; exact fR.commutes c }
    ⟨φ.injective, hφ_surj⟩, fun a ↦ ?_⟩
  change (φ (algebraMap R F (MvPolynomial.X a)) : L) = y a
  rw [IsFractionRing.lift_algebraMap]; exact hfR_X a

private lemma finiteDimensional_fractionRing_quotient {K ι : Type*} [Field K] [Finite ι]
    (I : Ideal (MvPolynomial ι K)) [I.IsPrime]
    (E : IntermediateField K (FractionRing (MvPolynomial ι K ⧸ I)))
    (halg : ∀ i : ι, IsIntegral E (algebraMap (MvPolynomial ι K ⧸ I)
      (FractionRing (MvPolynomial ι K ⧸ I)) (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)))) :
    FiniteDimensional E (FractionRing (MvPolynomial ι K ⧸ I)) := by
  let A := MvPolynomial ι K ⧸ I; let L := FractionRing A
  let TopF : IntermediateField E L := IntermediateField.adjoin E
    (Set.range fun i : ι ↦ algebraMap A L (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)))
  have : FiniteDimensional E TopF :=
    IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hi⟩ ↦ hi ▸ halg i
  have htop : TopF = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmemA : ∀ u : A, algebraMap A L u ∈ TopF := fun u ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
      induction f using MvPolynomial.induction_on with
      | C c =>
        change algebraMap A L (algebraMap K A c) ∈ TopF
        rw [← IsScalarTower.algebraMap_apply K A L, IsScalarTower.algebraMap_apply K E L]
        exact TopF.algebraMap_mem _
      | add _ _ ih₁ ih₂ => simpa [map_add] using TopF.add_mem ih₁ ih₂
      | mul_X _ i ih =>
        simpa [map_mul] using TopF.mul_mem ih (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩)
    exact TopF.div_mem (hmemA a) (hmemA b)
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv

private lemma nonempty_of_isPrime_vanishingIdeal {K α : Type*} [Field K] {S : Set (α → K)}
    (hS : (MvPolynomial.vanishingIdeal K S).IsPrime) : S.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  exact hS.ne_top (Ideal.eq_top_of_isUnit_mem _
    (MvPolynomial.mem_vanishingIdeal_iff.mpr fun _ hx ↦ (h ▸ hx).elim) isUnit_one)

private lemma eval_specL {K α β : Type*} [CommSemiring K] (v : α → K) (w : β → K)
    (f : MvPolynomial (α ⊕ β) K) :
    MvPolynomial.eval w (aeval (Sum.elim (fun i ↦ MvPolynomial.C (v i)) MvPolynomial.X) f) =
      MvPolynomial.eval (Sum.elim v w) f := by
  rw [eval_aeval_eq_eval]; exact congrArg (fun x ↦ MvPolynomial.eval x f) (by ext (i | j) <;> simp)

private lemma eval_specR {K α β : Type*} [CommSemiring K] (v : α → K) (w : β → K)
    (f : MvPolynomial (α ⊕ β) K) :
    MvPolynomial.eval v (aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (w j))) f) =
      MvPolynomial.eval (Sum.elim v w) f := by
  rw [eval_aeval_eq_eval]; exact congrArg (fun x ↦ MvPolynomial.eval x f) (by ext (i | j) <;> simp)

private lemma isIntegral_of_isAlgebraic_adjoin_map {K A L : Type*} [Field K] [CommRing A]
    [Algebra K A] [Field L] [Algebra K L] (s : Set A) (E : IntermediateField K L)
    (g : A →ₐ[K] L) (hg : Injective g) (hs : ∀ a ∈ s, g a ∈ E) {x : A}
    (hx : IsAlgebraic (Algebra.adjoin K s) x) : IsIntegral E (g x) := by
  obtain ⟨Q, hQ0, hQev⟩ := hx
  have hmap : ∀ a : Algebra.adjoin K s, g a.1 ∈ E := fun ⟨a, ha⟩ ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem _ h => exact hs _ h
    | algebraMap c => rw [g.commutes]; exact E.algebraMap_mem c
    | add _ _ _ _ ih₁ ih₂ => simpa [map_add] using E.add_mem ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => simpa [map_mul] using E.mul_mem ih₁ ih₂
  let φ : Algebra.adjoin K s →+* E :=
    { toFun := fun a ↦ ⟨g a.1, hmap a⟩, map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp }
  have hφ_inj : Injective φ := fun _ _ h ↦ Subtype.ext (hg (congrArg Subtype.val h))
  refine isAlgebraic_iff_isIntegral.mp ⟨Q.map φ,
    fun h0 ↦ hQ0 (Polynomial.map_injective φ hφ_inj (by rw [h0, Polynomial.map_zero])), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  change Polynomial.eval₂ (g.toRingHom.comp (algebraMap (Algebra.adjoin K s) A))
    (g.toRingHom x) Q = 0
  rw [← Polynomial.hom_eval₂]; exact (show Polynomial.eval₂ _ x Q = 0 from hQev) ▸ map_zero _

private lemma vanishingIdeal_prod_zariskiClosure {K α β : Type*} [Field K]
    (V : Set (α → K)) (W : Set (β → K)) :
    MvPolynomial.vanishingIdeal K {p : α ⊕ β → K |
      (p ∘ Sum.inl) ∈ MvPolynomial.zariskiClosure K V ∧
      (p ∘ Sum.inr) ∈ MvPolynomial.zariskiClosure K W} =
    MvPolynomial.vanishingIdeal K {p : α ⊕ β → K | (p ∘ Sum.inl) ∈ V ∧ (p ∘ Sum.inr) ∈ W} := by
  refine le_antisymm (MvPolynomial.vanishingIdeal_anti_mono fun p hp ↦
    ⟨(MvPolynomial.zariskiClosure K).le_closure _ hp.1,
     (MvPolynomial.zariskiClosure K).le_closure _ hp.2⟩) fun f hf ↦
    MvPolynomial.mem_vanishingIdeal_iff.mpr fun p hp ↦ ?_
  have h1 : ∀ v ∈ V, MvPolynomial.eval (Sum.elim v (p ∘ Sum.inr)) f = 0 := fun v hv ↦ by
    have h2 := MvPolynomial.mem_zariskiClosure_iff.mp hp.2
      (aeval (Sum.elim (fun i ↦ MvPolynomial.C (v i)) MvPolynomial.X) f)
      (MvPolynomial.mem_vanishingIdeal_iff.mpr fun w hw ↦ by
        rw [aeval_eq_eval, eval_specL]; exact MvPolynomial.mem_vanishingIdeal_iff.mp hf _ ⟨hv, hw⟩)
    rwa [aeval_eq_eval, eval_specL] at h2
  have h3 := MvPolynomial.mem_zariskiClosure_iff.mp hp.1
    (aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C ((p ∘ Sum.inr) j))) f)
    (MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ by
      rw [aeval_eq_eval, eval_specR]; exact h1 v hv)
  rwa [aeval_eq_eval, eval_specR, Sum.elim_comp_inl_inr, ← aeval_eq_eval] at h3

private lemma vanishingIdeal_piFin_succ_eq_comap {K ι : Type*} [Field K] (C : Set (ι → K)) (k : ℕ) :
    MvPolynomial.vanishingIdeal K
        {p : Fin (k + 1) × ι → K | ∀ r : Fin (k + 1), (fun i ↦ p (r, i)) ∈ C} =
      Ideal.comap (MvPolynomial.rename (piFinSuccEquiv ι k).symm).toRingHom
        (MvPolynomial.vanishingIdeal K {q : (Fin k × ι) ⊕ ι → K |
          (∀ r : Fin k, (fun i ↦ q (Sum.inl (r, i))) ∈ C) ∧ (fun i ↦ q (Sum.inr i)) ∈ C}) := by
  let e := piFinSuccEquiv ι k; ext f
  simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, aeval_eq_eval,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename]
  refine ⟨fun hf q hq ↦ hf (q ∘ e.symm) fun r ↦ Fin.lastCases
    (by simpa [e, piFinSuccEquiv, Function.comp_def] using hq.2)
    (fun r' ↦ by simpa [e, piFinSuccEquiv, Function.comp_def] using hq.1 r') r, fun hf p hp ↦ ?_⟩
  have h1 := hf (p ∘ e)
    ⟨fun r ↦ by simpa [e, piFinSuccEquiv, Function.comp_def] using hp r.castSucc,
     by simpa [e, piFinSuccEquiv, Function.comp_def] using hp (Fin.last k)⟩
  rwa [show (p ∘ e) ∘ e.symm = p by ext x; simp] at h1

end PrivateHelpers

/-! ### Section 1: Irreducibility of products, secant varieties, and general dimension bounds -/

section IrreducibilityAndProducts
variable {K ι ι₁ ι₂ : Type*} [Field K]

/-- If `V ⊆ (ι₁ → K)` and `W ⊆ (ι₂ → K)` have prime vanishing ideals, then the Cartesian product
`V × W ⊆ (ι₁ ⊕ ι₂ → K)` has a prime vanishing ideal. -/
theorem MvPolynomial.isPrime_vanishingIdeal_prod {V : Set (ι₁ → K)} {W : Set (ι₂ → K)}
    (hV : (MvPolynomial.vanishingIdeal K V).IsPrime)
    (hW : (MvPolynomial.vanishingIdeal K W).IsPrime) :
    (MvPolynomial.vanishingIdeal K
      {p : ι₁ ⊕ ι₂ → K | (p ∘ Sum.inl) ∈ V ∧ (p ∘ Sum.inr) ∈ W}).IsPrime := by
  let P : Set (ι₁ ⊕ ι₂ → K) := {p | (p ∘ Sum.inl) ∈ V ∧ (p ∘ Sum.inr) ∈ W}
  refine ⟨fun htop ↦ ?_, fun {f g} hfg ↦ ?_⟩
  · obtain ⟨v, hv⟩ := nonempty_of_isPrime_vanishingIdeal hV
    obtain ⟨w, hw⟩ := nonempty_of_isPrime_vanishingIdeal hW
    simpa using MvPolynomial.mem_vanishingIdeal_iff.mp (htop.symm ▸ Submodule.mem_top :
      (1 : MvPolynomial (ι₁ ⊕ ι₂) K) ∈ MvPolynomial.vanishingIdeal K P) (Sum.elim v w) ⟨hv, hw⟩
  · by_contra hnot; push Not at hnot; obtain ⟨hf, hg⟩ := hnot
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hf hg; push Not at hf hg
    obtain ⟨p₁, hp₁, hf₁⟩ := hf; obtain ⟨p₂, hp₂, hg₂⟩ := hg
    let sL (v : ι₁ → K) : MvPolynomial (ι₁ ⊕ ι₂) K →ₐ[K] MvPolynomial ι₂ K :=
      aeval (Sum.elim (fun i ↦ MvPolynomial.C (v i)) MvPolynomial.X)
    let sR (w : ι₂ → K) : MvPolynomial (ι₁ ⊕ ι₂) K →ₐ[K] MvPolynomial ι₁ K :=
      aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (w j)))
    have hprod : sR (p₁ ∘ Sum.inr) f * sR (p₂ ∘ Sum.inr) g ∈ MvPolynomial.vanishingIdeal K V :=
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ by
        rw [aeval_eq_eval, map_mul, eval_specR, eval_specR]
        have hWfg : sL v f * sL v g ∈ MvPolynomial.vanishingIdeal K W := by
          rw [← map_mul, MvPolynomial.mem_vanishingIdeal_iff]; intro w hw
          rw [aeval_eq_eval, eval_specL]
          exact MvPolynomial.mem_vanishingIdeal_iff.mp hfg (Sum.elim v w) ⟨hv, hw⟩
        rcases hW.mem_or_mem hWfg with hWf | hWg
        · have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hWf (p₁ ∘ Sum.inr) hp₁.2
          rw [aeval_eq_eval, eval_specL] at h0; rw [h0, zero_mul]
        · have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hWg (p₂ ∘ Sum.inr) hp₂.2
          rw [aeval_eq_eval, eval_specL] at h0; rw [h0, mul_zero]
    rcases hV.mem_or_mem hprod with hVf | hVg
    · have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hVf (p₁ ∘ Sum.inl) hp₁.1
      rw [aeval_eq_eval, eval_specR, Sum.elim_comp_inl_inr] at h0
      exact hf₁ (by simpa [aeval_eq_eval] using h0)
    · have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hVg (p₂ ∘ Sum.inl) hp₂.1
      rw [aeval_eq_eval, eval_specR, Sum.elim_comp_inl_inr] at h0
      exact hg₂ (by simpa [aeval_eq_eval] using h0)

/-- If `C ⊆ (ι → K)` has a prime vanishing ideal, then for every `k : ℕ`, the `k`-fold power
`C^k ⊆ (Fin k × ι → K)` has a prime vanishing ideal. -/
theorem MvPolynomial.isPrime_vanishingIdeal_piFin {C : Set (ι → K)}
    (hC : (MvPolynomial.vanishingIdeal K C).IsPrime) (k : ℕ) :
    (MvPolynomial.vanishingIdeal K
      {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ C}).IsPrime := by
  induction k with
  | zero =>
    have hbot : MvPolynomial.vanishingIdeal K
        {p : Fin 0 × ι → K | ∀ r : Fin 0, (fun i ↦ p (r, i)) ∈ C} = ⊥ :=
      eq_bot_iff.mpr fun f hf ↦ by
        have hCeq := MvPolynomial.eq_C_of_isEmpty f
        have h0 : MvPolynomial.eval (fun p : Fin 0 × ι ↦ p.1.elim0) f = 0 := by
          simpa [aeval_eq_eval] using
            MvPolynomial.mem_vanishingIdeal_iff.mp hf (fun p ↦ p.1.elim0) (fun r ↦ r.elim0)
        rw [hCeq, eval_C] at h0; exact Ideal.mem_bot.mpr (by rw [hCeq, h0, map_zero])
    exact hbot ▸ Ideal.isPrime_bot
  | succ k ih =>
    exact (vanishingIdeal_piFin_succ_eq_comap C k) ▸
      (MvPolynomial.isPrime_vanishingIdeal_prod ih hC).comap _

/-- The vanishing ideal of the `k`-fold Cartesian power of the Zariski closure of `C` equals the
vanishing ideal of the `k`-fold Cartesian power of `C`. -/
theorem MvPolynomial.vanishingIdeal_piFin_zariskiClosure (C : Set (ι → K)) (k : ℕ) :
    MvPolynomial.vanishingIdeal K
        {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ MvPolynomial.zariskiClosure K C} =
      MvPolynomial.vanishingIdeal K
        {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ C} := by
  induction k with
  | zero => congr 1; ext p; simp
  | succ k ih =>
    let S₁ : Set (Fin k × ι → K) := {p | ∀ r, (fun i ↦ p (r, i)) ∈ C}
    rw [vanishingIdeal_piFin_succ_eq_comap, vanishingIdeal_piFin_succ_eq_comap]; congr 1
    change MvPolynomial.vanishingIdeal K _ =
      MvPolynomial.vanishingIdeal K {q | (q ∘ Sum.inl) ∈ S₁ ∧ (q ∘ Sum.inr) ∈ C}
    rw [← vanishingIdeal_prod_zariskiClosure S₁ C]
    refine le_antisymm (MvPolynomial.vanishingIdeal_anti_mono fun q hq ↦ ⟨?_, hq.2⟩)
      (MvPolynomial.vanishingIdeal_anti_mono fun q hq ↦ ⟨?_, hq.2⟩)
    · intro r; exact MvPolynomial.mem_zariskiClosure_iff.mpr fun g hg ↦ by
        have h2 := MvPolynomial.mem_zariskiClosure_iff.mp hq.1 (rename (fun i ↦ (r, i)) g)
          (fun p hp ↦ by rw [aeval_eq_eval, eval_rename]; exact hg _ (hp r))
        simpa [aeval_eq_eval, eval_rename, Function.comp_def] using h2
    · exact MvPolynomial.mem_zariskiClosure_iff.mpr fun g hg ↦
        MvPolynomial.mem_vanishingIdeal_iff.mp
          (ih.symm ▸ (MvPolynomial.mem_vanishingIdeal_iff.mpr hg :
            g ∈ MvPolynomial.vanishingIdeal K S₁)) _ hq.1

/-- The vanishing ideal of the affine cone of `secantVariety k X` is the comap of the vanishing
ideal of `(affineCone X)^k` along the coordinatewise addition algebra homomorphism. -/
theorem Projectivization.vanishingIdeal_affineCone_secantVariety_eq_comap
    (X : Set (ℙ K (ι → K))) (k : ℕ) :
    MvPolynomial.vanishingIdeal K
        (Projectivization.affineCone (Projectivization.secantVariety k X)) =
      Ideal.comap
        (aeval (fun i : ι ↦
          ∑ r : Fin k, (MvPolynomial.X (r, i) : MvPolynomial (Fin k × ι) K))).toRingHom
        (MvPolynomial.vanishingIdeal K
          {p : Fin k × ι → K |
            ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ Projectivization.affineCone X}) := by
  ext f
  rw [Projectivization.secantVariety_def, Projectivization.affineCone_projZariskiClosure,
    MvPolynomial.vanishingIdeal_zariskiClosure,
    Projectivization.affineCone_secantLocus_eq_range_sum]
  simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, aeval_eq_eval,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_aeval_eq_eval]
  refine ⟨fun hf p hp ↦ ?_, fun hf _ ⟨v, hv, h⟩ ↦ h ▸ ?_⟩
  · exact (show (fun i : ι ↦ MvPolynomial.eval p (∑ r : Fin k, MvPolynomial.X (r, i))) =
      ∑ r : Fin k, fun i : ι ↦ p (r, i) by ext i; simp [Finset.sum_apply]) ▸
      hf _ ⟨fun r i ↦ p (r, i), hp, rfl⟩
  · exact (show (fun i : ι ↦ MvPolynomial.eval (Function.uncurry v)
        (∑ r : Fin k, MvPolynomial.X (r, i))) = ∑ r : Fin k, v r by
      ext i; simp [Finset.sum_apply]) ▸ hf (Function.uncurry v) hv

namespace Projectivization

/-- If `X ⊆ ℙ K (ι → K)` is irreducible (prime affine-cone vanishing ideal), then so is every
higher secant variety `secantVariety k X`. -/
theorem isPrime_vanishingIdeal_affineCone_secantVariety {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (k : ℕ) :
    (MvPolynomial.vanishingIdeal K (affineCone (secantVariety k X))).IsPrime :=
  (Projectivization.vanishingIdeal_affineCone_secantVariety_eq_comap X k) ▸
    (MvPolynomial.isPrime_vanishingIdeal_piFin hirr k).comap _

/-- Bridge from dense polynomial cone parametrizations to irreducibility: over an infinite field,
any `X` whose affine cone closure is the Zariski closure of `{t • ψ(u)}` has a prime affine-cone
vanishing ideal. -/
theorem isPrime_vanishingIdeal_affineCone_of_param {σ : Type*} [Infinite K]
    {X : Set (ℙ K (ι → K))} {ψ : ι → MvPolynomial σ K}
    (hparam : affineCone (projZariskiClosure X) = MvPolynomial.zariskiClosure K
      (Set.range fun tu : K × (σ → K) ↦ fun i ↦ tu.1 * MvPolynomial.eval tu.2 (ψ i))) :
    (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime := by
  let p : ι → MvPolynomial (Option σ) K := fun i ↦ MvPolynomial.X none * rename some (ψ i)
  have himg : MvPolynomial.polyImage p =
      Set.range fun tu : K × (σ → K) ↦ fun i ↦ tu.1 * MvPolynomial.eval tu.2 (ψ i) := by
    ext y; rw [MvPolynomial.mem_polyImage_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(x none, fun j ↦ x (some j)),
        hx ▸ by ext i; simp [p, eval_rename, Function.comp_def]⟩,
      fun ⟨⟨t, u⟩, hy⟩ ↦ ⟨Option.elim' t u,
        hy ▸ by ext i; simp [p, eval_rename, Function.comp_def]⟩⟩
  rw [← vanishingIdeal_affineCone_projZariskiClosure, hparam,
    MvPolynomial.vanishingIdeal_zariskiClosure, ← himg,
    MvPolynomial.vanishingIdeal_polyImage_eq_ker_aeval]
  exact RingHom.ker_isPrime _

end Projectivization

private lemma algebraicIndependent_prod_quotient {V : Set (ι₁ → K)} {W : Set (ι₂ → K)}
    {α₁ α₂ : Type*} {e₁ : α₁ → ι₁} {e₂ : α₂ → ι₂}
    (h₁ : AlgebraicIndependent K (fun a : α₁ ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K V) (MvPolynomial.X (e₁ a))))
    (h₂ : AlgebraicIndependent K (fun a : α₂ ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K W) (MvPolynomial.X (e₂ a)))) :
    AlgebraicIndependent K (fun s : α₁ ⊕ α₂ ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K
        {p : ι₁ ⊕ ι₂ → K | (p ∘ Sum.inl) ∈ V ∧ (p ∘ Sum.inr) ∈ W})
        (MvPolynomial.X (Sum.map e₁ e₂ s))) := by
  let I_V := MvPolynomial.vanishingIdeal K V; let I_W := MvPolynomial.vanishingIdeal K W
  let I_P := MvPolynomial.vanishingIdeal K {p : ι₁ ⊕ ι₂ → K | (p ∘ Sum.inl) ∈ V ∧ (p ∘ Sum.inr) ∈ W}
  rw [algebraicIndependent_iff]; intro Q hQ
  have hQ_mem : aeval (fun s : α₁ ⊕ α₂ ↦
      (MvPolynomial.X (Sum.map e₁ e₂ s) : MvPolynomial (ι₁ ⊕ ι₂) K)) Q ∈ I_P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; change Ideal.Quotient.mkₐ K I_P _ = 0
    rw [← AlgHom.comp_apply, comp_aeval]; exact hQ
  let Q' := MvPolynomial.sumRingEquiv K α₂ α₁ (MvPolynomial.rename (Equiv.sumComm α₁ α₂) Q)
  have hQ'_zero : Q' = 0 := by
    ext m₂ m₁; change (Q'.coeff m₂).coeff m₁ = 0
    have hcoeff : aeval (fun a : α₁ ↦ (MvPolynomial.X (e₁ a) : MvPolynomial ι₁ K))
        (Q'.coeff m₂) ∈ I_V := MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ by
      let ev₁ : MvPolynomial α₁ K →+* K := (MvPolynomial.eval v).comp
        (aeval (fun a : α₁ ↦ (MvPolynomial.X (e₁ a) : MvPolynomial ι₁ K))).toRingHom
      let Qv : MvPolynomial α₂ K := MvPolynomial.map ev₁ Q'
      have hev₁ : ev₁ = MvPolynomial.eval (v ∘ e₁) := by ext c <;> simp [ev₁]
      have hQv0 : Qv = 0 := h₂.eq_zero_of_aeval_eq_zero Qv <| by
        have hc := AlgHom.congr_fun (comp_aeval
          (fun a : α₂ ↦ (MvPolynomial.X (e₂ a) : MvPolynomial ι₂ K)) (Ideal.Quotient.mkₐ K I_W)) Qv
        rw [AlgHom.comp_apply] at hc
        rw [← hc, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
          MvPolynomial.mem_vanishingIdeal_iff]
        intro w hw
        have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hQ_mem (Sum.elim v w) ⟨hv, hw⟩
        rw [aeval_eq_eval, eval_aeval_eq_eval] at h0 ⊢
        have heq : MvPolynomial.eval (w ∘ e₂) Qv =
            MvPolynomial.eval (fun s : α₁ ⊕ α₂ ↦ Sum.elim v w (Sum.map e₁ e₂ s)) Q := by
          rw [show Qv = MvPolynomial.map (MvPolynomial.eval (v ∘ e₁)) Q' from hev₁ ▸ rfl,
            eval_map, eval₂_sumRingEquiv, eval_rename]
          exact congrArg (fun x ↦ MvPolynomial.eval x Q) (by ext (a | b) <;> simp)
        simp only [eval_X] at h0 ⊢; exact heq.trans h0
      simpa [Qv, coeff_map, ev₁, aeval_eq_eval] using
        congrArg (fun p : MvPolynomial α₂ K ↦ p.coeff m₂) hQv0
    have hQ'm0 : Q'.coeff m₂ = 0 := h₁.eq_zero_of_aeval_eq_zero (Q'.coeff m₂) <| by
      have hc := AlgHom.congr_fun (comp_aeval
        (fun a : α₁ ↦ (MvPolynomial.X (e₁ a) : MvPolynomial ι₁ K)) (Ideal.Quotient.mkₐ K I_V))
        (Q'.coeff m₂)
      rw [AlgHom.comp_apply] at hc
      rw [← hc, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hcoeff
    simp [hQ'm0]
  exact (MvPolynomial.renameEquiv K (Equiv.sumComm α₁ α₂)).injective
    ((MvPolynomial.sumRingEquiv K α₂ α₁).injective (by simpa [Q'] using hQ'_zero))

/-- Coordinatewise algebraic independence in the coordinate ring of `C` lifts to `Fin k × α`
in the coordinate ring of the `k`-fold Cartesian power `C^k`. -/
theorem MvPolynomial.algebraicIndependent_piFin_quotient {C : Set (ι → K)} {α : Type*} {e : α → ι}
    (hS : AlgebraicIndependent K (fun a : α ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K C) (MvPolynomial.X (e a)))) (k : ℕ) :
    AlgebraicIndependent K (fun p : Fin k × α ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K
        {q : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ q (r, i)) ∈ C})
        (MvPolynomial.X (p.1, e p.2))) := by
  induction k with
  | zero =>
    rw [algebraicIndependent_iff]; intro Q hQ
    have hCeq := MvPolynomial.eq_C_of_isEmpty Q; rw [hCeq, aeval_C] at hQ
    let I0 := MvPolynomial.vanishingIdeal K
      {q : Fin 0 × ι → K | ∀ r : Fin 0, (fun i ↦ q (r, i)) ∈ C}
    have : Nontrivial (MvPolynomial (Fin 0 × ι) K ⧸ I0) :=
      Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
        simpa using MvPolynomial.mem_vanishingIdeal_iff.mp
          (htop.symm ▸ Submodule.mem_top : (1 : MvPolynomial (Fin 0 × ι) K) ∈ I0)
          (fun p : Fin 0 × ι ↦ p.1.elim0) (fun r : Fin 0 ↦ r.elim0)
    have hc0 : Q.coeff 0 = 0 :=
      (algebraMap K (MvPolynomial (Fin 0 × ι) K ⧸ I0)).injective (by simpa using hQ)
    rw [hCeq, hc0, map_zero]
  | succ k ih =>
    let eqι := piFinSuccEquiv ι k; let eqα := piFinSuccEquiv α k
    let I_prod := MvPolynomial.vanishingIdeal K {q : (Fin k × ι) ⊕ ι → K |
      (∀ r : Fin k, (fun i ↦ q (Sum.inl (r, i))) ∈ C) ∧ (fun i ↦ q (Sum.inr i)) ∈ C}
    let I_succ := MvPolynomial.vanishingIdeal K
      {q : Fin (k + 1) × ι → K | ∀ r : Fin (k + 1), (fun i ↦ q (r, i)) ∈ C}
    have hmap : I_succ = Ideal.map (MvPolynomial.renameEquiv K eqι) I_prod := by
      ext f; rw [Ideal.mem_map_iff_of_surjective _ (MvPolynomial.renameEquiv K eqι).surjective]
      dsimp only [I_succ, I_prod]; rw [vanishingIdeal_piFin_succ_eq_comap]
      exact ⟨fun hf ↦ ⟨MvPolynomial.rename eqι.symm f, hf, by simp⟩,
        fun ⟨g, hg, hgf⟩ ↦ by simpa [← hgf, eqι] using hg⟩
    let eqv := Ideal.quotientEquivAlg I_prod I_succ (MvPolynomial.renameEquiv K eqι) hmap
    have hind := ((algebraicIndependent_prod_quotient ih hS).map' (f := eqv.toAlgHom)
      eqv.injective).comp eqα.symm eqα.symm.injective
    have hfun : (fun p : Fin (k + 1) × α ↦ eqv ((Ideal.Quotient.mkₐ K I_prod)
        (MvPolynomial.X (Sum.map (fun p : Fin k × α ↦ (p.1, e p.2)) e (eqα.symm p))))) =
        fun p : Fin (k + 1) × α ↦ Ideal.Quotient.mkₐ K I_succ (MvPolynomial.X (p.1, e p.2)) := by
      ext ⟨r, a⟩; refine Fin.lastCases ?_ ?_ r <;>
        simp [eqv, eqα, eqι, piFinSuccEquiv, Ideal.quotientEquivAlg]
    exact hfun ▸ hind

/-- Every prime quotient `MvPolynomial ι K ⧸ I` admits a finite subset `S ⊆ ι` of coordinates
of cardinality `ringKrullDim (MvPolynomial ι K ⧸ I)` forming a transcendence basis over `K`. -/
theorem MvPolynomial.exists_finset_transcendenceBasis_quotient [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    [I.IsPrime] :
    ∃ S : Finset ι,
      S.card = ((ringKrullDim (MvPolynomial ι K ⧸ I)).unbotD 0).toNat ∧
      AlgebraicIndependent K (fun s : (S : Set ι) ↦
        Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)) ∧
      Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun s : (S : Set ι) ↦
        Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1))) (MvPolynomial ι K ⧸ I) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι; let A := MvPolynomial ι K ⧸ I
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have hgenA : Algebra.adjoin K (Set.range fun i : ι ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X i)) =
      ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mkₐ K I f =
        aeval (fun i : ι ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X i)) f := by
      simpa [Function.comp_def] using AlgHom.congr_fun (aeval_unique (Ideal.Quotient.mkₐ K I)) f
    change Ideal.Quotient.mkₐ K I f ∈ _; rw [h1, ← MvPolynomial.aeval_range]; exact ⟨f, rfl⟩
  have : Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range fun i : ι ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X i))) A :=
    Algebra.isAlgebraic_iff.mpr fun x _ ↦
      isAlgebraic_algebraMap (⟨x, hgenA.symm ▸ trivial⟩ : Algebra.adjoin K _)
  obtain ⟨t, ht_sub, ht_basis⟩ := exists_isTranscendenceBasis_subset (R := K)
    (Set.range fun i : ι ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X i))
  let _ : Fintype t := ((Set.finite_range _).subset ht_sub).fintype
  choose e he using fun a : t ↦ ht_sub a.2
  have he_inj : Injective e := fun a b hab ↦
    Subtype.ext ((he a).symm.trans (by rw [hab]; exact he b))
  let S : Finset ι := Finset.univ.image e
  have hS_card : S.card = ((ringKrullDim A).unbotD 0).toNat := by
    have hcard_t : Fintype.card t = (Algebra.trdeg K A).toNat := by
      simpa [Cardinal.mk_fintype] using congrArg Cardinal.toNat ht_basis.lift_cardinalMk_eq_trdeg
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, hcard_t,
      TauCeti.ringKrullDim_eq_toNat_trdeg K A]; simp
  let eS : t ≃ (S : Set ι) :=
    Equiv.ofBijective (fun a ↦ ⟨e a, Finset.mem_image_of_mem e (Finset.mem_univ a)⟩)
      ⟨fun _ _ h ↦ he_inj (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨a, rfl⟩⟩
  have hfun : (fun s : (S : Set ι) ↦ (eS.symm s).1) =
      fun s : (S : Set ι) ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1) := by
    ext s; rw [← he (eS.symm s)]
    exact congrArg (fun i ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X i))
      (congrArg Subtype.val (eS.apply_symm_apply s))
  have hrange : Set.range (fun s : (S : Set ι) ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)) =
      Set.range (Subtype.val : t → A) := by
    ext x; exact ⟨fun ⟨⟨i, hi⟩, h⟩ ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨a, h ▸ (he a).symm⟩,
      fun ⟨a, h⟩ ↦ ⟨⟨e a, Finset.mem_image_of_mem e (Finset.mem_univ a)⟩, h ▸ he a⟩⟩
  exact ⟨S, hS_card, hfun ▸ ht_basis.1.comp eS.symm eS.symm.injective,
    hrange ▸ ht_basis.isAlgebraic⟩

private lemma piFin_coord_isIntegral_of_transcendenceBasis {C : Set (ι → K)}
    (hC0 : C.Nonempty) (hC : (MvPolynomial.vanishingIdeal K C).IsPrime) {S : Finset ι}
    (hS_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun s : (S : Set ι) ↦
      Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K C) (MvPolynomial.X s.1)))
      (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K C)) (k : ℕ) (p : Fin k × ι) :
    let Ik := MvPolynomial.vanishingIdeal K {q : Fin k × ι → K | ∀ r, (fun i ↦ q (r, i)) ∈ C}
    let _ : Ik.IsPrime := MvPolynomial.isPrime_vanishingIdeal_piFin hC k
    let Ak := MvPolynomial (Fin k × ι) K ⧸ Ik
    let Lk := FractionRing Ak
    let Ek : IntermediateField K Lk := IntermediateField.adjoin K
      (Set.range fun q : Fin k × (S : Set ι) ↦
        algebraMap Ak Lk (Ideal.Quotient.mkₐ K Ik (MvPolynomial.X (q.1, q.2.1))))
    IsIntegral Ek (algebraMap Ak Lk (Ideal.Quotient.mkₐ K Ik (MvPolynomial.X p))) := by
  classical
  intro Ik _ Ak Lk Ek; rcases p with ⟨r, i⟩
  let I := MvPolynomial.vanishingIdeal K C; let A := MvPolynomial ι K ⧸ I; have : I.IsPrime := hC
  obtain ⟨c₀, hc₀⟩ := hC0
  let ιr : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin k × ι) K := rename fun j ↦ (r, j)
  have hcomap : Ideal.comap ιr.toRingHom Ik = I := by
    ext f; rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff,
      MvPolynomial.mem_vanishingIdeal_iff]
    refine ⟨fun hf v hv ↦ ?_, fun hf q hq ↦ by
      rw [aeval_eq_eval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename]
      simpa [aeval_eq_eval, Function.comp_def] using hf (fun j ↦ q (r, j)) (hq r)⟩
    let q : Fin k × ι → K := fun p ↦ if p.1 = r then v p.2 else c₀ p.2
    have h0 := hf q fun r' ↦ by
      by_cases hr : r' = r
      · subst hr; simpa [q] using hv
      · simpa [q, hr] using hc₀
    rw [aeval_eq_eval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename] at h0
    rw [aeval_eq_eval, ← show q ∘ (fun j ↦ (r, j)) = v by ext j; simp [q]]; exact h0
  let jr : A →ₐ[K] Ak := Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K Ik).comp ιr) fun f hf ↦ by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_comap (f := ιr.toRingHom)).mp (hcomap.symm ▸ hf)
  have hjr_X : ∀ j : ι, jr (Ideal.Quotient.mkₐ K I (MvPolynomial.X j)) =
      Ideal.Quotient.mkₐ K Ik (MvPolynomial.X (r, j)) := fun j ↦ by
    change ((Ideal.Quotient.mkₐ K Ik).comp ιr) (MvPolynomial.X j) = _; simp [ιr]
  have hjr_inj : Injective jr := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hcomap, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  have hres := isIntegral_of_isAlgebraic_adjoin_map
    (Set.range fun s : (S : Set ι) ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)) Ek
    ((IsScalarTower.toAlgHom K Ak Lk).comp jr) ((IsFractionRing.injective Ak Lk).comp hjr_inj)
    (fun _ ⟨s, hs⟩ ↦ hs ▸ by
      change algebraMap Ak Lk (jr _) ∈ Ek; rw [hjr_X]
      exact IntermediateField.subset_adjoin K _ ⟨(r, s), rfl⟩)
    (hS_alg.isAlgebraic (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)))
  simpa only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hjr_X] using hres

private lemma ringKrullDim_quotient_piFin_eq_mul [Finite ι] {C : Set (ι → K)} (hC0 : C.Nonempty)
    (hC : (MvPolynomial.vanishingIdeal K C).IsPrime) (k : ℕ) :
    ringKrullDim (MvPolynomial (Fin k × ι) K ⧸
      MvPolynomial.vanishingIdeal K {p : Fin k × ι → K | ∀ r : Fin k, (fun i ↦ p (r, i)) ∈ C}) =
      (k * ((ringKrullDim (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K C)).unbotD 0).toNat :
        WithBot ℕ∞) := by
  let I := MvPolynomial.vanishingIdeal K C
  let Ik := MvPolynomial.vanishingIdeal K {p : Fin k × ι → K | ∀ r, (fun i ↦ p (r, i)) ∈ C}
  let Ak := MvPolynomial (Fin k × ι) K ⧸ Ik; let Lk := FractionRing Ak
  have : I.IsPrime := hC; have : Ik.IsPrime := MvPolynomial.isPrime_vanishingIdeal_piFin hC k
  have : Algebra.FiniteType K Ak :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K Ik) Ideal.Quotient.mk_surjective
  obtain ⟨S, hS_card, hS_ind, hS_alg⟩ :=
    MvPolynomial.exists_finset_transcendenceBasis_quotient (K := K) (I := I)
  let y : Fin k × (S : Set ι) → Lk :=
    fun p ↦ algebraMap Ak Lk (Ideal.Quotient.mkₐ K Ik (MvPolynomial.X (p.1, p.2.1)))
  have hy_ind : AlgebraicIndependent K y :=
    (MvPolynomial.algebraicIndependent_piFin_quotient hS_ind k).map'
      (f := IsScalarTower.toAlgHom K Ak Lk) (IsFractionRing.injective Ak Lk)
  let Ek : IntermediateField K Lk := IntermediateField.adjoin K (Set.range y)
  have : FiniteDimensional Ek Lk := finiteDimensional_fractionRing_quotient Ik Ek fun p ↦
    piFin_coord_isIntegral_of_transcendenceBasis hC0 hC hS_alg k p
  have : Algebra.IsAlgebraic Ek Lk := Algebra.IsAlgebraic.of_finite Ek Lk
  have htr_Ek : Algebra.trdeg K Ek = ((k * S.card : ℕ) : Cardinal) := by
    let R := MvPolynomial (Fin k × (S : Set ι)) K
    have : Algebra.IsAlgebraic R (FractionRing R) :=
      IsLocalization.isAlgebraic (FractionRing R) (nonZeroDivisors R)
    have h1 := lift_trdeg_add_eq K R (FractionRing R)
    rw [trdeg_eq_zero (R := R) (A := FractionRing R), Cardinal.lift_zero, add_zero] at h1
    obtain ⟨eFE, _⟩ := exists_intermediateFieldAdjoinEquivFractionRing y hy_ind
    rw [← eFE.trdeg_eq, ← Cardinal.lift_inj.mp h1, MvPolynomial.trdeg_of_isDomain]
    simp [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_fin]
  have htr_Lk : Algebra.trdeg K Lk = ((k * S.card : ℕ) : Cardinal) := by
    have h := lift_trdeg_add_eq K Ek Lk
    rw [trdeg_eq_zero (R := Ek) (A := Lk), Cardinal.lift_zero, add_zero, htr_Ek] at h
    exact Cardinal.lift_inj.mp h.symm
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K Ak Lk, htr_Lk,
    Cardinal.toNat_natCast, hS_card]; norm_cast

namespace Projectivization

/-- For an irreducible projective variety `X ⊆ ℙ K (ι → K)` over any field `K`,
`affineConeDim K (secantVariety k X) ≤ k * affineConeDim K X`. -/
theorem affineConeDim_secantVariety_le_mul [Finite ι] {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime) (k : ℕ) :
    affineConeDim K (secantVariety k X) ≤ k * affineConeDim K X := by
  let Ik := MvPolynomial.vanishingIdeal K
    {p : Fin k × ι → K | ∀ r, (fun i ↦ p (r, i)) ∈ affineCone X}
  let ID := MvPolynomial.vanishingIdeal K (affineCone (secantVariety k X))
  let α : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin k × ι) K :=
    aeval fun i : ι ↦ ∑ r : Fin k, MvPolynomial.X (r, i)
  have hcomap : ID = Ideal.comap α.toRingHom Ik :=
    Projectivization.vanishingIdeal_affineCone_secantVariety_eq_comap X k
  let B := MvPolynomial ι K ⧸ ID; let Ak := MvPolynomial (Fin k × ι) K ⧸ Ik
  have : ID.IsPrime := isPrime_vanishingIdeal_affineCone_secantVariety hirr k
  have : Ik.IsPrime := MvPolynomial.isPrime_vanishingIdeal_piFin hirr k
  have : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K ID) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K Ak :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K Ik) Ideal.Quotient.mk_surjective
  let φ : B →ₐ[K] Ak := Ideal.Quotient.liftₐ ID ((Ideal.Quotient.mkₐ K Ik).comp α) fun f hf ↦ by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_comap (f := α.toRingHom)).mp (hcomap ▸ hf)
  have hφ_inj : Injective φ := (injective_iff_map_eq_zero _).mpr fun b hb ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq_zero_iff_mem, hcomap, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact hb
  let _ : Algebra B Ak := φ.toRingHom.toAlgebra
  have : IsScalarTower K B Ak := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : FaithfulSMul B Ak := (faithfulSMul_iff_algebraMap_injective B Ak).mpr hφ_inj
  have hle_toNat : (Algebra.trdeg K B).toNat ≤ (Algebra.trdeg K Ak).toNat :=
    Cardinal.toNat_le_toNat
      (Cardinal.lift_le.mp <| by rw [← lift_trdeg_add_eq K B Ak]; exact le_self_add)
      (trdeg_lt_aleph0_of_finiteType (R := K) (S := Ak))
  have hD_eq : affineConeDim K (secantVariety k X) = (Algebra.trdeg K B).toNat := by
    exact_mod_cast (ringKrullDim_quotient_vanishingIdeal_affineCone (K := K)
      (secantVariety k X)).symm.trans (TauCeti.ringKrullDim_eq_toNat_trdeg K B)
  have hAk_eq : (Algebra.trdeg K Ak).toNat = k * affineConeDim K X := by
    rw [affineConeDim_def]
    exact_mod_cast (TauCeti.ringKrullDim_eq_toNat_trdeg K Ak).symm.trans
      (ringKrullDim_quotient_piFin_eq_mul ⟨0, zero_mem_affineCone X⟩ hirr k)
  omega

/-- **Expected Secant Dimension Upper Bound (General Irreducible Variety)**: over an infinite field
`K`, any nonempty irreducible projective variety `X ⊆ ℙ K (ι → K)` satisfies
`projDim K (secantVariety k X) ≤ expectedSecantDim (Fintype.card ι - 1) (projDim K X) k`. -/
theorem projDim_secantVariety_le_expectedSecantDim_of_isPrime [Infinite K] [Fintype ι]
    {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime)
    (hX : X.Nonempty) (k : ℕ) :
    projDim K (secantVariety k X) ≤
      expectedSecantDim (Fintype.card ι - 1) (projDim K X) k := by
  rw [expectedSecantDim_def, le_min_iff]
  refine ⟨?_, projDim_le_card_sub_one _⟩
  have hmul := affineConeDim_secantVariety_le_mul hirr k
  have hadd := projDim_add_one_eq_affineConeDim hX
  rw [projDim_def]
  have h1 : k * affineConeDim K X = k * projDim K X + k := by rw [← hadd]; ring
  omega

end Projectivization

end IrreducibilityAndProducts

/-! ### Section 2: Derivations on function fields, generic smoothness, and local tangent bases -/

section GenericSmoothnessAndLocalBases

private lemma exists_differential_fractionRing {R Q : Type*} [CommRing R] [IsDomain R]
    [Field Q] [Algebra R Q] [IsFractionRing R Q] (d : R → R)
    (hd_add : ∀ x y, d (x + y) = d x + d y)
    (hd_mul : ∀ x y, d (x * y) = x * d y + y * d x) :
    ∃ inst : Differential Q,
      ∀ a : R, @Differential.deriv Q _ inst (algebraMap R Q a) = algebraMap R Q (d a) := by
  let j := algebraMap R Q
  have hd_one : d 1 = 0 := by
    have h := hd_mul 1 1; rw [one_mul, one_mul] at h; simpa using congrArg (· - d 1) h.symm
  have hd_zsmul : ∀ (n : ℤ) (a : R), d (n • a) = n • d a :=
    fun n a ↦ map_zsmul (AddMonoidHom.mk' d hd_add) n a
  have hj_ne : ∀ b : nonZeroDivisors R, j b ≠ 0 :=
    fun b ↦ IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hwd : ∀ (a₁ a₂ : R) (b₁ b₂ : nonZeroDivisors R), j b₂ * j a₁ = j b₁ * j a₂ →
      (j b₁ * j (d a₁) - j a₁ * j (d b₁)) / j b₁ ^ 2 =
        (j b₂ * j (d a₂) - j a₂ * j (d b₂)) / j b₂ ^ 2 := fun a₁ a₂ b₁ b₂ heq ↦ by
    have hab : (b₂ : R) * a₁ = (b₁ : R) * a₂ :=
      IsFractionRing.injective R Q (by simpa [j, map_mul] using heq)
    have h2 : j b₂ * j (d a₁) + j a₁ * j (d b₂) = j b₁ * j (d a₂) + j a₂ * j (d b₁) := by
      have hdab := congrArg d hab; rw [hd_mul, hd_mul] at hdab
      simpa [j, map_add, map_mul, mul_comm] using congrArg j hdab
    have hb₁ : j b₁ ≠ 0 := hj_ne b₁; have hb₂ : j b₂ ≠ 0 := hj_ne b₂
    field_simp [hb₁, hb₂]
    linear_combination j b₁ * j b₂ * h2 + (j b₁ * j (d b₂) + j b₂ * j (d b₁)) * (-heq)
  let f : Q → Q := fun x ↦
    let p := (IsLocalization.surj (nonZeroDivisors R) x).choose
    (j p.2 * j (d p.1) - j p.1 * j (d p.2)) / j p.2 ^ 2
  have hf_eq : ∀ (x : Q) (a : R) (b : nonZeroDivisors R), x * j b = j a →
      f x = (j b * j (d a) - j a * j (d b)) / j b ^ 2 := fun x a b hxb ↦ by
    let p := (IsLocalization.surj (nonZeroDivisors R) x).choose
    have hp : x * j p.2 = j p.1 := (IsLocalization.surj (nonZeroDivisors R) x).choose_spec
    exact hwd p.1 a p.2 b (by linear_combination -j b * hp + j p.2 * hxb)
  refine ⟨⟨{
    toFun := f
    map_add' := fun x y ↦ by
      obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors R) x
      obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors R) y
      have hsum : (x + y) * j ↑(b₁ * b₂) = j (a₁ * b₂ + a₂ * b₁) := by
        simp only [j, Submonoid.coe_mul, map_add, map_mul]
        linear_combination j b₂ * h₁ + j b₁ * h₂
      rw [hf_eq _ _ (b₁ * b₂) hsum, hf_eq _ _ _ h₁, hf_eq _ _ _ h₂]
      have hb₁ : j b₁ ≠ 0 := hj_ne b₁; have hb₂ : j b₂ ≠ 0 := hj_ne b₂
      simp only [j, Submonoid.coe_mul, hd_add, hd_mul, map_add, map_mul]
      field_simp [hb₁, hb₂]; ring
    map_smul' := fun n x ↦ by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
      have hsm : (n • x) * j b = j (n • a) := by
        simp only [j, zsmul_eq_mul, map_mul, map_intCast]; linear_combination (n : Q) * h
      rw [hf_eq _ _ _ hsm, hf_eq _ _ _ h, hd_zsmul]
      simp only [j, RingHom.id_apply, zsmul_eq_mul, map_mul, map_intCast]; ring
    map_one_eq_zero' := by change f 1 = 0; rw [hf_eq 1 1 1 (by simp [j])]; simp [j, hd_one]
    leibniz' := fun x y ↦ by
      change f (x * y) = x * f y + y * f x
      obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors R) x
      obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors R) y
      have hmul : (x * y) * j ↑(b₁ * b₂) = j (a₁ * a₂) := by
        simp only [j, Submonoid.coe_mul, map_mul]
        linear_combination (y * j b₂) * h₁ + j a₁ * h₂
      have hb₁ : j b₁ ≠ 0 := hj_ne b₁; have hb₂ : j b₂ ≠ 0 := hj_ne b₂
      rw [hf_eq _ _ (b₁ * b₂) hmul, hf_eq _ _ _ h₁, hf_eq _ _ _ h₂,
        eq_div_of_mul_eq hb₁ h₁, eq_div_of_mul_eq hb₂ h₂]
      simp only [j, Submonoid.coe_mul, hd_mul, map_add, map_mul]
      field_simp [hb₁, hb₂]; ring }⟩, fun a ↦ ?_⟩
  change f (j a) = j (d a)
  rw [hf_eq (j a) a 1 (by simp [j])]; simp [j, hd_one]

/-- Multivariate polynomial chain rule for a `ℤ`-derivation `D : Derivation ℤ L L` vanishing on
`K` and a `K`-algebra homomorphism `π : MvPolynomial ι K →ₐ[K] L`. -/
theorem MvPolynomial.deriv_chainRule {K ι L : Type*} [Field K] [Fintype ι] [Field L]
    [Algebra K L] (π : MvPolynomial ι K →ₐ[K] L) (D : Derivation ℤ L L)
    (hK : ∀ c : K, D (algebraMap K L c) = 0) (f : MvPolynomial ι K) :
    D (π f) = ∑ i : ι, π (pderiv i f) * D (π (MvPolynomial.X i)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [hK]
  | add _ _ ih₁ ih₂ => simp [map_add, add_mul, Finset.sum_add_distrib, ih₁, ih₂]
  | mul_X g k ih =>
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, ih, pderiv_X]
    have h1 : ∑ i : ι, π g * π ((Pi.single i (1 : MvPolynomial ι K) : ι → _) k) *
        D (π (MvPolynomial.X i)) = π g * D (π (MvPolynomial.X k)) := by
      rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h.symm])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp
    rw [Finset.mul_sum, ← h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- In characteristic zero, if `L / K(y)` is a finite extension over algebraically independent
elements `y : α → L`, then for each `a₀ : α` there exists a `K`-vanishing `ℤ`-derivation of `L`
sending `y a₀ ↦ 1` and `y a ↦ 0` for `a ≠ a₀`. -/
theorem Derivation.exists_extension_fractionRing_of_algebraicIndependent {K L α : Type*}
    [Field K] [CharZero K]
    [Field L] [Algebra K L] [DecidableEq α] (y : α → L) (hy_ind : AlgebraicIndependent K y)
    [FiniteDimensional (IntermediateField.adjoin K (Set.range y)) L] (a₀ : α) :
    ∃ D : Derivation ℤ L L,
      (∀ c : K, D (algebraMap K L c) = 0) ∧
      (∀ a : α, D (y a) = if a = a₀ then 1 else 0) := by
  let R := MvPolynomial α K; let F := FractionRing R
  let E : IntermediateField K L := IntermediateField.adjoin K (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  obtain ⟨eFE, heFE_X⟩ := exists_intermediateFieldAdjoinEquivFractionRing y hy_ind
  obtain ⟨instF, hF⟩ := exists_differential_fractionRing (R := R) (Q := F)
    (fun f : R ↦ pderiv a₀ f) (fun _ _ ↦ map_add _ _ _)
    (fun f g ↦ by rw [pderiv_mul]; ring)
  let _ : Differential F := instF
  let _ : Differential E := Differential.equiv eFE.toRingEquiv.symm
  let _ : Differential L := Differential.differentialFiniteDimensional E L
  have _ : DifferentialAlgebra E L := Differential.differentialAlgebraFiniteDimensional
  have heE : ∀ x : F, Differential.deriv (eFE x) = eFE (Differential.deriv x) := fun x ↦ by
    change eFE (Differential.deriv (eFE.symm (eFE x))) = eFE (Differential.deriv x)
    rw [eFE.symm_apply_apply]
  refine ⟨Differential.deriv, fun c ↦ ?_, fun a ↦ ?_⟩
  · have hc : algebraMap K L c = algebraMap E L (eFE (algebraMap R F (MvPolynomial.C c))) := by
      rw [show algebraMap R F (MvPolynomial.C c) = algebraMap K F c from rfl, eFE.commutes]; rfl
    rw [hc, DifferentialAlgebra.deriv_algebraMap, heE, hF]; simp
  · rw [← heFE_X a]
    change Differential.deriv (algebraMap E L (eFE (algebraMap R F (MvPolynomial.X a)))) = _
    rw [DifferentialAlgebra.deriv_algebraMap, heE, hF, pderiv_X]
    by_cases h : a = a₀ <;> simp [h]

/-- In characteristic zero, two `ℤ`-derivations on `L` that agree on an intermediate field `E`
with `[FiniteDimensional E L]` are equal on all of `L`. -/
theorem Derivation.eq_of_eq_on_intermediateField_of_finiteDimensional {K L : Type*}
    [Field K] [CharZero K]
    [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional E L]
    {D₁ D₂ : Derivation ℤ L L} (hE : ∀ x : E, D₁ x.1 = D₂ x.1) : D₁ = D₂ := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  ext x; let Δ : Derivation ℤ L L := D₁ - D₂
  have hΔE : Δ.compAlgebraMap E = 0 := by ext e; exact sub_eq_zero.mpr (hE e)
  have h0 := Derivation.apply_aeval_eq Δ x (minpoly E x)
  have hmc0 : (Δ.compAlgebraMap E).mapCoeffs (minpoly E x) = 0 := by rw [hΔE]; ext i; rfl
  rw [minpoly.aeval, map_zero, hmc0, map_zero, map_zero, zero_add, smul_eq_mul] at h0
  have hsep : Polynomial.aeval x (minpoly E x).derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable E x).aeval_derivative_ne_zero (minpoly.aeval E x)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hsep)

private lemma pderiv_eval₂_rename_notMem {K ι : Type*} [CommSemiring K] [DecidableEq ι]
    {S : Finset ι} {j k : ι} (hk : k ∉ S) (Q : Polynomial (MvPolynomial S K)) :
    pderiv k (Polynomial.eval₂ (rename (Subtype.val : S → ι)).toRingHom (MvPolynomial.X j) Q) =
      if k = j then Polynomial.eval₂ (rename (Subtype.val : S → ι)).toRingHom
        (MvPolynomial.X j) Q.derivative else 0 := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.eval₂_add, map_add, ih₁, ih₂, Polynomial.derivative_add, Polynomial.eval₂_add]
    split_ifs <;> simp
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
    have hc0 : pderiv k (rename (Subtype.val : S → ι) c) = 0 :=
      pderiv_rename_of_notMem_range (by rintro ⟨⟨s, hs⟩, rfl⟩; exact hk hs) c
    change pderiv k (rename (Subtype.val : S → ι) c * MvPolynomial.X j ^ m) = _
    rw [pderiv_mul, hc0, zero_mul, zero_add, Derivation.leibniz_pow, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul, mul_one,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast]; ring
    · simp [hkj]

private lemma exists_min_poly_notMem_deriv {K ι : Type*} [Field K] [CharZero K]
    {I : Ideal (MvPolynomial ι K)} {S : Finset ι}
    (hS_ind : AlgebraicIndependent K (fun s : S ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)))
    (hS_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun s : S ↦
      Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1))) (MvPolynomial ι K ⧸ I))
    (j : {i : ι // i ∉ S}) :
    ∃ P : MvPolynomial ι K, P ∈ I ∧ pderiv j.1 P ∉ I ∧
      ∀ k, k ∉ S → k ≠ j.1 → pderiv k P = 0 := by
  classical
  let A := MvPolynomial ι K ⧸ I
  let ren : MvPolynomial S K →ₐ[K] MvPolynomial ι K := rename Subtype.val
  let ιS : MvPolynomial S K →ₐ[K] A := (Ideal.Quotient.mkₐ K I).comp ren
  have hιS_eq : ιS = aeval (fun s : S ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)) :=
    MvPolynomial.algHom_ext fun s ↦ by simp [ιS, ren]
  have hιS_inj : Injective ιS := hιS_eq ▸ hS_ind
  let Pr : ℕ → Prop := fun m ↦ ∃ Q : Polynomial (MvPolynomial S K),
    Q ≠ 0 ∧ Q.natDegree = m ∧
    Polynomial.eval₂ ιS.toRingHom (Ideal.Quotient.mkₐ K I (MvPolynomial.X j.1)) Q = 0
  have hPr_ne : ∃ m, Pr m := by
    obtain ⟨Q₀, hQ₀0, hQ₀ev⟩ :=
      hS_alg.isAlgebraic (Ideal.Quotient.mkₐ K I (MvPolynomial.X j.1))
    let Q₁ := Q₀.map hS_ind.repr.toRingHom
    have hrepr_inj : Injective hS_ind.repr.toRingHom := fun a b hab ↦
      Subtype.ext <| by
        rw [← hS_ind.aeval_repr a, ← hS_ind.aeval_repr b]; exact congrArg _ hab
    have hQ₁0 : Q₁ ≠ 0 := fun hz ↦ hQ₀0 <|
      Polynomial.map_injective hS_ind.repr.toRingHom hrepr_inj
        (by rw [Polynomial.map_zero]; exact hz)
    refine ⟨Q₁.natDegree, Q₁, hQ₁0, rfl, ?_⟩
    have hcomp : ιS.toRingHom.comp hS_ind.repr.toRingHom =
        algebraMap (Algebra.adjoin K (Set.range fun s : S ↦
          Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1))) A := RingHom.ext fun c ↦ by
      change ιS (hS_ind.repr c) = c.1; rw [hιS_eq]; exact hS_ind.aeval_repr c
    rw [Polynomial.eval₂_map, hcomp]; exact hQ₀ev
  obtain ⟨Q, hQ0, hQdeg, hQev⟩ := Nat.find_spec hPr_ne
  have hdeg_pos : 0 < Q.natDegree := by
    by_contra h0
    have hQC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : Q.natDegree = 0)
    rw [hQC, Polynomial.eval₂_C] at hQev
    exact hQ0 (by rw [hQC, hιS_inj (hQev.trans (map_zero _).symm), map_zero])
  have hd_ne : Q.derivative ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun r ↦ r.coeff (Q.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg_pos,
      show ((Q.natDegree - 1 : ℕ) : MvPolynomial S K) + 1 = Q.natDegree by
        exact_mod_cast Nat.sub_add_cancel hdeg_pos, ← Polynomial.leadingCoeff] at hc
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
      (Nat.cast_ne_zero.mpr hdeg_pos.ne') hc
  have hQdev : Polynomial.eval₂ ιS.toRingHom (Ideal.Quotient.mkₐ K I (MvPolynomial.X j.1))
      Q.derivative ≠ 0 := fun hdev ↦ Nat.find_min hPr_ne
    (hQdeg ▸ Polynomial.natDegree_derivative_lt hdeg_pos.ne') ⟨Q.derivative, hd_ne, rfl, hdev⟩
  have hmk_eval₂ : ∀ R : Polynomial (MvPolynomial S K),
      Ideal.Quotient.mkₐ K I (Polynomial.eval₂ ren.toRingHom (MvPolynomial.X j.1) R) =
        Polynomial.eval₂ ιS.toRingHom (Ideal.Quotient.mkₐ K I (MvPolynomial.X j.1)) R := fun R ↦ by
    change (Ideal.Quotient.mkₐ K I).toRingHom _ = _; rw [Polynomial.hom_eval₂]; rfl
  refine ⟨Polynomial.eval₂ ren.toRingHom (MvPolynomial.X j.1) Q, ?_, ?_, fun k hk hkj ↦ by
    rw [pderiv_eval₂_rename_notMem hk]; simp [hkj]⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ K I _ = 0; rw [hmk_eval₂, hQev]
  · rw [pderiv_eval₂_rename_notMem j.2, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ K I _ ≠ 0; rw [hmk_eval₂]; exact hQdev

private lemma finiteDimensional_fractionRing_of_isAlgebraic_adjoin {K ι : Type*} [Field K]
    [Finite ι] (I : Ideal (MvPolynomial ι K)) [I.IsPrime] (S : Finset ι)
    (hS_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun s : S ↦
      Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1))) (MvPolynomial ι K ⧸ I)) :
    let A := MvPolynomial ι K ⧸ I; let L := FractionRing A
    FiniteDimensional (IntermediateField.adjoin K (Set.range fun s : S ↦
      algebraMap A L (Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)))) L := by
  intro A L
  let E : IntermediateField K L := IntermediateField.adjoin K
    (Set.range fun s : S ↦ algebraMap A L (Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)))
  exact finiteDimensional_fractionRing_quotient I E fun i ↦ isIntegral_of_isAlgebraic_adjoin_map
    (Set.range fun s : S ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)) E
    (IsScalarTower.toAlgHom K A L) (IsFractionRing.injective A L)
    (fun _ ⟨s, hs⟩ ↦ hs ▸ IntermediateField.subset_adjoin K _ ⟨s, rfl⟩)
    (hS_alg.isAlgebraic (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)))

private lemma zariskiTangentSubspace_le_ker_jacobiMatrixAt {K ι α : Type*} [Field K] [Fintype ι]
    {I : Ideal (MvPolynomial ι K)} {f : α → MvPolynomial ι K} (hf : ∀ a, f a ∈ I) (q : ι → K) :
    MvPolynomial.zariskiTangentSubspace (fun g : I ↦ g.1) q ≤
      LinearMap.ker (TauCeti.jacobiMatrixAt f q).mulVecLin := fun _ hu ↦ by
  rw [LinearMap.mem_ker]; ext a
  simpa [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply] using
    congrFun (MvPolynomial.mem_zariskiTangentSubspace_iff.mp hu) ⟨f a, hf a⟩

private lemma finrank_ker_jacobiMatrixAt_le_of_det_ne_zero {K ι α : Type*} [Field K] [Fintype ι]
    [Fintype α] [DecidableEq α] {f : α → MvPolynomial ι K} {e : α → ι} {q : ι → K}
    (hdet : ((TauCeti.jacobiMatrixAt f q).submatrix id e).det ≠ 0) :
    Fintype.card α ≤ (TauCeti.jacobiMatrixAt f q).rank ∧
      Module.finrank K (LinearMap.ker (TauCeti.jacobiMatrixAt f q).mulVecLin) ≤
        Fintype.card ι - Fintype.card α := by
  let J := TauCeti.jacobiMatrixAt f q
  have hli := Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hdet)
  have hsub_rk : Fintype.card α = (J.submatrix id e).rank := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli]
  have hrk : Fintype.card α ≤ J.rank := hsub_rk.le.trans <| by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨b, hb⟩ ↦ ⟨e b, hb⟩)
  have hnull := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
  rw [Module.finrank_pi] at hnull
  change J.rank + Module.finrank K (LinearMap.ker J.mulVecLin) = Fintype.card ι at hnull
  change Fintype.card α ≤ J.rank ∧ Module.finrank K (LinearMap.ker J.mulVecLin) ≤
    Fintype.card ι - Fintype.card α
  exact ⟨hrk, by omega⟩

private lemma zariskiTangentSubspace_eq_span_of_generic_smooth {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (C : Set (ι → K)) (S : Finset ι) (P : {i : ι // i ∉ S} → MvPolynomial ι K)
    (v_poly : S → ι → MvPolynomial ι K)
    (hP_mem : ∀ j, P j ∈ MvPolynomial.vanishingIdeal K C)
    (hP_other : ∀ j k, k ∉ S → k ≠ j.1 → pderiv k (P j) = 0)
    (hv_S : ∀ (s t : S), v_poly s t.1 =
      if t = s then ∏ j : {i : ι // i ∉ S}, pderiv j.1 (P j) else 0)
    (hv_memI : ∀ f ∈ MvPolynomial.vanishingIdeal K C, ∀ s : S,
      (∑ i : ι, pderiv i f * v_poly s i) ∈ MvPolynomial.vanishingIdeal K C)
    {p : ι → K} (hp : p ∈ C)
    (hp0 : MvPolynomial.eval p (∏ j : {i : ι // i ∉ S}, pderiv j.1 (P j)) ≠ 0) :
    let I := MvPolynomial.vanishingIdeal K C
    Module.finrank K (MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p) = S.card ∧
    MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p =
      Submodule.span K (Set.range fun s : S ↦ fun i ↦ MvPolynomial.eval p (v_poly s i)) := by
  intro I; let T := MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p
  let w : S → ι → K := fun s i ↦ MvPolynomial.eval p (v_poly s i)
  have hw_mem : ∀ s : S, w s ∈ T := fun s ↦ by
    rw [MvPolynomial.mem_zariskiTangentSubspace_iff]; ext ⟨f, hf⟩
    simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply, w]
    simpa [aeval_eq_eval, map_sum, map_mul] using
      MvPolynomial.mem_vanishingIdeal_iff.mp (hv_memI f hf s) p hp
  have hw_li : LinearIndependent K w := Fintype.linearIndependent_iff.mpr fun c hc s ↦ by
    have hs := congrFun hc s.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w] at hs
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by rw [hv_S t s]; simp [hts.symm])
      (fun h ↦ (h (Finset.mem_univ s)).elim), hv_S s s] at hs
    simp only [↓reduceIte] at hs; exact (mul_eq_zero.mp hs).resolve_right hp0
  have hle_span : Submodule.span K (Set.range w) ≤ T :=
    Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ hw_mem s
  have hge : S.card ≤ Module.finrank K T := by
    rw [← Fintype.card_coe S, ← finrank_span_eq_card hw_li]; exact Submodule.finrank_mono hle_span
  have hdet : ((TauCeti.jacobiMatrixAt P p).submatrix id Subtype.val).det ≠ 0 := by
    have hdiag : (TauCeti.jacobiMatrixAt P p).submatrix id Subtype.val =
        Matrix.diagonal fun j : {i : ι // i ∉ S} ↦ MvPolynomial.eval p (pderiv j.1 (P j)) := by
      ext j k; simp only [Matrix.submatrix_apply, id_eq, TauCeti.jacobiMatrixAt_apply,
        Matrix.diagonal_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, hP_other j k.1 k.2 (fun h ↦ hjk (Subtype.ext h.symm))]
    rw [hdiag, Matrix.det_diagonal]; simpa [map_prod] using hp0
  have hker := (finrank_ker_jacobiMatrixAt_le_of_det_ne_zero hdet).2
  have hcard : Fintype.card {i : ι // i ∉ S} + S.card = Fintype.card ι := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; exact Nat.sub_add_cancel S.card_le_univ
  have hle : Module.finrank K T ≤ S.card :=
    (Submodule.finrank_mono (zariskiTangentSubspace_le_ker_jacobiMatrixAt hP_mem p)).trans
      (by omega)
  have hdim_eq : Module.finrank K T = S.card := le_antisymm hle hge
  exact ⟨hdim_eq, (Submodule.eq_of_le_of_finrank_eq hle_span
    (by rw [finrank_span_eq_card hw_li, Fintype.card_coe, hdim_eq])).symm⟩

/-- **Generic Smoothness Data**: for a prime vanishing ideal `I = I(C)` in characteristic zero,
there exist a coordinate transcendence basis `S ⊆ ι` of size `d = ringKrullDim (K[ι]/I)`,
triangular separable defining polynomials `P j ∈ I` (`j ∉ S`), their Jacobian product
`h₀ = ∏ j, ∂_j P j ∉ I`, and polynomial tangent-basis vectors `v_poly : S → ι → MvPolynomial ι K`
spanning `zariskiTangentSubspace I p` at every point `p ∈ C` with `h₀(p) ≠ 0`. -/
theorem MvPolynomial.exists_generic_smooth_data {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (C : Set (ι → K)) (hirr : (MvPolynomial.vanishingIdeal K C).IsPrime) :
    let I := MvPolynomial.vanishingIdeal K C
    let _ : I.IsPrime := hirr
    let d := ((ringKrullDim (MvPolynomial ι K ⧸ I)).unbotD 0).toNat
    ∃ (S : Finset ι) (P : {i : ι // i ∉ S} → MvPolynomial ι K)
      (h₀ : MvPolynomial ι K) (v_poly : S → ι → MvPolynomial ι K),
      S.card = d ∧
      AlgebraicIndependent K (fun s : S ↦ Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1)) ∧
      Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun s : S ↦
        Ideal.Quotient.mkₐ K I (MvPolynomial.X s.1))) (MvPolynomial ι K ⧸ I) ∧
      (∀ j, P j ∈ I) ∧ (∀ j, pderiv j.1 (P j) ∉ I) ∧
      (∀ j k, k ∉ S → k ≠ j.1 → pderiv k (P j) = 0) ∧
      h₀ = ∏ j : {i : ι // i ∉ S}, pderiv j.1 (P j) ∧ h₀ ∉ I ∧
      (∀ s t : S, v_poly s t.1 = if t = s then h₀ else 0) ∧
      (∀ s (j : {i : ι // i ∉ S}),
        v_poly s j.1 = -pderiv s.1 (P j) * ∏ j' ∈ Finset.univ.erase j, pderiv j'.1 (P j')) ∧
      (∀ p ∈ C, MvPolynomial.eval p h₀ ≠ 0 →
        Module.finrank K (MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p) = d ∧
        MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p =
          Submodule.span K (Set.range fun s : S ↦ fun i ↦ MvPolynomial.eval p (v_poly s i))) := by
  intro I _ d; let A := MvPolynomial ι K ⧸ I; let L := FractionRing A
  let π : MvPolynomial ι K →ₐ[K] L := (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K I)
  obtain ⟨S, hS_card, hS_ind, hS_alg⟩ :=
    MvPolynomial.exists_finset_transcendenceBasis_quotient (K := K) (I := I)
  choose P hP_mem hP_deriv hP_other using fun j ↦ exists_min_poly_notMem_deriv hS_ind hS_alg j
  let h₀ : MvPolynomial ι K := ∏ j : {i : ι // i ∉ S}, pderiv j.1 (P j)
  have hh₀ : h₀ ∉ I := fun hmem ↦ by
    obtain ⟨j, _, hj⟩ := hirr.prod_mem_iff.mp hmem; exact hP_deriv j hj
  let y : S → L := fun s ↦ π (MvPolynomial.X s.1)
  have hy_ind : AlgebraicIndependent K y :=
    hS_ind.map' (f := IsScalarTower.toAlgHom K A L) (IsFractionRing.injective A L)
  have : FiniteDimensional (IntermediateField.adjoin K (Set.range y)) L :=
    finiteDimensional_fractionRing_of_isAlgebraic_adjoin I S hS_alg
  choose D hDK hDy using fun s : S ↦
    Derivation.exists_extension_fractionRing_of_algebraicIndependent y hy_ind s
  have hker_π : ∀ f : MvPolynomial ι K, π f = 0 ↔ f ∈ I := fun f ↦ by
    change algebraMap A L (Ideal.Quotient.mk I f) = 0 ↔ f ∈ I
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L), Ideal.Quotient.eq_zero_iff_mem]
  have hD_notS : ∀ (s : S) (j : {i : ι // i ∉ S}),
      π (pderiv s.1 (P j)) + π (pderiv j.1 (P j)) * D s (π (MvPolynomial.X j.1)) = 0 := fun s j ↦ by
    have h0 := MvPolynomial.deriv_chainRule π (D s) (hDK s) (P j)
    rw [(hker_π (P j)).mpr (hP_mem j), map_zero] at h0
    have hne : s.1 ≠ j.1 := fun h ↦ j.2 (h ▸ s.2)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.1⟩),
      ← add_assoc] at h0
    have hs : D s (π (MvPolynomial.X s.1)) = 1 := by simpa [y] using hDy s s
    have hrest : ∑ i ∈ (Finset.univ.erase s.1).erase j.1,
        π (pderiv i (P j)) * D s (π (MvPolynomial.X i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hij : i ≠ j.1 := (Finset.mem_erase.mp hi).1
        have his : i ≠ s.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        by_cases hiS : i ∈ S
        · have h0' := hDy s ⟨i, hiS⟩
          rw [ite_eq_right_iff.mpr fun h ↦ (his (congrArg Subtype.val h)).elim] at h0'
          rw [show D s (π (MvPolynomial.X i)) = 0 from h0', mul_zero]
        · rw [hP_other j i hiS hij, map_zero, zero_mul]
    rw [hs, mul_one, hrest, add_zero] at h0; exact h0.symm
  let v_poly : S → ι → MvPolynomial ι K := fun s i ↦
    if hi : i ∈ S then (if i = s.1 then h₀ else 0)
    else - pderiv s.1 (P ⟨i, hi⟩) * ∏ j ∈ Finset.univ.erase ⟨i, hi⟩, pderiv j.1 (P j)
  have hv_eq : ∀ (s : S) (i : ι), π (v_poly s i) = π h₀ * D s (π (MvPolynomial.X i)) := fun s i ↦ by
    by_cases hi : i ∈ S
    · simp only [v_poly, hi, ↓reduceDIte]
      have hdi : D s (π (MvPolynomial.X i)) = if i = s.1 then 1 else 0 := by
        simpa [y, Subtype.ext_iff] using hDy s ⟨i, hi⟩
      rw [hdi]; by_cases his : i = s.1 <;> simp [his]
    · simp only [v_poly, hi, ↓reduceDIte]
      apply mul_left_cancel₀ (mt (hker_π _).mp (hP_deriv ⟨i, hi⟩))
      have hmul : π (pderiv i (P ⟨i, hi⟩)) *
          ∏ j ∈ Finset.univ.erase ⟨i, hi⟩, π (pderiv j.1 (P j)) = π h₀ := by
        rw [Finset.mul_prod_erase Finset.univ (fun j : {i : ι // i ∉ S} ↦ π (pderiv j.1 (P j)))
          (Finset.mem_univ ⟨i, hi⟩), ← map_prod]
      rw [map_mul, map_neg, map_prod]
      have h1 : π (pderiv i (P ⟨i, hi⟩)) * (-π (pderiv s.1 (P ⟨i, hi⟩)) *
          ∏ j ∈ Finset.univ.erase ⟨i, hi⟩, π (pderiv j.1 (P j))) =
          -π h₀ * π (pderiv s.1 (P ⟨i, hi⟩)) := by
        rw [neg_mul, mul_neg, mul_left_comm, hmul, neg_mul, mul_comm]
      rw [h1]; linear_combination -π h₀ * hD_notS s ⟨i, hi⟩
  have hv_memI : ∀ (f : MvPolynomial ι K), f ∈ I → ∀ s : S,
      (∑ i : ι, pderiv i f * v_poly s i) ∈ I := fun f hf s ↦ by
    rw [← hker_π, map_sum]
    have hsum : ∑ i : ι, π (pderiv i f * v_poly s i) =
        π h₀ * ∑ i : ι, π (pderiv i f) * D s (π (MvPolynomial.X i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hv_eq]; ring
    rw [hsum, ← MvPolynomial.deriv_chainRule π (D s) (hDK s) f, (hker_π f).mpr hf, map_zero,
      mul_zero]
  refine ⟨S, P, h₀, v_poly, hS_card, hS_ind, hS_alg, hP_mem, hP_deriv, hP_other, rfl, hh₀,
    fun s t ↦ by simp only [v_poly, t.2, ↓reduceDIte, Subtype.ext_iff],
    fun s j ↦ by simp only [v_poly, j.2, ↓reduceDIte], fun p hp hp0 ↦ ?_⟩
  dsimp only [d]; rw [← hS_card]
  exact zariskiTangentSubspace_eq_span_of_generic_smooth C S P v_poly hP_mem hP_other
    (fun s t ↦ by simp only [v_poly, t.2, ↓reduceDIte, Subtype.ext_iff]; rfl) hv_memI hp hp0

/-- **Generic Smoothness (Affine Form)**: on an irreducible affine variety `C ⊆ (ι → K)` in
characteristic zero, there exists `h₀ ∉ vanishingIdeal K C` such that every `p ∈ C` with
`eval p h₀ ≠ 0` has Zariski tangent space of dimension `dim (K[X_ι] / I(C))`. -/
theorem MvPolynomial.exists_notMem_vanishingIdeal_finrank_zariskiTangentSubspace_eq
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] (C : Set (ι → K))
    (hirr : (MvPolynomial.vanishingIdeal K C).IsPrime) :
    ∃ h₀ : MvPolynomial ι K, h₀ ∉ MvPolynomial.vanishingIdeal K C ∧
      ∀ p ∈ C, MvPolynomial.eval p h₀ ≠ 0 →
        Module.finrank K (MvPolynomial.zariskiTangentSubspace
          (fun f : MvPolynomial.vanishingIdeal K C ↦ f.1) p) =
          ((ringKrullDim (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K C)).unbotD 0).toNat := by
  classical
  obtain ⟨_, _, h₀, _, _, _, _, _, _, _, _, hh₀, _, _, hsm⟩ :=
    MvPolynomial.exists_generic_smooth_data C hirr
  exact ⟨h₀, hh₀, fun p hp hp0 ↦ (hsm p hp hp0).1⟩

private lemma exists_submatrix_row_li {K α β : Type*} [Field K] [Finite α] [Fintype β]
    (M : Matrix α β K) :
    ∃ e : Fin M.rank → α, LinearIndependent K (M.submatrix e id).row := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range M.row)
  let _ : Fintype s := ((Set.finite_range M.row).subset hs_sub).fintype
  have hcard : Fintype.card s = M.rank := by
    have h := finrank_span_eq_card hs_li
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, ← M.rank_eq_finrank_span_row,
      eq_comm] at h
  let eqv : Fin M.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose e he using fun a : Fin M.rank ↦ hs_sub (eqv a).2
  exact ⟨e, (by ext a j; exact congrFun (he a) j : (M.submatrix e id).row = fun a ↦ (eqv a).1) ▸
    hs_li.comp eqv eqv.injective⟩

private lemma exists_submatrix_det_ne_zero {K α β : Type*} [Field K] [Finite α] [Fintype β]
    (M : Matrix α β K) :
    ∃ (e₁ : Fin M.rank → α) (e₂ : Fin M.rank → β), (M.submatrix e₁ e₂).det ≠ 0 := by
  classical
  obtain ⟨e₁, hli₁⟩ := exists_submatrix_row_li M; let B := M.submatrix e₁ id
  have hB_rk : B.transpose.rank = M.rank := by
    rw [Matrix.rank_transpose, B.rank_eq_finrank_span_row, finrank_span_eq_card hli₁,
      Fintype.card_fin]
  obtain ⟨e₂', hli₂⟩ := exists_submatrix_row_li B.transpose
  refine ⟨e₁, e₂' ∘ finCongr hB_rk.symm, ?_⟩; rw [← Matrix.det_transpose]
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp
    (hli₂.comp (finCongr hB_rk.symm) (finCongr _).injective))

private lemma exists_fin_gens_zariskiTangentSubspace {K ι : Type*} [Field K] [Fintype ι]
    (I : Ideal (MvPolynomial ι K)) (p : ι → K) :
    let T := MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p
    let r := Fintype.card ι - Module.finrank K T
    ∃ (f : Fin r → MvPolynomial ι K) (e : Fin r → ι),
      (∀ a, f a ∈ I) ∧ ((TauCeti.jacobiMatrixAt f p).submatrix id e).det ≠ 0 := by
  classical
  intro T r
  let grad : MvPolynomial ι K → (ι → K) := fun g i ↦ MvPolynomial.eval p (pderiv i g)
  let U : Submodule K (ι → K) := Submodule.span K (grad '' (I : Set (MvPolynomial ι K)))
  let Φ : (ι → K) →ₗ[K] (U →ₗ[K] K) :=
    LinearMap.mk₂ K (fun w (u : U) ↦ dotProduct u.1 w)
      (fun _ _ _ ↦ by simp [dotProduct_add]) (fun _ _ _ ↦ by simp [dotProduct_smul])
      (fun _ _ _ ↦ by simp [add_dotProduct]) (fun _ _ _ ↦ by simp [smul_dotProduct])
  have hker : LinearMap.ker Φ = T := by
    ext w; constructor
    · intro hw; rw [MvPolynomial.mem_zariskiTangentSubspace_iff]; ext ⟨g, hg⟩
      simpa [Φ, grad, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply] using
        LinearMap.congr_fun (LinearMap.mem_ker.mp hw) ⟨grad g, Submodule.subset_span ⟨g, hg, rfl⟩⟩
    · intro hw; rw [LinearMap.mem_ker]; ext ⟨u, hu⟩; change dotProduct u w = 0
      induction hu using Submodule.span_induction with
      | mem _ hx => obtain ⟨g, hg, rfl⟩ := hx
                    simpa [grad, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply] using
                      congrFun (MvPolynomial.mem_zariskiTangentSubspace_iff.mp hw) ⟨g, hg⟩
      | zero => simp | add _ _ _ _ ih₁ ih₂ => simp [add_dotProduct, ih₁, ih₂]
      | smul _ _ _ ih => simp [smul_dotProduct, ih]
  have hsurj : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun φ _ ↦ by
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    let ψ : (ι → K) →ₗ[K] K := φ.comp π
    refine ⟨fun i ↦ ψ (Pi.single i 1), ?_⟩; ext ⟨u, hu⟩
    change ∑ i : ι, u i * ψ (Pi.single i 1) = φ ⟨u, hu⟩
    have h1 : ψ u = ∑ i : ι, u i * ψ (Pi.single i 1) := by
      conv_lhs => rw [show u = ∑ i : ι, u i • Pi.single i (1 : K) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [← h1]; change φ ((π.comp U.subtype) ⟨u, hu⟩) = φ ⟨u, hu⟩; rw [hπ]; rfl
  have hdimU : Module.finrank K U = r := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hsurj, finrank_top, Module.finrank_linearMap_self, hker, Module.finrank_pi] at hnull; omega
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (grad '' (I : Set (MvPolynomial ι K)))
  let _ : Fintype s := hs_li.setFinite.fintype
  have hcard : Fintype.card s = r := by
    have h := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hdimU] at h; exact h.symm
  let eqv : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose f₀ hf₀_mem hf₀_eq using fun a : Fin r ↦ hs_sub (eqv a).2
  let J := TauCeti.jacobiMatrixAt f₀ p
  have hJ_li : LinearIndependent K J.row :=
    (by ext a i; simp only [J, Matrix.row_apply, TauCeti.jacobiMatrixAt_apply, ← hf₀_eq a]; rfl :
      J.row = fun a ↦ (eqv a).1) ▸ hs_li.comp eqv eqv.injective
  have hJ_rk : J.rank = r := by
    rw [J.rank_eq_finrank_span_row, finrank_span_eq_card hJ_li, Fintype.card_fin]
  obtain ⟨e₁, e₂, hdet⟩ := exists_submatrix_det_ne_zero J; let c := finCongr hJ_rk
  refine ⟨f₀ ∘ e₁ ∘ c.symm, e₂ ∘ c.symm, fun a ↦ hf₀_mem _, ?_⟩
  rw [show (TauCeti.jacobiMatrixAt (f₀ ∘ e₁ ∘ c.symm) p).submatrix id (e₂ ∘ c.symm) =
    (J.submatrix e₁ e₂).submatrix c.symm c.symm by ext a b; simp [J, TauCeti.jacobiMatrixAt_apply],
    Matrix.det_submatrix_equiv_self]; exact hdet

/-- **Lower Bound on Tangent Dimension (Affine Form)**: at EVERY point `p ∈ C` of an irreducible
affine variety `C ⊆ (ι → K)` in characteristic zero, the Zariski tangent space has dimension at
least `dim (K[X_ι] / I(C))`. -/
theorem MvPolynomial.ringKrullDim_le_finrank_zariskiTangentSubspace_of_isPrime
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] (C : Set (ι → K))
    (hirr : (MvPolynomial.vanishingIdeal K C).IsPrime) {p : ι → K} (hp : p ∈ C) :
    ((ringKrullDim (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K C)).unbotD 0).toNat ≤
      Module.finrank K (MvPolynomial.zariskiTangentSubspace
        (fun f : MvPolynomial.vanishingIdeal K C ↦ f.1) p) := by
  classical
  let I := MvPolynomial.vanishingIdeal K C
  let d := ((ringKrullDim (MvPolynomial ι K ⧸ I)).unbotD 0).toNat
  let T := MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p; change d ≤ Module.finrank K T
  obtain ⟨h₀, hh₀, hsm⟩ :=
    MvPolynomial.exists_notMem_vanishingIdeal_finrank_zariskiTangentSubspace_eq C hirr
  by_contra hlt; push Not at hlt
  have hT_le : Module.finrank K T ≤ Fintype.card ι := by
    simpa [Module.finrank_pi] using Submodule.finrank_le T
  let r := Fintype.card ι - Module.finrank K T
  obtain ⟨f, e, hf_mem, hdet_p⟩ := exists_fin_gens_zariskiTangentSubspace I p
  let M : Matrix (Fin r) (Fin r) (MvPolynomial ι K) := Matrix.of fun a b ↦ pderiv (e b) (f a)
  have hD_eval : ∀ q : ι → K, MvPolynomial.eval q M.det =
      ((TauCeti.jacobiMatrixAt f q).submatrix id e).det := fun q ↦ by
    simpa [show (MvPolynomial.eval q).mapMatrix M =
      (TauCeti.jacobiMatrixAt f q).submatrix id e by ext a b; simp [M]] using
      RingHom.map_det (MvPolynomial.eval q) M
  have hD_notMem : M.det ∉ I := fun hmem ↦ hdet_p <| (hD_eval p).symm.trans <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hmem p hp
  have hprod_mem : M.det * h₀ ∈ I := MvPolynomial.mem_vanishingIdeal_iff.mpr fun q hq ↦ by
    rw [aeval_eq_eval, map_mul]
    by_cases hq0 : MvPolynomial.eval q h₀ = 0
    · rw [hq0, mul_zero]
    · have hDq : MvPolynomial.eval q M.det = 0 := by
        rw [hD_eval q]; by_contra hne
        have hker := (finrank_ker_jacobiMatrixAt_le_of_det_ne_zero hne).2
        have h1 : d ≤ Module.finrank K (LinearMap.ker (TauCeti.jacobiMatrixAt f q).mulVecLin) := by
          change ((ringKrullDim _).unbotD 0).toNat ≤ _; rw [← hsm q hq hq0]
          exact Submodule.finrank_mono (zariskiTangentSubspace_le_ker_jacobiMatrixAt hf_mem q)
        rw [Fintype.card_fin] at hker
        change Module.finrank K (LinearMap.ker (TauCeti.jacobiMatrixAt f q).mulVecLin) ≤
          Fintype.card ι - (Fintype.card ι - Module.finrank K T) at hker
        omega
      rw [hDq, zero_mul]
  exact (hirr.mem_or_mem hprod_mem).elim hD_notMem hh₀

/-- **Lower Bound on Affine Tangent Dimension (Projective Form)**: at every point
`x ∈ projZariskiClosure X` of an irreducible projective variety `X ⊆ ℙ K (ι → K)` in
characteristic zero, `affineConeDim K X ≤ finrank K (affineTangentSpace X x)`. -/
theorem Projectivization.affineConeDim_le_finrank_affineTangentSpace_of_isPrime
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {X : Set (ℙ K (ι → K))}
    (hirr : (MvPolynomial.vanishingIdeal K (affineCone X)).IsPrime)
    {x : ℙ K (ι → K)} (hx : x ∈ projZariskiClosure X) :
    affineConeDim K X ≤ Module.finrank K ↥(affineTangentSpace X x) := by
  induction x using Projectivization.ind with | h v hv =>
  have hv_mem : v ∈ MvPolynomial.zariskiClosure K (affineCone X) := by
    rw [← affineCone_projZariskiClosure]; exact (mem_affineCone_iff_mk_mem hv).mpr hx
  have hirr' : (MvPolynomial.vanishingIdeal K
      (MvPolynomial.zariskiClosure K (affineCone X))).IsPrime := by
    rwa [MvPolynomial.vanishingIdeal_zariskiClosure]
  have h := MvPolynomial.ringKrullDim_le_finrank_zariskiTangentSubspace_of_isPrime
    (MvPolynomial.zariskiClosure K (affineCone X)) hirr' hv_mem
  rw [MvPolynomial.vanishingIdeal_zariskiClosure] at h
  rw [affineConeDim_def, affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hv rfl]; exact h

/-- **Local Polynomial Tangent Basis Around Smooth Points**: at any smooth point `p` of an
irreducible affine variety `C ⊆ (ι → K)` in characteristic zero (where `finrank (T_p C) = d`),
there exist `Δ : MvPolynomial ι K` with `eval p Δ ≠ 0` and `d` polynomial vector fields
`w : Fin d → ι → MvPolynomial ι K` forming a basis of `T_q C` at EVERY `q ∈ C` with
`eval q Δ ≠ 0`. -/
theorem MvPolynomial.exists_local_poly_tangentBasis_of_finrank_eq
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] (C : Set (ι → K))
    (hirr : (MvPolynomial.vanishingIdeal K C).IsPrime) {p : ι → K}
    (hsm : Module.finrank K (MvPolynomial.zariskiTangentSubspace
        (fun f : MvPolynomial.vanishingIdeal K C ↦ f.1) p) =
      ((ringKrullDim (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K C)).unbotD 0).toNat) :
    let I := MvPolynomial.vanishingIdeal K C
    let d := ((ringKrullDim (MvPolynomial ι K ⧸ I)).unbotD 0).toNat
    ∃ (Δ : MvPolynomial ι K) (w : Fin d → ι → MvPolynomial ι K),
      MvPolynomial.eval p Δ ≠ 0 ∧
      ∀ q ∈ C, MvPolynomial.eval q Δ ≠ 0 →
        Module.finrank K (MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) q) = d ∧
        MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) q =
          Submodule.span K (Set.range fun s : Fin d ↦ fun i ↦ MvPolynomial.eval q (w s i)) := by
  classical
  intro I d; let T := MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) p
  have hsm' : Module.finrank K T = d := hsm
  have hd_le : d ≤ Fintype.card ι := by
    rw [← hsm']; simpa [Module.finrank_pi] using Submodule.finrank_le T
  obtain ⟨f₀, e₀, hf₀_mem, hdet₀⟩ := exists_fin_gens_zariskiTangentSubspace I p
  let c := Fintype.card ι - d
  let eqc : Fin c ≃ Fin (Fintype.card ι - Module.finrank K T) := finCongr (by rw [hsm'])
  let f : Fin c → MvPolynomial ι K := f₀ ∘ eqc; let e : Fin c → ι := e₀ ∘ eqc
  have hf_mem : ∀ a : Fin c, f a ∈ I := fun a ↦ hf₀_mem (eqc a)
  have hdet_p : ((TauCeti.jacobiMatrixAt f p).submatrix id e).det ≠ 0 := by
    rw [show (TauCeti.jacobiMatrixAt f p).submatrix id e =
      ((TauCeti.jacobiMatrixAt f₀ p).submatrix id e₀).submatrix eqc eqc by
        ext a b; simp [f, e, TauCeti.jacobiMatrixAt_apply], Matrix.det_submatrix_equiv_self]
    exact hdet₀
  have he_inj : Injective e := fun _ _ h ↦ by
    by_contra hne; exact hdet_p (Matrix.det_zero_of_column_eq hne (fun _ ↦ by simp [h]))
  let M : Matrix (Fin c) (Fin c) (MvPolynomial ι K) := Matrix.of fun a b ↦ pderiv (e b) (f a)
  let Δ : MvPolynomial ι K := M.det
  have hΔ_eval : ∀ q : ι → K, MvPolynomial.eval q Δ =
      ((TauCeti.jacobiMatrixAt f q).submatrix id e).det := fun q ↦ by
    simpa [Δ, show (MvPolynomial.eval q).mapMatrix M =
      (TauCeti.jacobiMatrixAt f q).submatrix id e by ext a b; simp [M]] using
      RingHom.map_det (MvPolynomial.eval q) M
  let S_free : Finset ι := Finset.univ \ Finset.univ.image e
  have hS_card : S_free.card = d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_image_of_injective _ he_inj, Finset.card_fin]; omega
  let ef : Fin d ≃ S_free := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let w : Fin d → ι → MvPolynomial ι K := fun s i ↦
    if h : ∃ b : Fin c, e b = i then
      - ∑ a : Fin c, M.adjugate h.choose a * pderiv (ef s).1 (f a)
    else if i = (ef s).1 then Δ else 0
  have hw_e : ∀ (s : Fin d) (b : Fin c),
      w s (e b) = - ∑ a : Fin c, M.adjugate b a * pderiv (ef s).1 (f a) := fun s b ↦ by
    have h : ∃ b' : Fin c, e b' = e b := ⟨b, rfl⟩
    simp only [w, h, ↓reduceDIte, he_inj h.choose_spec]
  have hw_free : ∀ (s : Fin d) {i : ι}, i ∈ S_free →
      w s i = if i = (ef s).1 then Δ else 0 := fun s i hi ↦ by
    have hnot : ¬ ∃ b : Fin c, e b = i := fun ⟨b, hb⟩ ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
    simp [w, hnot]
  have hw_orth : ∀ (a₀ : Fin c) (s : Fin d), ∑ i : ι, pderiv i (f a₀) * w s i = 0 := fun a₀ s ↦ by
    rw [show (Finset.univ : Finset ι) = Finset.univ.image e ∪ S_free by ext i; simp [S_free],
      Finset.sum_union Finset.disjoint_sdiff, Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
    have h1 : ∑ b : Fin c, pderiv (e b) (f a₀) * w s (e b) = - Δ * pderiv (ef s).1 (f a₀) := by
      have hstep : ∑ b : Fin c, pderiv (e b) (f a₀) * w s (e b) =
          - ∑ a : Fin c, (M * M.adjugate) a₀ a * pderiv (ef s).1 (f a) := by
        simp_rw [hw_e, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Matrix.mul_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp [M, mul_assoc]
      rw [hstep, Matrix.mul_adjugate, Finset.sum_eq_single a₀
        (fun a _ ha ↦ by simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm ha)])
        (fun h ↦ (h (Finset.mem_univ a₀)).elim)]
      simp [Δ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    have h2 : ∑ i ∈ S_free, pderiv i (f a₀) * w s i = pderiv (ef s).1 (f a₀) * Δ := by
      rw [Finset.sum_eq_single (ef s).1 (fun i hi hne ↦ by rw [hw_free s hi]; simp [hne])
        (fun h ↦ (h (ef s).2).elim), hw_free s (ef s).2]; simp
    rw [h1, h2]; ring
  refine ⟨Δ, w, by rwa [hΔ_eval p], fun q hq hq0 ↦ ?_⟩
  let Tq := MvPolynomial.zariskiTangentSubspace (fun g : I ↦ g.1) q
  let Jq := TauCeti.jacobiMatrixAt f q
  let vq : Fin d → ι → K := fun s i ↦ MvPolynomial.eval q (w s i)
  have hTq_le : Tq ≤ LinearMap.ker Jq.mulVecLin :=
    zariskiTangentSubspace_le_ker_jacobiMatrixAt hf_mem q
  have hvq_ker : ∀ s : Fin d, vq s ∈ LinearMap.ker Jq.mulVecLin := fun s ↦ by
    rw [LinearMap.mem_ker]; ext a
    simpa [Jq, vq, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, map_sum, map_mul] using
      congrArg (MvPolynomial.eval q) (hw_orth a s)
  have hvq_li : LinearIndependent K vq := Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
    have hs := congrFun hg (ef s).1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vq] at hs
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by
      have hne : (ef s).1 ≠ (ef t).1 := fun h ↦ hts (ef.injective (Subtype.ext h.symm))
      rw [hw_free t (ef s).2]; simp [hne])
      (fun h ↦ (h (Finset.mem_univ s)).elim), hw_free s (ef s).2] at hs
    simp only [↓reduceIte] at hs; exact (mul_eq_zero.mp hs).resolve_right hq0
  have hker_le : Module.finrank K (LinearMap.ker Jq.mulVecLin) ≤ d := by
    have h := (finrank_ker_jacobiMatrixAt_le_of_det_ne_zero (by rwa [← hΔ_eval q] :
      (Jq.submatrix id e).det ≠ 0)).2
    rw [Fintype.card_fin] at h
    change Module.finrank K (LinearMap.ker Jq.mulVecLin) ≤
      Fintype.card ι - (Fintype.card ι - d) at h
    omega
  have hTq_ge : d ≤ Module.finrank K Tq :=
    MvPolynomial.ringKrullDim_le_finrank_zariskiTangentSubspace_of_isPrime C hirr hq
  have hTq_eq_ker : Tq = LinearMap.ker Jq.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hTq_le (le_antisymm (Submodule.finrank_mono hTq_le)
      (hker_le.trans hTq_ge))
  have hTq_dim : Module.finrank K Tq = d :=
    le_antisymm ((Submodule.finrank_mono hTq_le).trans hker_le) hTq_ge
  have hspan_le : Submodule.span K (Set.range vq) ≤ Tq :=
    Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ hTq_eq_ker.symm ▸ hvq_ker s
  exact ⟨hTq_dim, (Submodule.eq_of_le_of_finrank_eq hspan_le
    (by rw [finrank_span_eq_card hvq_li, Fintype.card_fin, hTq_dim])).symm⟩

end GenericSmoothnessAndLocalBases

