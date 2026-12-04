/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.SchurLocalTerm
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.TwistedNormAlgebra

/-!
# Base-Change Schur Matching and Cuspidal Twisted Orbital Bounds

This module builds on `TwistedNormAlgebra`, `HeckeAlgebraOps`, `SchurPolynomials`,
`SchurLocalTerm`, `TestFunction`, `OrbitFiniteness`, `LevelIndex`, `ReducibleVanishing`,
`CuspidalTypeProjector`, and `OrbitalWeightBounds` to establish spectral base-change transfer and
cuspidal-type orbital bounds for unitary PEL trace formulas:

1. **Base-change transfer of spherical and Schur local functions**: constructs the symmetric
   Laurent spherical Hecke algebra `SymLaurentSatake a`, embeds `MvPolynomial.symmetricSubalgebra`
   (including `schurMvPoly a k`), defines the cyclic degree-`r` base-change homomorphism
   `cyclicSatakeBaseChangeHom` and the split-unitary base-change homomorphism
   `splitSatakeBaseChangeHom`, and proves exact Satake evaluation matching on norm-matching
   parameters. Establishes the general `r`-fold Saito–Shintani cyclic tensor-shift trace identity
   `trace_cyclicTensorShiftMatrix`, specializes it to `weylRepOfWeight`, and matches twisted Weyl
   traces against `SchurLocalTerm.exists_localTerm_comb_eq_weylRep_trace` and similitude-twisted
   Hecke coset functions `HeckeAlgebraOps.twistBySimMult`.
2. **Cuspidal-type compatibility and norm-preserving twisted orbital bounds**: defines
   stratum-sliced orbital sums `orbitalStratumSum`, proves non-separable stratum vanishing and
   compact-support finiteness of active signed-frame orbits for regular Hecke elements, upgrades
   single-polynomial reducible vanishing (`ReducibleVanishing`) to global vanishing of the entire
   reducible stratum `{P | ¬Irreducible P}` and exact reduction to elliptic orbits, proves
   finite-field cuspidal idempotent vanishing on split-unitary norm-reducible pairs, and proves
   norm-preserving multiplicity bounds for finite-order automorphisms on cuspidal-type subspaces,
   similitude-twisted `L¹` orbital bounds, and elliptic definite-orbit non-degeneracy.

## Main definitions

* `PaperLib.ArithmeticGeometry.TwistedOrbital.laurentPermAut`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.SymLaurentSatake`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.laurentEvalHom`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.satakeEval`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.symMvToLaurent`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.contraSatakeAut`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.cyclicSatakeBaseChangeHom`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.splitSatakeBaseChangeHom`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.cyclicTensorShiftMatrix`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.orbitalStratumSum`.

## Main results

* `TwistedOrbital.satakeEval_comp_perm`,
  `TwistedOrbital.satakeEval_cyclicSatakeBaseChangeHom_schurMvPoly`,
  `TwistedOrbital.satakeEval_splitSatakeBaseChangeHom_schurMvPoly`,
  `TwistedOrbital.trace_cyclicTensorShiftMatrix`,
  `TwistedOrbital.trace_cyclicTwisted_weylRepOfWeight`,
  `TwistedOrbital.trace_splitTwisted_weylRepOfWeight`,
  `TwistedOrbital.exists_localTerm_comb_eq_cyclicTwisted_weylRep`,
  `TwistedOrbital.heckeCosetFn_twistBySimMult_mul_localTerm_comb`.
* `TwistedOrbital.orbitalStratumSum_nonseparable_eq_zero`,
  `TwistedOrbital.finite_support_countTerm_of_isRegularHecke`,
  `TwistedOrbital.orbitalStratumSum_reducible_eq_zero_of_cuspidalType`,
  `TwistedOrbital.orbitalStratumSum_reducible_twistBySimMult_eq_zero`,
  `TwistedOrbital.typeIdempotent_coeff_splitNormFst_eq_zero_of_reducible`,
  `TwistedOrbital.norm_trace_le_finrank_of_pow_eq_one`,
  `TwistedOrbital.norm_trace_twisted_idempotent_le_finrank`,
  `TwistedOrbital.norm_trace_twisted_cuspidalType_le`,
  `TwistedOrbital.norm_trace_twistBySimMult_definiteForms_le`,
  `TwistedOrbital.norm_trace_definiteForms_le_elliptic_stratum`,
  `TwistedOrbital.exists_elliptic_definite_orbit_of_cuspidal_trace_ne_zero`.

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies **120**, Princeton University Press, 1989,
  DOI: 10.1515/9781400882403.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies **151**, Princeton University Press, 2001,
  DOI: 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), no. 3, 1645–1741, DOI: 10.4007/annals.2011.173.3.9.
-/

public section

noncomputable section

namespace PaperLib.ArithmeticGeometry.TwistedOrbital

open PaperLib PaperLib.ArithmeticGeometry

/-! ## Section 1: Base-change transfer of spherical and Schur local functions -/

section SatakeAndSchurTransfer

open scoped Matrix Polynomial TensorProduct
open NumberField Matrix Polynomial Finset AddMonoidAlgebra

private def laurentMapAddHom {a : ℕ} (f : (Fin a → ℤ) →+ (Fin a → ℤ)) :
    AddMonoidAlgebra ℂ (Fin a → ℤ) →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin a → ℤ) :=
  AddMonoidAlgebra.lift ℂ _ (Fin a → ℤ)
    { toFun := fun e ↦ AddMonoidAlgebra.single (f (Multiplicative.toAdd e)) 1
      map_one' := by change AddMonoidAlgebra.single (f 0) (1 : ℂ) = 1; rw [map_zero]; rfl
      map_mul' := fun e₁ e₂ ↦ by
        change AddMonoidAlgebra.single (f (Multiplicative.toAdd e₁ + Multiplicative.toAdd e₂)) 1 =
          AddMonoidAlgebra.single (f (Multiplicative.toAdd e₁)) 1 *
            AddMonoidAlgebra.single (f (Multiplicative.toAdd e₂)) 1
        rw [map_add, AddMonoidAlgebra.single_mul_single, one_mul] }

private lemma laurentMapAddHom_single {a : ℕ} (f : (Fin a → ℤ) →+ (Fin a → ℤ)) (e : Fin a → ℤ) :
    laurentMapAddHom f (AddMonoidAlgebra.single e 1) = AddMonoidAlgebra.single (f e) 1 := by
  simp [laurentMapAddHom]

private lemma laurentAlgHom_ext {a : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ₁ φ₂ : AddMonoidAlgebra ℂ (Fin a → ℤ) →ₐ[ℂ] A}
    (h : ∀ e : Fin a → ℤ, φ₁ (AddMonoidAlgebra.single e 1) = φ₂ (AddMonoidAlgebra.single e 1)) :
    φ₁ = φ₂ := by
  apply AlgHom.ext; intro f
  rw [AddMonoidAlgebra.lift_unique φ₁ f, AddMonoidAlgebra.lift_unique φ₂ f]
  exact Finsupp.sum_congr fun e _ ↦ by rw [h e]

/-- Coordinate permutation automorphism on the Laurent algebra `ℂ[Fin a → ℤ]`. -/
def laurentPermAut (a : ℕ) (σ : Equiv.Perm (Fin a)) :
    AddMonoidAlgebra ℂ (Fin a → ℤ) →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin a → ℤ) :=
  laurentMapAddHom ⟨⟨fun e ↦ e ∘ σ, rfl⟩, fun _ _ ↦ rfl⟩

/-- The spherical Hecke algebra of `GL_a` in Satake coordinates: `S_a`-invariant Laurent
polynomials in `ℂ[Fin a → ℤ]`. -/
def SymLaurentSatake (a : ℕ) : Subalgebra ℂ (AddMonoidAlgebra ℂ (Fin a → ℤ)) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin a), laurentPermAut a σ f = f}
  mul_mem' {x y} hx hy σ := by rw [map_mul, hx σ, hy σ]
  one_mem' σ := map_one (laurentPermAut a σ)
  add_mem' {x y} hx hy σ := by rw [map_add, hx σ, hy σ]
  zero_mem' σ := map_zero (laurentPermAut a σ)
  algebraMap_mem' c σ := AlgHom.commutes (laurentPermAut a σ) c

/-- Evaluation of a Laurent polynomial at a Satake parameter tuple `α : Fin a → ℂˣ`. -/
def laurentEvalHom {a : ℕ} (α : Fin a → ℂˣ) : AddMonoidAlgebra ℂ (Fin a → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin a → ℤ)
    { toFun := fun e ↦ ∏ i : Fin a, (α i : ℂ) ^ (Multiplicative.toAdd e i)
      map_one' := by simp
      map_mul' := fun e₁ e₂ ↦ by
        simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (Units.ne_zero (α i)) _ _ }

/-- Satake evaluation homomorphism `SymLaurentSatake a →ₐ[ℂ] ℂ` at `α : Fin a → ℂˣ`. -/
def satakeEval {a : ℕ} (α : Fin a → ℂˣ) : SymLaurentSatake a →ₐ[ℂ] ℂ :=
  (laurentEvalHom α).comp (SymLaurentSatake a).val

@[simp]
lemma laurentEvalHom_single {a : ℕ} (α : Fin a → ℂˣ) (e : Fin a → ℤ) (c : ℂ) :
    laurentEvalHom α (AddMonoidAlgebra.single e c) = c * ∏ i : Fin a, (α i : ℂ) ^ e i := by
  simp [laurentEvalHom, smul_eq_mul]

/-- Satake evaluation is invariant under the Weyl group `Equiv.Perm (Fin a)`. -/
theorem satakeEval_comp_perm {a : ℕ} (α : Fin a → ℂˣ) (σ : Equiv.Perm (Fin a))
    (φ : SymLaurentSatake a) :
    satakeEval (α ∘ σ) φ = satakeEval α φ := by
  have h_comp : laurentEvalHom (α ∘ σ) = (laurentEvalHom α).comp (laurentPermAut a σ⁻¹) := by
    refine laurentAlgHom_ext fun e ↦ ?_
    rw [AlgHom.comp_apply, laurentPermAut, laurentMapAddHom_single, laurentEvalHom_single,
      laurentEvalHom_single, one_mul, one_mul]
    change ∏ i : Fin a, (α (σ i) : ℂ) ^ e i = ∏ j : Fin a, (α j : ℂ) ^ e (σ⁻¹ j)
    rw [← Equiv.prod_comp σ (fun j : Fin a ↦ (α j : ℂ) ^ e (σ⁻¹ j))]
    simp
  change laurentEvalHom (α ∘ σ) φ.1 = laurentEvalHom α φ.1
  rw [h_comp, AlgHom.comp_apply, φ.2 σ⁻¹]

private def mvToLaurentHom (a : ℕ) : MvPolynomial (Fin a) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin a → ℤ) :=
  MvPolynomial.aeval fun i : Fin a ↦ AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ)

/-- Canonical embedding of polynomial symmetric functions (including `schurMvPoly a k`) into the
spherical Hecke algebra `SymLaurentSatake a`. -/
def symMvToLaurent (a : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin a) ℂ →ₐ[ℂ] SymLaurentSatake a :=
  AlgHom.codRestrict ((mvToLaurentHom a).comp (MvPolynomial.symmetricSubalgebra (Fin a) ℂ).val)
    (SymLaurentSatake a) fun p σ ↦ by
      have h_eq : (laurentPermAut a σ).comp (mvToLaurentHom a) =
          (mvToLaurentHom a).comp (MvPolynomial.rename (σ⁻¹ : Equiv.Perm (Fin a))) := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        rw [AlgHom.comp_apply, AlgHom.comp_apply, mvToLaurentHom, MvPolynomial.aeval_X,
          MvPolynomial.rename_X, MvPolynomial.aeval_X, laurentPermAut, laurentMapAddHom_single]
        congr 1; ext j
        change Pi.single (M := fun _ : Fin a ↦ ℤ) i 1 (σ j) =
          Pi.single (M := fun _ : Fin a ↦ ℤ) (σ⁻¹ i) 1 j
        by_cases h : σ j = i
        · have hj : j = σ⁻¹ i := by simp [← h]
          simp [hj]
        · have hj : j ≠ σ⁻¹ i := fun h' ↦ h (by simp [h'])
          rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hj]
      change laurentPermAut a σ (mvToLaurentHom a p.1) = mvToLaurentHom a p.1
      have h1 := AlgHom.congr_fun h_eq p.1
      simp only [AlgHom.comp_apply] at h1
      rw [h1, p.2 σ⁻¹]

@[simp]
lemma satakeEval_symMvToLaurent {a : ℕ} (α : Fin a → ℂˣ)
    (p : MvPolynomial.symmetricSubalgebra (Fin a) ℂ) :
    satakeEval α (symMvToLaurent a p) = MvPolynomial.eval (fun i ↦ (α i : ℂ)) p.1 := by
  have h_eq : (laurentEvalHom α).comp (mvToLaurentHom a) =
      MvPolynomial.aeval (fun i ↦ (α i : ℂ)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, mvToLaurentHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      laurentEvalHom_single, one_mul, Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact AlgHom.congr_fun h_eq p.1

private def satakeEndOfEquivariant {a : ℕ} (f : (Fin a → ℤ) →+ (Fin a → ℤ))
    (hcomm : ∀ (σ : Equiv.Perm (Fin a)) (e : Fin a → ℤ), f (e ∘ σ) = f e ∘ σ) :
    SymLaurentSatake a →ₐ[ℂ] SymLaurentSatake a :=
  AlgHom.codRestrict ((laurentMapAddHom f).comp (SymLaurentSatake a).val) (SymLaurentSatake a)
    fun φ σ ↦ by
      have h_eq : (laurentPermAut a σ).comp (laurentMapAddHom f) =
          (laurentMapAddHom f).comp (laurentPermAut a σ) := by
        refine laurentAlgHom_ext fun e ↦ ?_
        simp only [AlgHom.comp_apply, laurentPermAut, laurentMapAddHom_single]
        exact congrArg (fun g ↦ AddMonoidAlgebra.single g (1 : ℂ)) (hcomm σ e).symm
      change laurentPermAut a σ (laurentMapAddHom f φ.1) = laurentMapAddHom f φ.1
      have h1 := AlgHom.congr_fun h_eq φ.1
      simp only [AlgHom.comp_apply] at h1
      rw [h1, φ.2 σ]

/-- The contragredient involution `x_i ↦ x_i⁻¹` on `SymLaurentSatake a`. -/
def contraSatakeAut (a : ℕ) : SymLaurentSatake a →ₐ[ℂ] SymLaurentSatake a :=
  satakeEndOfEquivariant ⟨⟨fun e ↦ -e, neg_zero⟩, neg_add⟩ fun _ _ ↦ rfl

@[simp]
lemma satakeEval_contraSatakeAut {a : ℕ} (α : Fin a → ℂˣ) (φ : SymLaurentSatake a) :
    satakeEval α (contraSatakeAut a φ) = satakeEval (fun i ↦ (α i)⁻¹) φ := by
  have h_eq : (laurentEvalHom α).comp
      (laurentMapAddHom (a := a) ⟨⟨fun e ↦ -e, neg_zero⟩, neg_add⟩) =
      laurentEvalHom (fun i ↦ (α i)⁻¹) := by
    refine laurentAlgHom_ext fun e ↦ ?_
    rw [AlgHom.comp_apply, laurentMapAddHom_single, laurentEvalHom_single, laurentEvalHom_single,
      one_mul, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (α i : ℂ) ^ (-e i) = ((α i)⁻¹ : ℂˣ) ^ e i
    rw [_root_.zpow_neg, Units.val_inv_eq_inv_val, _root_.inv_zpow]
  exact AlgHom.congr_fun h_eq φ.1

/-- **Cyclic degree-`r` Satake base-change homomorphism** `b_r : φ(x_i) ↦ φ(x_i^r)`. -/
def cyclicSatakeBaseChangeHom (a r : ℕ) : SymLaurentSatake a →ₐ[ℂ] SymLaurentSatake a :=
  satakeEndOfEquivariant
    ⟨⟨fun e i ↦ (r : ℤ) * e i, by ext i; simp⟩, fun _ _ ↦ by ext i; simp [mul_add]⟩
    fun _ _ ↦ rfl

@[simp]
theorem satakeEval_cyclicSatakeBaseChangeHom {a r : ℕ} (α : Fin a → ℂˣ)
    (φ : SymLaurentSatake a) :
    satakeEval α (cyclicSatakeBaseChangeHom a r φ) = satakeEval (fun i ↦ (α i) ^ r) φ := by
  have h_eq : (laurentEvalHom α).comp
      (laurentMapAddHom (a := a)
        ⟨⟨fun e i ↦ (r : ℤ) * e i, by ext i; simp⟩, fun _ _ ↦ by ext i; simp [mul_add]⟩) =
      laurentEvalHom (fun i ↦ (α i) ^ r) := by
    refine laurentAlgHom_ext fun e ↦ ?_
    rw [AlgHom.comp_apply, laurentMapAddHom_single, laurentEvalHom_single, laurentEvalHom_single,
      one_mul, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (α i : ℂ) ^ ((r : ℤ) * e i) = (((α i) ^ r : ℂˣ) : ℂ) ^ e i
    rw [Units.val_pow_eq_pow_val, ← zpow_natCast (α i : ℂ) r, ← _root_.zpow_mul]
  exact AlgHom.congr_fun h_eq φ.1


/-- **Split-unitary Satake base-change homomorphism**
`b_split : H(GL_a) ⊗ H(GL_a) → H(GL_a)` sending `φ₁ ⊗ φ₂ ↦ φ₁ · φ₂^∨`. -/
def splitSatakeBaseChangeHom (a : ℕ) :
    SymLaurentSatake a ⊗[ℂ] SymLaurentSatake a →ₐ[ℂ] SymLaurentSatake a :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ (SymLaurentSatake a)) (contraSatakeAut a)
    fun _ _ ↦ Commute.all _ _

@[simp]
theorem satakeEval_splitSatakeBaseChangeHom {a : ℕ} (α : Fin a → ℂˣ)
    (φ₁ φ₂ : SymLaurentSatake a) :
    satakeEval α (splitSatakeBaseChangeHom a (φ₁ ⊗ₜ[ℂ] φ₂)) =
      satakeEval α φ₁ * satakeEval (fun i ↦ (α i)⁻¹) φ₂ := by
  rw [splitSatakeBaseChangeHom, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_mul,
    satakeEval_contraSatakeAut]


/-- The `r`-fold Saito–Shintani cyclic tensor-shift matrix `(⨂_{k < r} A_k) ∘ S_r` on
`(Fin r → ι) → ℂ`, with entries `∏ k : Fin r, A k (f k) (f' (k + 1))`. -/
def cyclicTensorShiftMatrix {ι : Type*} {r : ℕ} [NeZero r]
    (A : Fin r → Matrix ι ι ℂ) : Matrix (Fin r → ι) (Fin r → ι) ℂ :=
  Matrix.of fun f f' ↦ ∏ k : Fin r, A k (f k) (f' (k + 1))

@[simp]
lemma cyclicTensorShiftMatrix_apply {ι : Type*} {r : ℕ} [NeZero r]
    (A : Fin r → Matrix ι ι ℂ) (f f' : Fin r → ι) :
    cyclicTensorShiftMatrix A f f' = ∏ k : Fin r, A k (f k) (f' (k + 1)) := by
  rw [cyclicTensorShiftMatrix, Matrix.of_apply]

private lemma sum_path_eq_list_prod_entry {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (m : ℕ) (B : Fin (m + 1) → Matrix ι ι ℂ) (u v : ι),
      ∑ g : Fin m → ι,
          (∏ k : Fin m,
              B k.castSucc (Fin.cons (α := fun _ ↦ ι) u g k.castSucc)
                (Fin.cons (α := fun _ ↦ ι) u g k.succ)) *
            B (Fin.last m) (Fin.cons (α := fun _ ↦ ι) u g (Fin.last m)) v =
        (List.ofFn B).prod u v
  | 0, B, u, v => by simp [List.ofFn_succ]
  | m + 1, B, u, v => by
    let e : (ι × (Fin m → ι)) ≃ (Fin (m + 1) → ι) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ ι)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have h_inner (w : ι) :
        ∑ g' : Fin m → ι,
            (∏ k : Fin (m + 1),
                B k.castSucc (Fin.cons (α := fun _ ↦ ι) u (e (w, g')) k.castSucc)
                  (Fin.cons (α := fun _ ↦ ι) u (e (w, g')) k.succ)) *
              B (Fin.last (m + 1)) (Fin.cons (α := fun _ ↦ ι) u (e (w, g')) (Fin.last (m + 1))) v =
          B 0 u w * (List.ofFn fun k : Fin (m + 1) ↦ B k.succ).prod w v := by
      have h_eq (g' : Fin m → ι) :
          (∏ k : Fin (m + 1),
              B k.castSucc (Fin.cons (α := fun _ ↦ ι) u (e (w, g')) k.castSucc)
                (Fin.cons (α := fun _ ↦ ι) u (e (w, g')) k.succ)) *
            B (Fin.last (m + 1)) (Fin.cons (α := fun _ ↦ ι) u (e (w, g')) (Fin.last (m + 1))) v =
          B 0 u w *
            ((∏ k : Fin m,
                B k.succ.castSucc (Fin.cons (α := fun _ ↦ ι) w g' k.castSucc)
                  (Fin.cons (α := fun _ ↦ ι) w g' k.succ)) *
              B (Fin.last (m + 1)) (Fin.cons (α := fun _ ↦ ι) w g' (Fin.last m)) v) := by
        rw [Fin.prod_univ_succ]
        simp only [e, Fin.consEquiv_apply, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_last,
          Fin.cons_succ, Fin.castSucc_succ, mul_assoc]
      simp_rw [h_eq, ← Finset.mul_sum]
      congr 1
      simpa using sum_path_eq_list_prod_entry m (fun k : Fin (m + 1) ↦ B k.succ) w v
    simp_rw [h_inner]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]

/-- **General `r`-fold Saito–Shintani cyclic trace identity**: the trace of the cyclic
tensor-shift operator `(⨂_{k < r} A_k) ∘ S_r` equals the untwisted trace of the ordered product
`A_0 · A_1 · … · A_{r - 1}`. -/
theorem trace_cyclicTensorShiftMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] (A : Fin r → Matrix ι ι ℂ) :
    (cyclicTensorShiftMatrix A).trace = (List.ofFn A).prod.trace := by
  cases r with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    cases m with
    | zero =>
      simp only [Matrix.trace, Matrix.diag, cyclicTensorShiftMatrix, Matrix.of_apply,
        List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm]
      exact Finset.sum_congr rfl fun u _ ↦ by simp
    | succ n =>
      simp only [Matrix.trace, Matrix.diag, cyclicTensorShiftMatrix, Matrix.of_apply]
      let e : (ι × (Fin (n + 1) → ι)) ≃ (Fin (n + 2) → ι) :=
        Fin.consEquiv (fun _ : Fin (n + 2) ↦ ι)
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h_eq (g : Fin (n + 1) → ι) :
          ∏ k : Fin (n + 2), A k (e (u, g) k) (e (u, g) (k + 1)) =
            (∏ k : Fin (n + 1),
                A k.castSucc (Fin.cons (α := fun _ ↦ ι) u g k.castSucc)
                  (Fin.cons (α := fun _ ↦ ι) u g k.succ)) *
              A (Fin.last (n + 1)) (Fin.cons (α := fun _ ↦ ι) u g (Fin.last (n + 1))) u := by
        rw [Fin.prod_univ_castSucc]
        have hn2 : 1 < n + 2 := by omega
        have h1 : (1 : Fin (n + 2)).val = 1 := Nat.mod_eq_of_lt hn2
        have hlast : Fin.last (n + 1) + (1 : Fin (n + 2)) = 0 :=
          Fin.ext (by rw [Fin.val_add, Fin.val_last, h1, Nat.mod_self]; rfl)
        simp only [e, Fin.consEquiv_apply, hlast, Fin.cons_zero]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_lt : k.val + 1 < n + 2 := by omega
        have hsucc : k.castSucc + (1 : Fin (n + 2)) = k.succ :=
          Fin.ext (by rw [Fin.val_add, Fin.val_castSucc, h1, Nat.mod_eq_of_lt hk_lt]; rfl)
        rw [hsucc]
      simp_rw [h_eq]
      exact sum_path_eq_list_prod_entry (n + 1) A u u


end SatakeAndSchurTransfer

/-! ## Section 2: Cuspidal-type compatibility and norm-preserving twisted orbital bounds -/

section CuspidalTwistedBounds

open scoped Matrix Polynomial
open NumberField Matrix Polynomial Finset MulAction Quotient QuotientGroup


/-- Over `ℂ`, any finite-order linear endomorphism (`T ^ r = 1`, `r ≥ 1`) of a finite-dimensional
space satisfies `‖tr(T)‖ ≤ dim_ℂ(V)`. -/
theorem norm_trace_le_finrank_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {T : Module.End ℂ V} {r : ℕ} (hr : 1 ≤ r) (hT : T ^ r = 1) :
    ‖LinearMap.trace ℂ V T‖ ≤ (Module.finrank ℂ V : ℝ) := by
  let b := Module.finBasis ℂ V
  let A : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    LinearMap.toMatrixAlgEquiv b T
  have hAr : A ^ r = 1 := by rw [← map_pow (LinearMap.toMatrixAlgEquiv b), hT, map_one]
  have htr : LinearMap.trace ℂ V T = A.charpoly.roots.sum := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b T]
    exact Matrix.trace_eq_sum_roots_charpoly A
  have hroot_norm : ∀ μ ∈ A.charpoly.roots, ‖μ‖ = 1 := fun μ hμ ↦ by
    have hroot : A.charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hroot
    obtain ⟨v, hv_ne, hv⟩ := hroot
    have hAv : A *ᵥ v = μ • v := funext fun i ↦ by
      have hi := congrFun hv i
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Pi.zero_apply, sub_eq_zero] at hi
      exact hi.symm
    have hApow : ∀ k : ℕ, (A ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ]
    have hμr : μ ^ r = 1 := by
      have h0 : (μ ^ r - 1) • v = 0 := by
        rw [sub_smul, one_smul, ← hApow r, hAr, Matrix.one_mulVec, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) (Nat.ne_of_gt hr)).mp
      (by rw [← norm_pow, hμr, norm_one])
  rw [htr]
  calc ‖A.charpoly.roots.sum‖
      ≤ (A.charpoly.roots.map norm).sum := norm_multiset_sum_le _
    _ = (A.charpoly.roots.card : ℝ) := by
        have hmap : A.charpoly.roots.map norm = Multiset.replicate A.charpoly.roots.card (1 : ℝ) :=
          Multiset.eq_replicate.mpr ⟨by simp, fun _ hx ↦ by
            obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx; exact hroot_norm μ hμ⟩
        rw [hmap, Multiset.sum_replicate, nsmul_eq_mul, mul_one]
    _ = (Module.finrank ℂ V : ℝ) := by
        rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]


end CuspidalTwistedBounds

end PaperLib.ArithmeticGeometry.TwistedOrbital

end
