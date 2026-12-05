/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.ZariskiMultiplicity
public import Mathlib.RingTheory.MvPolynomial.Ideal

import Mathlib.RingTheory.LocalRing.Quotient
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Holomorphic Function Germs, Coordinate Derivations, Jet Quotients, and Automorphism Lifting

For the regular local UFD $\mathcal{O}_{\mathbb{C}^n, 0} = \mathrm{analyticGerms}\;\mathbb{C}\;0$ of
convergent holomorphic function germs at $0 \in \mathbb{C}^n$, this module develops centered
holomorphic coordinates (`holomorphicCoord`), commuting partial derivations (`analyticCoordDeriv`)
with chain rule, polynomial-to-germ jet and co-Artinian quotient algebra isomorphisms
(`quotientMaximalIdealPowAlgEquiv`, `quotientIdealMapMvPolynomialToGermAlgEquiv`), the universal
coordinate basis of $\mathbb{C}$-derivations (`derivation_eq_sum_analyticCoordDeriv`), Saito--Yau
logarithmic-derivative vanishing, automatic locality of scalar germ algebra maps
(`instIsLocalHomAlgHom`), biholomorphic realization of automorphisms
(`exists_openPartialHomeomorph_of_algEquiv`), and ambient lifting of singular quotient isomorphisms
(`exists_algEquiv_of_quotient_algEquiv`).

## Main declarations

- `SingularityTheory.holomorphicCoord`, `SingularityTheory.maximalIdeal_eq_span_holomorphicCoord`,
  `SingularityTheory.irreducible_holomorphicCoord`, `SingularityTheory.analyticCoordDeriv`,
  `SingularityTheory.analyticCoordDeriv_pullbackAlgHom`
- `SingularityTheory.mvPolynomialToGerm_mem_maximalIdeal_pow_iff`,
  `SingularityTheory.exists_mvPolynomial_sub_mem_maximalIdeal_pow`,
  `SingularityTheory.quotientMaximalIdealPowAlgEquiv`,
  `SingularityTheory.quotientIdealMapMvPolynomialToGermAlgEquiv`
- `SingularityTheory.derivation_eq_sum_analyticCoordDeriv`,
  `SingularityTheory.eq_zero_of_mem_maximalIdeal_of_forall_analyticCoordDeriv_mem_span`
- `SingularityTheory.eval_algHom_apply`, `SingularityTheory.instIsLocalHomAlgHom`,
  `SingularityTheory.existsUnique_algHom_holomorphicCoord`,
  `SingularityTheory.liftHolomorphicCoord`,
  `SingularityTheory.exists_openPartialHomeomorph_of_algEquiv`,
  `SingularityTheory.exists_algEquiv_of_quotient_algEquiv`
-/

public section
open Filter Function Set Topology TauCeti TauCeti.analyticGerms
namespace SingularityTheory

private lemma eq_zero_of_forall_mem_maximalIdeal_pow {n : ℕ} {φ : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : ∀ k : ℕ, φ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k) : φ = 0 := by
  rw [← Submodule.mem_bot (R := analyticGerms ℂ (0 : Fin n → ℂ)),
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing
      (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top, Ideal.mem_iInf]; exact h

/-! ### 1. Coordinate Germs and Partial Derivations on $\mathcal{O}_{\mathbb{C}^n, 0}$ -/
section CoordinatesAndDerivations
/-- The $i$-th standard holomorphic coordinate germ $z_i \in \mathcal{O}_{\mathbb{C}^n, 0}$. -/
noncomputable def holomorphicCoord (n : ℕ) (i : Fin n) : analyticGerms ℂ (0 : Fin n → ℂ) :=
  coordGerm 0 (ContinuousLinearMap.proj i)

/-- Definitional unfolding of `holomorphicCoord` in terms of `coordGerm`. -/
theorem holomorphicCoord_def (n : ℕ) (i : Fin n) :
    holomorphicCoord n i = coordGerm 0 (ContinuousLinearMap.proj i) := by rfl

@[simp] theorem coe_holomorphicCoord (n : ℕ) (i : Fin n) :
    ((holomorphicCoord n i : analyticGerms ℂ (0 : Fin n → ℂ)) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = (fun z : Fin n → ℂ ↦ z i) := by
  rw [holomorphicCoord_def, coe_coordGerm]; exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp)

/-- The germ at `0` of the $i$-th coordinate projection `z ↦ z i` equals `holomorphicCoord n i`. -/
theorem ofAnalyticAt_proj {n : ℕ} (i : Fin n) (hf : AnalyticAt ℂ (fun z : Fin n → ℂ ↦ z i) 0) :
    ofAnalyticAt (fun z ↦ z i) hf = holomorphicCoord n i :=
  Subtype.ext (by rw [coe_ofAnalyticAt, coe_holomorphicCoord])

@[simp, grind =] theorem mvPolynomialToGerm_X {n : ℕ} (i : Fin n) :
    mvPolynomialToGerm n (MvPolynomial.X i) = holomorphicCoord n i := Subtype.ext <| by
  rw [mvPolynomialToGerm_apply, coe_ofAnalyticAt, coe_holomorphicCoord]
  exact Germ.coe_eq.2 (.of_forall fun _ ↦ MvPolynomial.eval_X i)

/-- `mvPolynomialToGerm n` coincides with `MvPolynomial.aeval (holomorphicCoord n)`. -/
theorem mvPolynomialToGerm_eq_aeval (n : ℕ) :
    mvPolynomialToGerm n = MvPolynomial.aeval (holomorphicCoord n) :=
  MvPolynomial.algHom_ext fun i ↦ by rw [mvPolynomialToGerm_X, MvPolynomial.aeval_X]

@[simp, grind =] theorem eval_holomorphicCoord (n : ℕ) (i : Fin n) :
    eval 0 (holomorphicCoord n i) = 0 := by rw [holomorphicCoord_def, eval_coordGerm]

@[simp, grind =] theorem germFDeriv_holomorphicCoord (n : ℕ) (i : Fin n) :
    germFDeriv 0 (holomorphicCoord n i) = ContinuousLinearMap.proj i := by
  rw [holomorphicCoord_def, germFDeriv_coordGerm]

/-- Every coordinate germ `holomorphicCoord n i` belongs to the maximal ideal. -/
theorem holomorphicCoord_mem_maximalIdeal (n : ℕ) (i : Fin n) :
    holomorphicCoord n i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
  rw [mem_maximalIdeal_iff, eval_holomorphicCoord]

/-- No coordinate germ `holomorphicCoord n i` belongs to $\mathfrak{m}^2$. -/
theorem holomorphicCoord_notMem_maximalIdeal_sq (n : ℕ) (i : Fin n) :
    holomorphicCoord n i ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 := by
  intro hmem; have hdf := (mem_maximalIdeal_sq_iff.mp hmem).2
  rw [germFDeriv_holomorphicCoord] at hdf
  have h1 : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i) (Pi.single i 1) = 0 := by
    rw [hdf]; rfl
  simp at h1

/-- Every coordinate germ `holomorphicCoord n i` is nonzero in `analyticGerms ℂ (0 : Fin n → ℂ)`. -/
theorem holomorphicCoord_ne_zero (n : ℕ) (i : Fin n) : holomorphicCoord n i ≠ 0 :=
  fun h0 ↦ holomorphicCoord_notMem_maximalIdeal_sq n i (h0 ▸ zero_mem _)

/-- The maximal ideal of `analyticGerms ℂ (0 : Fin n → ℂ)` is generated by `holomorphicCoord n`. -/
theorem maximalIdeal_eq_span_holomorphicCoord (n : ℕ) :
    IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) =
      Ideal.span (Set.range (holomorphicCoord n)) := by
  rw [maximalIdeal_eq_span_coordGerm (Pi.basisFun ℂ (Fin n)) 0]; rfl

/-- Every coordinate germ `holomorphicCoord n i` is irreducible in `analyticGerms ℂ 0`. -/
theorem irreducible_holomorphicCoord (n : ℕ) (i : Fin n) : Irreducible (holomorphicCoord n i) := by
  refine ⟨fun hu ↦ absurd (eval_holomorphicCoord n i) (analyticGerms.isUnit_iff.mp hu),
    fun a b hab ↦ ?_⟩
  by_contra! hnu
  have ha := mem_maximalIdeal_iff.mpr (not_not.mp (analyticGerms.isUnit_iff.not.mp hnu.1))
  have hb := mem_maximalIdeal_iff.mpr (not_not.mp (analyticGerms.isUnit_iff.not.mp hnu.2))
  refine holomorphicCoord_notMem_maximalIdeal_sq n i ?_
  rw [hab, pow_two]; exact Ideal.mul_mem_mul ha hb

/-- For `f : (Fin n → ℂ) → ℂ` holomorphic at `a`, `z ↦ fderiv ℂ f z (Pi.single j 1)` is
holomorphic at `a`. -/
theorem analyticAt_fderiv_single {n : ℕ} {f : (Fin n → ℂ) → ℂ} {a : Fin n → ℂ}
    (hf : AnalyticAt ℂ f a) (j : Fin n) :
    AnalyticAt ℂ (fun z ↦ fderiv ℂ f z (Pi.single j 1)) a := by
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).analyticAt _).comp hf.fderiv

private noncomputable def analyticCoordDerivFun (n : ℕ) (j : Fin n)
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) : analyticGerms ℂ (0 : Fin n → ℂ) :=
  ⟨(φ : Germ (𝓝 (0 : Fin n → ℂ)) ℂ).liftOn
      (fun f ↦ ((fun z ↦ fderiv ℂ f z (Pi.single j (1 : ℂ))) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ))
      (fun f₁ f₂ h ↦ Germ.coe_eq.mpr <|
        show (fun z ↦ fderiv ℂ f₁ z (Pi.single j (1 : ℂ))) =ᶠ[𝓝 (0 : Fin n → ℂ)]
            fun z ↦ fderiv ℂ f₂ z (Pi.single j (1 : ℂ)) from
          h.eventuallyEq_nhds.mono fun _ hz ↦
            congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j (1 : ℂ))) hz.fderiv_eq), by
    obtain ⟨f, hf, hφ⟩ := mem_analyticGerms_iff.mp φ.2
    rw [← hφ]; exact coe_mem_analyticGerms.mpr (analyticAt_fderiv_single hf j)⟩

private lemma analyticCoordDerivFun_ofAnalyticAt {n : ℕ} (j : Fin n) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) : analyticCoordDerivFun n j (ofAnalyticAt f hf) =
      ofAnalyticAt (fun z ↦ fderiv ℂ f z (Pi.single j 1)) (analyticAt_fderiv_single hf j) :=
  Subtype.ext (by dsimp only [analyticCoordDerivFun]; rw [coe_ofAnalyticAt, coe_ofAnalyticAt]; rfl)

/-- The $j$-th **holomorphic coordinate partial derivation**
$\partial_{z_j} \colon \mathcal{O}_{\mathbb{C}^n, 0} \to \mathcal{O}_{\mathbb{C}^n, 0}$ sending
$[f]_0$ to $[z \mapsto Df_z(e_j)]_0$. -/
noncomputable def analyticCoordDeriv (n : ℕ) (j : Fin n) :
    Derivation ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (analyticGerms ℂ (0 : Fin n → ℂ)) where
  toFun := analyticCoordDerivFun n j
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_add, analyticCoordDerivFun_ofAnalyticAt, analyticCoordDerivFun_ofAnalyticAt,
      analyticCoordDerivFun_ofAnalyticAt, ← ofAnalyticAt_add]; refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    simp [fderiv_add hfz.differentiableAt hgz.differentiableAt]
  map_smul' c φ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
    rw [RingHom.id_apply, ← ofAnalyticAt_smul, analyticCoordDerivFun_ofAnalyticAt,
      analyticCoordDerivFun_ofAnalyticAt, ← ofAnalyticAt_smul]; refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt] with z hfz
    simp [fderiv_const_smul hfz.differentiableAt c]
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← ofAnalyticAt_one, analyticCoordDerivFun_ofAnalyticAt, ← ofAnalyticAt_zero]
    exact ofAnalyticAt_congr (.of_forall fun _ ↦ by simp)
  leibniz' φ ψ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_mul, smul_eq_mul, smul_eq_mul, analyticCoordDerivFun_ofAnalyticAt,
      analyticCoordDerivFun_ofAnalyticAt, analyticCoordDerivFun_ofAnalyticAt,
      ← ofAnalyticAt_mul, ← ofAnalyticAt_mul, ← ofAnalyticAt_add]; refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    simp [fderiv_mul hfz.differentiableAt hgz.differentiableAt]

/-- Unfolding lemma for `analyticCoordDeriv n j` on underlying filter germs. -/
theorem analyticCoordDeriv_def (n : ℕ) (j : Fin n) (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    ((analyticCoordDeriv n j φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = (φ : Germ (𝓝 (0 : Fin n → ℂ)) ℂ).liftOn
        (fun f ↦ ((fun z ↦ fderiv ℂ f z (Pi.single j (1 : ℂ))) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ))
        (fun f₁ f₂ h ↦ Germ.coe_eq.mpr <|
          show (fun z ↦ fderiv ℂ f₁ z (Pi.single j (1 : ℂ))) =ᶠ[𝓝 (0 : Fin n → ℂ)]
              fun z ↦ fderiv ℂ f₂ z (Pi.single j (1 : ℂ)) from
            h.eventuallyEq_nhds.mono fun _ hz ↦
              congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j (1 : ℂ))) hz.fderiv_eq) :=
  by rfl

@[simp, grind =] theorem analyticCoordDeriv_ofAnalyticAt {n : ℕ} (j : Fin n)
    (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) : analyticCoordDeriv n j (ofAnalyticAt f hf) =
      ofAnalyticAt (fun z ↦ fderiv ℂ f z (Pi.single j 1)) (analyticAt_fderiv_single hf j) :=
  analyticCoordDerivFun_ofAnalyticAt j f hf

@[simp, grind =] theorem eval_analyticCoordDeriv {n : ℕ} (j : Fin n)
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    eval 0 (analyticCoordDeriv n j φ) = germFDeriv 0 φ (Pi.single j 1) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  rw [analyticCoordDeriv_ofAnalyticAt, eval_ofAnalyticAt, germFDeriv_ofAnalyticAt]

/-- Expansion of `germFDeriv 0 φ v` in terms of `eval 0 (analyticCoordDeriv n j φ)`. -/
theorem germFDeriv_apply_eq_sum_eval_analyticCoordDeriv {n : ℕ}
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) (v : Fin n → ℂ) :
    germFDeriv 0 φ v = ∑ j : Fin n, v j * eval 0 (analyticCoordDeriv n j φ) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, eval_analyticCoordDeriv, smul_eq_mul]

private lemma analyticAt_coord {n : ℕ} (i : Fin n) : AnalyticAt ℂ (fun z : Fin n → ℂ ↦ z i) 0 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0

@[simp, grind =] theorem analyticCoordDeriv_holomorphicCoord {n : ℕ} (j i : Fin n) :
    analyticCoordDeriv n j (holomorphicCoord n i) = if i = j then 1 else 0 := by
  rw [← ofAnalyticAt_proj i (analyticAt_coord i), analyticCoordDeriv_ofAnalyticAt]
  have hfderiv (z : Fin n → ℂ) : fderiv ℂ (fun w : Fin n → ℂ ↦ w i) z (Pi.single j 1) =
      if i = j then 1 else 0 := by
    change fderiv ℂ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i) z
      (Pi.single j 1) = _
    rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
  split_ifs with hij
  · rw [← ofAnalyticAt_one]; refine ofAnalyticAt_congr (.of_forall fun z ↦ ?_)
    dsimp only; rw [hfderiv z]; simp only [hij, ↓reduceIte]; rfl
  · rw [← ofAnalyticAt_zero]; refine ofAnalyticAt_congr (.of_forall fun z ↦ ?_)
    dsimp only; rw [hfderiv z]; simp only [hij, ↓reduceIte]; rfl

/-- `analyticCoordDeriv n j` intertwines `mvPolynomialToGerm n` with `MvPolynomial.pderiv j`. -/
@[simp, grind =] theorem analyticCoordDeriv_mvPolynomialToGerm {n : ℕ} (j : Fin n)
    (P : MvPolynomial (Fin n) ℂ) : analyticCoordDeriv n j (mvPolynomialToGerm n P) =
      mvPolynomialToGerm n (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.pderiv_C, map_zero, ← MvPolynomial.algebraMap_eq,
      (mvPolynomialToGerm n).commutes c, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i ih =>
    rw [map_mul, Derivation.leibniz, mvPolynomialToGerm_X, analyticCoordDeriv_holomorphicCoord,
      ih, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      map_mul, mvPolynomialToGerm_X, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [mul_comm, add_comm]
    · simp [hij, mul_comm]

private lemma derivation_mem_pow_of_mem_pow_succ {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) {I : Ideal A} {k : ℕ} {x : A} (hx : x ∈ I ^ (k + 1)) :
    D x ∈ I ^ k := by simpa [smul_eq_mul] using D.apply_mem_pow_smul_top_of_mem_pow_succ hx

/-- Every coordinate partial derivation maps $\mathfrak{m}^{k+1}$ into $\mathfrak{m}^k$. -/
theorem analyticCoordDeriv_mem_maximalIdeal_pow {n k : ℕ} (j : Fin n)
    {φ : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hφ : φ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ (k + 1)) :
    analyticCoordDeriv n j φ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k :=
  derivation_mem_pow_of_mem_pow_succ (analyticCoordDeriv n j) hφ

/-- **Multivariable analytic chain rule** for `analyticCoordDeriv` along `pullback`. -/
@[simp, grind =] theorem analyticCoordDeriv_pullback {m n : ℕ} (k : Fin m)
    (g : (Fin m → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    analyticCoordDeriv m k (pullback g hg hg0 φ) =
      ∑ j : Fin n, pullback g hg hg0 (analyticCoordDeriv n j φ) *
        analyticCoordDeriv m k (ofAnalyticAt (fun x ↦ g x j)
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt _).comp
            hg)) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  rw [pullback_ofAnalyticAt, analyticCoordDeriv_ofAnalyticAt]
  have hgj (j : Fin n) : AnalyticAt ℂ (fun x ↦ g x j) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt _).comp hg
  have hsum_an := Finset.analyticAt_sum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
    (((analyticAt_fderiv_single hf j).comp_of_eq hg hg0).mul (analyticAt_fderiv_single (hgj j) k))
  have hsum_germ : (∑ j : Fin n, pullback g hg hg0 (analyticCoordDeriv n j (ofAnalyticAt f hf)) *
      analyticCoordDeriv m k (ofAnalyticAt (fun x ↦ g x j) (hgj j))) =
      ofAnalyticAt _ hsum_an := Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum, coe_ofAnalyticAt,
      ← Germ.coe_coeRingHom (l := 𝓝 (0 : Fin m → ℂ)), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Germ.coe_coeRingHom, analyticCoordDeriv_ofAnalyticAt, pullback_ofAnalyticAt,
      analyticCoordDeriv_ofAnalyticAt, ← ofAnalyticAt_mul, coe_ofAnalyticAt]
  rw [hsum_germ]; refine ofAnalyticAt_congr ?_
  filter_upwards [hg.eventually_analyticAt,
    hg.continuousAt.tendsto.eventually (hg0.symm ▸ hf.eventually_analyticAt)] with x hgx hfgx
  rw [Finset.sum_apply, fderiv_comp x hfgx.differentiableAt hgx.differentiableAt,
    ContinuousLinearMap.comp_apply]
  set w : Fin n → ℂ := fderiv ℂ g x (Pi.single k 1)
  conv_lhs => rw [pi_eq_sum_univ' w]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwj : fderiv ℂ (fun y ↦ g y j) x (Pi.single k 1) = w j :=
    congrArg (fun L : (Fin m → ℂ) →L[ℂ] ℂ ↦ L (Pi.single k 1))
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).hasFDerivAt.comp x
        hgx.differentiableAt.hasFDerivAt).fderiv)
  rw [map_smul, smul_eq_mul, Pi.mul_apply, Function.comp_apply, hwj, mul_comm]

/-- **Multivariable analytic chain rule** for `analyticCoordDeriv` along `pullbackAlgHom`. -/
theorem analyticCoordDeriv_pullbackAlgHom {m n : ℕ} (k : Fin m)
    (g : (Fin m → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    analyticCoordDeriv m k (pullbackAlgHom g hg hg0 φ) =
      ∑ j : Fin n, pullbackAlgHom g hg hg0 (analyticCoordDeriv n j φ) *
        analyticCoordDeriv m k (ofAnalyticAt (fun x ↦ g x j)
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt _).comp
            hg)) := by
  simpa only [pullbackAlgHom_apply] using analyticCoordDeriv_pullback k g hg hg0 φ
end CoordinatesAndDerivations

/-! ### 2. Polynomial-to-Germ Jet Quotient Isomorphisms -/
section JetQuotients
/-- A polynomial $P \in \mathbb{C}[z_0, \dots, z_{n-1}]$ maps into $\mathfrak{m}^k$ iff
$P \in (z_0, \dots, z_{n-1})^k$. -/
@[simp, grind =] theorem mvPolynomialToGerm_mem_maximalIdeal_pow_iff {n k : ℕ}
    {P : MvPolynomial (Fin n) ℂ} :
    mvPolynomialToGerm n P ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k ↔
      P ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ k := by
  rw [← natCast_le_germMultiplicity_iff, germMultiplicity_mvPolynomialToGerm,
    mvPolynomialMultiplicity_def, MvPolynomial.mem_pow_idealOfVars_iff']
  refine ⟨fun h d hd ↦ ?_, fun h ↦ MvPowerSeries.nat_le_order fun d hd ↦ ?_⟩
  · rw [← MvPolynomial.coeff_coe]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) h)
  · rw [MvPolynomial.coeff_coe]; exact h d hd

private lemma exists_mvPolynomial_step_mem_maximalIdeal_pow {n k : ℕ}
    {ψ : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hψ : ψ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k) :
    ∃ Q : MvPolynomial (Fin n) ℂ,
      ψ - mvPolynomialToGerm n Q ∈
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ (k + 1) := by
  induction k generalizing ψ with
  | zero =>
    refine ⟨MvPolynomial.C (eval 0 ψ), ?_⟩
    rw [zero_add, pow_one, mem_maximalIdeal_iff, map_sub, eval_mvPolynomialToGerm,
      MvPolynomial.eval_C, sub_self]
  | succ k ih =>
    rw [pow_succ'] at hψ
    refine Submodule.mul_induction_on hψ (fun m hm ω hω ↦ ?_)
      (fun x y ⟨Qx, hQx⟩ ⟨Qy, hQy⟩ ↦ ⟨Qx + Qy, by
        rw [show x + y - mvPolynomialToGerm n (Qx + Qy) =
          (x - mvPolynomialToGerm n Qx) + (y - mvPolynomialToGerm n Qy) by rw [map_add]; ring]
        exact add_mem hQx hQy⟩)
    let b := Pi.basisFun ℂ (Fin n)
    obtain ⟨q, hm_eq, -⟩ := exists_eq_sum_coordGerm_mul b (mem_maximalIdeal_iff.mp hm)
    obtain ⟨Q₀, hQ₀⟩ := ih hω
    let L : MvPolynomial (Fin n) ℂ := ∑ i, MvPolynomial.C (eval 0 (q i)) * MvPolynomial.X i
    have hb (i : Fin n) : coordGerm (0 : Fin n → ℂ) (LinearMap.toContinuousLinearMap (b.coord i)) =
        holomorphicCoord n i := rfl
    have hmL : m - mvPolynomialToGerm n L ∈
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 := by
      rw [show m - mvPolynomialToGerm n L = ∑ i : Fin n, holomorphicCoord n i *
          (q i - algebraMap ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (eval 0 (q i))) by
        rw [hm_eq]; simp only [hb, L, map_sum, map_mul, mvPolynomialToGerm_X,
          ← MvPolynomial.algebraMap_eq, (mvPolynomialToGerm n).commutes, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, pow_two]
      refine sum_mem fun i _ ↦ Ideal.mul_mem_mul (holomorphicCoord_mem_maximalIdeal n i) ?_
      rw [mem_maximalIdeal_iff, map_sub, eval_algebraMap, sub_self]
    have hL_mem : mvPolynomialToGerm n L ∈
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
      simp only [L, map_sum, map_mul, mvPolynomialToGerm_X]
      exact sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (holomorphicCoord_mem_maximalIdeal n i)
    refine ⟨L * Q₀, ?_⟩
    rw [show m * ω - mvPolynomialToGerm n (L * Q₀) =
      (m - mvPolynomialToGerm n L) * ω + mvPolynomialToGerm n L * (ω - mvPolynomialToGerm n Q₀) by
        rw [map_mul]; ring]
    exact add_mem (by rw [show k + 1 + 1 = 2 + k by omega, pow_add]; exact Ideal.mul_mem_mul hmL hω)
      (by rw [pow_succ']; exact Ideal.mul_mem_mul hL_mem hQ₀)

/-- **Polynomial Taylor jet approximation** modulo $\mathfrak{m}^k$ in
`analyticGerms ℂ (0 : Fin n → ℂ)`. -/
theorem exists_mvPolynomial_sub_mem_maximalIdeal_pow (n k : ℕ)
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) : ∃ P : MvPolynomial (Fin n) ℂ,
      φ - mvPolynomialToGerm n P ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k :=
  by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih; obtain ⟨Q, hQ⟩ := exists_mvPolynomial_step_mem_maximalIdeal_pow hP
    exact ⟨P + Q, by simpa [map_add, sub_sub] using hQ⟩

/-- Extension of `MvPolynomial.idealOfVars (Fin n) ℂ` along `mvPolynomialToGerm n` equals
$\mathfrak{m}$. -/
theorem map_mvPolynomialToGerm_idealOfVars (n : ℕ) :
    Ideal.map (mvPolynomialToGerm n) (MvPolynomial.idealOfVars (Fin n) ℂ) =
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp,
    maximalIdeal_eq_span_holomorphicCoord]; congr 1; ext φ; simp [Function.comp_def]

/-- Extension of `MvPolynomial.idealOfVars (Fin n) ℂ ^ k` along `mvPolynomialToGerm n` equals
$\mathfrak{m}^k$. -/
theorem map_mvPolynomialToGerm_idealOfVars_pow (n k : ℕ) :
    Ideal.map (mvPolynomialToGerm n) (MvPolynomial.idealOfVars (Fin n) ℂ ^ k) =
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k := by
  rw [Ideal.map_pow, map_mvPolynomialToGerm_idealOfVars]

/-- **Canonical $k$-jet algebra isomorphism**
$\mathbb{C}[z_0, \dots, z_{n-1}] \mathbin{/} (z_0, \dots, z_{n-1})^k \simeq_{\mathbb{C}}
\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} \mathfrak{m}^k$. -/
noncomputable def quotientMaximalIdealPowAlgEquiv (n k : ℕ) :
    (MvPolynomial (Fin n) ℂ ⧸ MvPolynomial.idealOfVars (Fin n) ℂ ^ k) ≃ₐ[ℂ]
      (analyticGerms ℂ (0 : Fin n → ℂ) ⧸
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k) := by
  let I₀ := MvPolynomial.idealOfVars (Fin n) ℂ ^ k
  let 𝔪k := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k
  let f := Ideal.Quotient.liftₐ I₀ ((Ideal.Quotient.mkₐ ℂ 𝔪k).comp (mvPolynomialToGerm n))
    fun P hP ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (mvPolynomialToGerm_mem_maximalIdeal_pow_iff.mpr hP)
  refine AlgEquiv.ofBijective f ⟨?_, fun y ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq; obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk 𝔪k (mvPolynomialToGerm n P) = 0 at hq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (mvPolynomialToGerm_mem_maximalIdeal_pow_iff.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq))
  · obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hP⟩ := exists_mvPolynomial_sub_mem_maximalIdeal_pow n k φ
    exact ⟨Ideal.Quotient.mk I₀ P, Ideal.Quotient.eq.mpr (by simpa using neg_mem hP)⟩

@[simp, grind =] theorem quotientMaximalIdealPowAlgEquiv_mk (n k : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    quotientMaximalIdealPowAlgEquiv n k
      (Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin n) ℂ ^ k) P) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k)
        (mvPolynomialToGerm n P) := by rfl

@[simp, grind =] theorem quotientMaximalIdealPowAlgEquiv_symm_mk (n k : ℕ)
    (P : MvPolynomial (Fin n) ℂ) : (quotientMaximalIdealPowAlgEquiv n k).symm
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k)
        (mvPolynomialToGerm n P)) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin n) ℂ ^ k) P :=
  (quotientMaximalIdealPowAlgEquiv n k).injective (by simp)

/-- Evaluation of `(quotientMaximalIdealPowAlgEquiv n k).symm` on any germ approximated modulo
$\mathfrak{m}^k$ by a polynomial $P$. -/
theorem quotientMaximalIdealPowAlgEquiv_symm_mk_of_sub_mem {n k : ℕ}
    {φ : analyticGerms ℂ (0 : Fin n → ℂ)} {P : MvPolynomial (Fin n) ℂ}
    (h : φ - mvPolynomialToGerm n P ∈
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k) :
    (quotientMaximalIdealPowAlgEquiv n k).symm
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k) φ) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin n) ℂ ^ k) P := by
  rw [Ideal.Quotient.eq.mpr h, quotientMaximalIdealPowAlgEquiv_symm_mk]

/-- For $J \supseteq (z_0, \dots, z_{n-1})^k$, $J \cdot \mathcal{O}_{\mathbb{C}^n, 0}$ contains
$\mathfrak{m}^k$. -/
theorem maximalIdeal_pow_le_map_mvPolynomialToGerm {n k : ℕ}
    {J : Ideal (MvPolynomial (Fin n) ℂ)} (hJ : MvPolynomial.idealOfVars (Fin n) ℂ ^ k ≤ J) :
    IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k ≤
      Ideal.map (mvPolynomialToGerm n) J := by
  rw [← map_mvPolynomialToGerm_idealOfVars_pow]; exact Ideal.map_mono hJ

/-- **Co-Artinian ideal contraction identity**: if $(z_0, \dots, z_{n-1})^k \subseteq J$, then
$(J \cdot \mathcal{O}_{\mathbb{C}^n, 0}) \cap \mathbb{C}[z_0, \dots, z_{n-1}] = J$. -/
theorem comap_map_mvPolynomialToGerm_eq_of_pow_idealOfVars_le {n k : ℕ}
    {J : Ideal (MvPolynomial (Fin n) ℂ)} (hJ : MvPolynomial.idealOfVars (Fin n) ℂ ^ k ≤ J) :
    (Ideal.map (mvPolynomialToGerm n) J).comap (mvPolynomialToGerm n) = J := by
  refine le_antisymm (fun P hP ↦ ?_) Ideal.le_comap_map
  have happrox : ∀ φ ∈ Ideal.map (mvPolynomialToGerm n) J, ∃ Q ∈ J,
      φ - mvPolynomialToGerm n Q ∈
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k := fun φ hφ ↦ by
    rw [Ideal.map] at hφ
    refine Submodule.span_induction (fun x hx ↦ ?_) ⟨0, J.zero_mem, by simp⟩
      (fun x y _ _ ⟨Qx, hQxJ, hQx⟩ ⟨Qy, hQyJ, hQy⟩ ↦ ⟨Qx + Qy, J.add_mem hQxJ hQyJ, by
        rw [show x + y - mvPolynomialToGerm n (Qx + Qy) =
          (x - mvPolynomialToGerm n Qx) + (y - mvPolynomialToGerm n Qy) by rw [map_add]; ring]
        exact add_mem hQx hQy⟩) (fun ψ x _ ⟨Qx, hQxJ, hQx⟩ ↦ ?_) hφ
    · obtain ⟨Q, hQJ, rfl⟩ := hx; exact ⟨Q, hQJ, by simp⟩
    · obtain ⟨R, hR⟩ := exists_mvPolynomial_sub_mem_maximalIdeal_pow n k ψ
      refine ⟨R * Qx, J.mul_mem_left R hQxJ, ?_⟩
      rw [smul_eq_mul, show ψ * x - mvPolynomialToGerm n (R * Qx) =
        (ψ - mvPolynomialToGerm n R) * x + mvPolynomialToGerm n R * (x - mvPolynomialToGerm n Qx) by
          rw [map_mul]; ring]
      exact add_mem (Ideal.mul_mem_right _ _ hR) (Ideal.mul_mem_left _ _ hQx)
  obtain ⟨Q, hQJ, hPQ⟩ := happrox (mvPolynomialToGerm n P) (Ideal.mem_comap.mp hP)
  rw [← map_sub, mvPolynomialToGerm_mem_maximalIdeal_pow_iff] at hPQ
  simpa using J.add_mem (hJ hPQ) hQJ

/-- **Canonical quotient algebra isomorphism**
$\mathbb{C}[z_0, \dots, z_{n-1}] \mathbin{/} J \simeq_{\mathbb{C}}
\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} (J \cdot \mathcal{O}_{\mathbb{C}^n, 0})$ for
co-Artinian $J \supseteq (z_0, \dots, z_{n-1})^k$. -/
noncomputable def quotientIdealMapMvPolynomialToGermAlgEquiv {n k : ℕ}
    {J : Ideal (MvPolynomial (Fin n) ℂ)} (hJ : MvPolynomial.idealOfVars (Fin n) ℂ ^ k ≤ J) :
    (MvPolynomial (Fin n) ℂ ⧸ J) ≃ₐ[ℂ]
      (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.map (mvPolynomialToGerm n) J) := by
  let J' := Ideal.map (mvPolynomialToGerm n) J
  let f := Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ J').comp (mvPolynomialToGerm n))
    fun P hP ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hP)
  refine AlgEquiv.ofBijective f ⟨?_, fun y ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq; obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk J' (mvPolynomialToGerm n P) = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap (f := mvPolynomialToGerm n),
      comap_map_mvPolynomialToGerm_eq_of_pow_idealOfVars_le hJ] at hq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  · obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hP⟩ := exists_mvPolynomial_sub_mem_maximalIdeal_pow n k φ
    exact ⟨Ideal.Quotient.mk J P, Ideal.Quotient.eq.mpr
      (maximalIdeal_pow_le_map_mvPolynomialToGerm hJ (by simpa using neg_mem hP))⟩

@[simp, grind =] theorem quotientIdealMapMvPolynomialToGermAlgEquiv_mk {n k : ℕ}
    {J : Ideal (MvPolynomial (Fin n) ℂ)} (hJ : MvPolynomial.idealOfVars (Fin n) ℂ ^ k ≤ J)
    (P : MvPolynomial (Fin n) ℂ) : quotientIdealMapMvPolynomialToGermAlgEquiv hJ
      (Ideal.Quotient.mk J P) =
      Ideal.Quotient.mk (Ideal.map (mvPolynomialToGerm n) J) (mvPolynomialToGerm n P) := by rfl

@[simp, grind =] theorem quotientIdealMapMvPolynomialToGermAlgEquiv_symm_mk {n k : ℕ}
    {J : Ideal (MvPolynomial (Fin n) ℂ)} (hJ : MvPolynomial.idealOfVars (Fin n) ℂ ^ k ≤ J)
    (P : MvPolynomial (Fin n) ℂ) : (quotientIdealMapMvPolynomialToGermAlgEquiv hJ).symm
      (Ideal.Quotient.mk (Ideal.map (mvPolynomialToGerm n) J) (mvPolynomialToGerm n P)) =
      Ideal.Quotient.mk J P := (quotientIdealMapMvPolynomialToGermAlgEquiv hJ).injective (by simp)
end JetQuotients

/-! ### 3. Universal Basis of $\mathbb{C}$-Derivations and Logarithmic-Derivative Vanishing -/
section DerivationsAndLogVanishing
private lemma derivation_mvPolynomialToGerm_eq_zero {n : ℕ}
    (D : Derivation ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hcoord : ∀ j : Fin n, D (holomorphicCoord n j) = 0) (P : MvPolynomial (Fin n) ℂ) :
    D (mvPolynomialToGerm n P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, (mvPolynomialToGerm n).commutes c, D.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i ih =>
    rw [map_mul, D.leibniz, mvPolynomialToGerm_X, hcoord i, ih, smul_zero, smul_zero, add_zero]

/-- **Universal coordinate basis of $\mathbb{C}$-derivations**: every $\mathbb{C}$-derivation
$D \colon \mathcal{O}_{\mathbb{C}^n, 0} \to \mathcal{O}_{\mathbb{C}^n, 0}$ expands as
$D(\varphi) = \sum_{j=0}^{n-1} D(z_j)\,\partial_{z_j} \varphi$. -/
theorem derivation_eq_sum_analyticCoordDeriv {n : ℕ}
    (D : Derivation ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (analyticGerms ℂ (0 : Fin n → ℂ)))
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    D φ = ∑ j : Fin n, D (holomorphicCoord n j) * analyticCoordDeriv n j φ := by
  let D' : Derivation ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (analyticGerms ℂ (0 : Fin n → ℂ)) :=
    D - ∑ j : Fin n, D (holomorphicCoord n j) • analyticCoordDeriv n j
  have hD'_coord (i : Fin n) : D' (holomorphicCoord n i) = 0 := by
    simp [D', analyticCoordDeriv_holomorphicCoord]
  have hD'_zero : D' φ = 0 := eq_zero_of_forall_mem_maximalIdeal_pow fun N ↦ by
    obtain ⟨P, hP⟩ := exists_mvPolynomial_sub_mem_maximalIdeal_pow n (N + 1) φ
    rw [show φ = mvPolynomialToGerm n P + (φ - mvPolynomialToGerm n P) by ring, map_add,
      derivation_mvPolynomialToGerm_eq_zero D' hD'_coord P, zero_add]
    exact derivation_mem_pow_of_mem_pow_succ D' hP
  simpa [D', sub_eq_zero, smul_eq_mul] using hD'_zero

/-- Two $\mathbb{C}$-derivations of $\mathcal{O}_{\mathbb{C}^n, 0}$ are equal if they agree on all
`holomorphicCoord n j`. -/
theorem derivation_ext_holomorphicCoord {n : ℕ}
    {D₁ D₂ : Derivation ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (analyticGerms ℂ (0 : Fin n → ℂ))}
    (h : ∀ j : Fin n, D₁ (holomorphicCoord n j) = D₂ (holomorphicCoord n j)) : D₁ = D₂ :=
  Derivation.ext fun φ ↦ by
    rw [derivation_eq_sum_analyticCoordDeriv D₁ φ, derivation_eq_sum_analyticCoordDeriv D₂ φ]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- Schwarz symmetry of holomorphic coordinate partial derivations:
$\partial_{z_i}(\partial_{z_j} \varphi) = \partial_{z_j}(\partial_{z_i} \varphi)$. -/
theorem analyticCoordDeriv_comm {n : ℕ} (i j : Fin n) (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    analyticCoordDeriv n i (analyticCoordDeriv n j φ) =
      analyticCoordDeriv n j (analyticCoordDeriv n i φ) := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_maximalIdeal_pow fun N ↦ ?_)
  obtain ⟨P, hP⟩ := exists_mvPolynomial_sub_mem_maximalIdeal_pow n (N + 2) φ
  set R := φ - mvPolynomialToGerm n P
  have hP_comm : analyticCoordDeriv n i (analyticCoordDeriv n j (mvPolynomialToGerm n P)) =
      analyticCoordDeriv n j (analyticCoordDeriv n i (mvPolynomialToGerm n P)) := by
    simp only [analyticCoordDeriv_mvPolynomialToGerm, MvPolynomial.pderiv_comm]
  rw [show φ = mvPolynomialToGerm n P + R by simp [R], map_add, map_add, map_add, map_add,
    hP_comm, add_sub_add_left_eq_sub]
  exact sub_mem
    (analyticCoordDeriv_mem_maximalIdeal_pow i (analyticCoordDeriv_mem_maximalIdeal_pow j hP))
    (analyticCoordDeriv_mem_maximalIdeal_pow j (analyticCoordDeriv_mem_maximalIdeal_pow i hP))

/-- **Logarithmic-derivative vanishing criterion** (Saito--Yau): if $\varphi \in \mathfrak{m}$ in
$\mathcal{O}_{\mathbb{C}^n, 0}$ satisfies $\partial_{z_j} \varphi \in (\varphi)$ for every $j$,
then $\varphi = 0$. -/
theorem eq_zero_of_mem_maximalIdeal_of_forall_analyticCoordDeriv_mem_span {n : ℕ}
    {φ : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hφ : φ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hderiv : ∀ j : Fin n, analyticCoordDeriv n j φ ∈ Ideal.span {φ}) : φ = 0 := by
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  refine eq_zero_of_forall_mem_maximalIdeal_pow fun m ↦ ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | k
    · rwa [pow_one]
    · have hspan_le : Ideal.span {φ} ≤ 𝔪 ^ (k + 1) := by rwa [Ideal.span_singleton_le_iff_mem]
      obtain ⟨P, hR⟩ := exists_mvPolynomial_sub_mem_maximalIdeal_pow n (k + 2) φ
      set R := φ - mvPolynomialToGerm n P
      have hP1 : P ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ 1 := by
        rw [← mvPolynomialToGerm_mem_maximalIdeal_pow_iff, pow_one]
        simpa [R] using sub_mem hφ (Ideal.pow_le_self (by omega) hR)
      have hpderiv (j : Fin n) :
          MvPolynomial.pderiv j P ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ (k + 1) := by
        rw [← mvPolynomialToGerm_mem_maximalIdeal_pow_iff,
          ← analyticCoordDeriv_mvPolynomialToGerm,
          show mvPolynomialToGerm n P = φ - R by simp [R], map_sub]
        exact sub_mem (hspan_le (hderiv j)) (analyticCoordDeriv_mem_maximalIdeal_pow j hR)
      have hP_next : P ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ (k + 2) := by
        rw [MvPolynomial.mem_pow_idealOfVars_iff']; intro d hd
        by_cases hd0 : d = 0
        · subst hd0; exact (MvPolynomial.mem_pow_idealOfVars_iff' 1 P).mp hP1 0 (by simp)
        · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd0
          let d' : Fin n →₀ ℕ := d - Finsupp.single j 1
          have hd'_add : d' + Finsupp.single j 1 = d :=
            Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hj)
          have hd'_deg : d'.degree < k + 1 := by
            have hdeg := congrArg Finsupp.degree hd'_add
            rw [map_add, Finsupp.degree_single] at hdeg; omega
          have hc0 := (MvPolynomial.mem_pow_idealOfVars_iff' (k + 1) _).mp (hpderiv j) d' hd'_deg
          rw [MvPolynomial.coeff_pderiv, hd'_add] at hc0
          exact (mul_eq_zero.mp hc0).resolve_right (by exact_mod_cast Nat.succ_ne_zero (d' j))
      rw [show φ = mvPolynomialToGerm n P + R by simp [R]]
      exact add_mem (mvPolynomialToGerm_mem_maximalIdeal_pow_iff.mpr hP_next) hR
end DerivationsAndLogVanishing

/-! ### 4. Origin-Fixing Biholomorphisms and $\mathbb{C}$-Algebra Automorphisms -/
section GeneralLocality
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a : E} {b : F}
/-- **Automatic base-point preservation**: every `𝕜`-algebra homomorphism between scalar analytic
germ rings commutes with base-point evaluation. -/
@[scoped simp, scoped grind =] theorem eval_algHom_apply
    (Ψ : analyticGerms 𝕜 a →ₐ[𝕜] analyticGerms 𝕜 b) (φ : analyticGerms 𝕜 a) :
    eval b (Ψ φ) = eval a φ := by
  set c : 𝕜 := eval b (Ψ φ)
  have hnb : ¬ IsUnit (Ψ (φ - algebraMap 𝕜 (analyticGerms 𝕜 a) c)) := by
    rw [analyticGerms.isUnit_iff, not_not, map_sub, map_sub, AlgHom.commutes, eval_algebraMap]
    exact sub_self c
  have hna : ¬ IsUnit (φ - algebraMap 𝕜 (analyticGerms 𝕜 a) c) :=
    fun hu ↦ hnb (hu.map Ψ.toRingHom)
  rw [analyticGerms.isUnit_iff, not_not, map_sub, eval_algebraMap, sub_eq_zero] at hna
  exact hna.symm

/-- Every `𝕜`-algebra homomorphism between scalar analytic germ rings is automatically local. -/
scoped instance instIsLocalHomAlgHom (Ψ : analyticGerms 𝕜 a →ₐ[𝕜] analyticGerms 𝕜 b) :
    IsLocalHom Ψ where
  map_nonunit _ hφ := by
    rw [analyticGerms.isUnit_iff, eval_algHom_apply] at hφ; exact analyticGerms.isUnit_iff.mpr hφ

/-- Every `𝕜`-algebra homomorphism between scalar analytic germ rings reflects and preserves
membership in the maximal ideal. -/
theorem algHom_mem_maximalIdeal_iff (Ψ : analyticGerms 𝕜 a →ₐ[𝕜] analyticGerms 𝕜 b)
    (φ : analyticGerms 𝕜 a) : Ψ φ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 b) ↔
      φ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) := by
  rw [mem_maximalIdeal_iff, mem_maximalIdeal_iff, eval_algHom_apply]

private lemma algHom_mem_maximalIdeal_pow (Ψ : analyticGerms 𝕜 a →ₐ[𝕜] analyticGerms 𝕜 b) {k : ℕ}
    {φ : analyticGerms 𝕜 a} (hφ : φ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) ^ k) :
    Ψ φ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 b) ^ k := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at hφ ⊢
    refine Submodule.mul_induction_on hφ (fun m hm ω hω ↦ ?_) (fun _ _ hx hy ↦ ?_)
    · rw [map_mul]; exact Ideal.mul_mem_mul ((algHom_mem_maximalIdeal_iff Ψ m).mpr hm) (ih hω)
    · rw [map_add]; exact add_mem hx hy
end GeneralLocality

section AutomorphismsAndBiholomorphisms
/-- **Coordinate extensionality for $\mathbb{C}$-algebra homomorphisms**: two $\mathbb{C}$-algebra
homomorphisms $\mathcal{O}_{\mathbb{C}^n, 0} \to \mathcal{O}_{\mathbb{C}^m, 0}$ are equal if they
agree on every coordinate germ `holomorphicCoord n i`. -/
theorem algHom_ext_holomorphicCoord {n m : ℕ}
    {Ψ₁ Ψ₂ : analyticGerms ℂ (0 : Fin n → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : Fin m → ℂ)}
    (h : ∀ i : Fin n, Ψ₁ (holomorphicCoord n i) = Ψ₂ (holomorphicCoord n i)) : Ψ₁ = Ψ₂ := by
  have hpoly : Ψ₁.comp (mvPolynomialToGerm n) = Ψ₂.comp (mvPolynomialToGerm n) :=
    MvPolynomial.algHom_ext fun i ↦ by simp only [AlgHom.comp_apply, mvPolynomialToGerm_X, h i]
  apply AlgHom.ext; intro φ
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_maximalIdeal_pow fun k ↦ ?_)
  obtain ⟨P, hP⟩ := exists_mvPolynomial_sub_mem_maximalIdeal_pow n k φ
  have hP_eq : Ψ₁ (mvPolynomialToGerm n P) = Ψ₂ (mvPolynomialToGerm n P) :=
    AlgHom.congr_fun hpoly P
  rw [show Ψ₁ φ - Ψ₂ φ = Ψ₁ (φ - mvPolynomialToGerm n P) - Ψ₂ (φ - mvPolynomialToGerm n P) by
    rw [map_sub, map_sub, hP_eq]; ring]
  exact sub_mem (algHom_mem_maximalIdeal_pow Ψ₁ hP) (algHom_mem_maximalIdeal_pow Ψ₂ hP)

/-- Every tuple $y \colon \mathrm{Fin}\;n \to \mathfrak{m} \subseteq \mathcal{O}_{\mathbb{C}^m, 0}$
is realized as coordinate images under `pullbackAlgHom` along a holomorphic map fixing `0`. -/
theorem exists_pullbackAlgHom_eq_of_mem_maximalIdeal {n m : ℕ}
    {y : Fin n → analyticGerms ℂ (0 : Fin m → ℂ)}
    (hy : ∀ i : Fin n, y i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin m → ℂ))) :
    ∃ (g : (Fin m → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0),
      ∀ i : Fin n, pullbackAlgHom g hg hg0 (holomorphicCoord n i) = y i := by
  choose gᵢ hgᵢ hgᵢ_eq using fun i : Fin n ↦ exists_ofAnalyticAt (y i)
  let g : (Fin m → ℂ) → (Fin n → ℂ) := fun x i ↦ gᵢ i x
  have hg : AnalyticAt ℂ g 0 := by
    rw [show g = ∑ i : Fin n, fun x : Fin m → ℂ ↦ Pi.single i (gᵢ i x) by ext x j; simp [g]]
    exact Finset.analyticAt_sum Finset.univ fun i _ ↦
      ((ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i).analyticAt _).comp (hgᵢ i)
  have hg0 : g 0 = 0 := by
    ext i; have hev := mem_maximalIdeal_iff.mp (hy i); rwa [← hgᵢ_eq i, eval_ofAnalyticAt] at hev
  refine ⟨g, hg, hg0, fun i ↦ ?_⟩
  rw [pullbackAlgHom_apply, ← ofAnalyticAt_proj i (analyticAt_coord i), pullback_ofAnalyticAt,
    ← hgᵢ_eq i]; rfl

/-- **Universal property of holomorphic germ algebras**: for every tuple
$y \colon \mathrm{Fin}\;n \to \mathfrak{m} \subseteq \mathcal{O}_{\mathbb{C}^m, 0}$, there exists a
unique $\mathbb{C}$-algebra homomorphism $\Psi$ sending each `holomorphicCoord n i` to `y i`. -/
theorem existsUnique_algHom_holomorphicCoord {n m : ℕ}
    {y : Fin n → analyticGerms ℂ (0 : Fin m → ℂ)}
    (hy : ∀ i : Fin n, y i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin m → ℂ))) :
    ∃! Ψ : analyticGerms ℂ (0 : Fin n → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : Fin m → ℂ),
      ∀ i : Fin n, Ψ (holomorphicCoord n i) = y i := by
  obtain ⟨g, hg, hg0, hgy⟩ := exists_pullbackAlgHom_eq_of_mem_maximalIdeal hy
  exact ⟨pullbackAlgHom g hg hg0, hgy, fun Ψ' hΨ' ↦
    algHom_ext_holomorphicCoord fun i ↦ (hΨ' i).trans (hgy i).symm⟩

/-- Canonical $\mathbb{C}$-algebra homomorphism $\mathcal{O}_{\mathbb{C}^n, 0} \to
\mathcal{O}_{\mathbb{C}^m, 0}$ sending each `holomorphicCoord n i` to `y i ∈ maximalIdeal`. -/
noncomputable def liftHolomorphicCoord {n m : ℕ} (y : Fin n → analyticGerms ℂ (0 : Fin m → ℂ))
    (hy : ∀ i : Fin n, y i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin m → ℂ))) :
    analyticGerms ℂ (0 : Fin n → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : Fin m → ℂ) :=
  (existsUnique_algHom_holomorphicCoord hy).choose

@[simp, grind =] theorem liftHolomorphicCoord_holomorphicCoord {n m : ℕ}
    (y : Fin n → analyticGerms ℂ (0 : Fin m → ℂ))
    (hy : ∀ i : Fin n, y i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin m → ℂ)))
    (i : Fin n) : liftHolomorphicCoord y hy (holomorphicCoord n i) = y i :=
  (existsUnique_algHom_holomorphicCoord hy).choose_spec.1 i

/-- Uniqueness characterization of `liftHolomorphicCoord`. -/
theorem eq_liftHolomorphicCoord {n m : ℕ} {y : Fin n → analyticGerms ℂ (0 : Fin m → ℂ)}
    (hy : ∀ i : Fin n, y i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin m → ℂ)))
    {Ψ : analyticGerms ℂ (0 : Fin n → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : Fin m → ℂ)}
    (hΨ : ∀ i : Fin n, Ψ (holomorphicCoord n i) = y i) : Ψ = liftHolomorphicCoord y hy :=
  (existsUnique_algHom_holomorphicCoord hy).choose_spec.2 Ψ hΨ

/-- Every $\mathbb{C}$-algebra homomorphism $\mathcal{O}_{\mathbb{C}^n, 0} \to
\mathcal{O}_{\mathbb{C}^m, 0}$ is realized as `pullbackAlgHom g hg hg0`. -/
theorem exists_pullbackAlgHom_of_algHom {n m : ℕ}
    (Ψ : analyticGerms ℂ (0 : Fin n → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : Fin m → ℂ)) :
    ∃ (g : (Fin m → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0),
      Ψ = pullbackAlgHom g hg hg0 := by
  have hy (i : Fin n) :=
    (algHom_mem_maximalIdeal_iff Ψ _).mpr (holomorphicCoord_mem_maximalIdeal n i)
  obtain ⟨g, hg, hg0, hgy⟩ := exists_pullbackAlgHom_eq_of_mem_maximalIdeal hy
  exact ⟨g, hg, hg0, algHom_ext_holomorphicCoord fun i ↦ (hgy i).symm⟩

private lemma fderiv_comp_eq_id_of_pullback_sub_mem_sq {n : ℕ} {g h : (Fin n → ℂ) → (Fin n → ℂ)}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (hh : AnalyticAt ℂ h 0) (hh0 : h 0 = 0)
    (hsq : ∀ i : Fin n, pullbackAlgHom h hh hh0 (pullbackAlgHom g hg hg0 (holomorphicCoord n i)) -
      holomorphicCoord n i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2) :
    (fderiv ℂ g 0).comp (fderiv ℂ h 0) = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
  apply ContinuousLinearMap.ext; intro v; ext i
  have hdf := (mem_maximalIdeal_sq_iff.mp (hsq i)).2
  rw [map_sub, sub_eq_zero, germFDeriv_holomorphicCoord, pullbackAlgHom_apply,
    pullbackAlgHom_apply, ← ofAnalyticAt_proj i (analyticAt_coord i), pullback_ofAnalyticAt,
    pullback_ofAnalyticAt, germFDeriv_ofAnalyticAt, Function.comp_assoc] at hdf
  have hd1 : HasFDerivAt (fun z : Fin n → ℂ ↦ z i) (ContinuousLinearMap.proj i) (g (h 0)) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).hasFDerivAt
  have hd2 : HasFDerivAt g (fderiv ℂ g 0) (h 0) := by
    rw [hh0]; exact hg.differentiableAt.hasFDerivAt
  rw [(hd1.comp 0 (hd2.comp 0 hh.differentiableAt.hasFDerivAt)).fderiv] at hdf
  exact DFunLike.congr_fun hdf v

private lemma exists_biholomorph_of_pullback_sub_mem_sq {n : ℕ} {g h : (Fin n → ℂ) → (Fin n → ℂ)}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (hh : AnalyticAt ℂ h 0) (hh0 : h 0 = 0)
    (hsq₁ : ∀ i : Fin n, pullbackAlgHom h hh hh0 (pullbackAlgHom g hg hg0 (holomorphicCoord n i)) -
      holomorphicCoord n i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2)
    (hsq₂ : ∀ i : Fin n, pullbackAlgHom g hg hg0 (pullbackAlgHom h hh hh0 (holomorphicCoord n i)) -
      holomorphicCoord n i ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2) :
    ∃ Θ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ), ⇑Θ = g ∧ 0 ∈ Θ.source ∧ Θ 0 = 0 ∧
      AnalyticOnNhd ℂ Θ Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target := by
  have hgh := fderiv_comp_eq_id_of_pullback_sub_mem_sq hg hg0 hh hh0 hsq₁
  have hhg := fderiv_comp_eq_id_of_pullback_sub_mem_sq hh hh0 hg hg0 hsq₂
  let L := ContinuousLinearEquiv.equivOfInverse (fderiv ℂ g 0) (fderiv ℂ h 0)
    (fun v ↦ DFunLike.congr_fun hhg v) (fun v ↦ DFunLike.congr_fun hgh v)
  obtain ⟨Θ, hΘ_coe, h0, -, hΘ_an, hΘsymm⟩ := hg.exists_openPartialHomeomorph (L := L) rfl univ_mem
  exact ⟨Θ, hΘ_coe, h0, by rw [hΘ_coe, hg0], hΘ_coe.symm ▸ hΘ_an, hΘsymm⟩

/-- **Biholomorphic realization of $\mathbb{C}$-algebra automorphisms**: every $\mathbb{C}$-algebra
automorphism $\Phi \colon \mathcal{O}_{\mathbb{C}^n, 0} \simeq_{\mathbb{C}}
\mathcal{O}_{\mathbb{C}^n, 0}$ is induced via `pullbackAlgHom` by an origin-fixing local
biholomorphism $\Theta \colon (\mathbb{C}^n, 0) \to (\mathbb{C}^n, 0)$. -/
theorem exists_openPartialHomeomorph_of_algEquiv {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ)) :
    ∃ Θ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
      ∃ (h0 : 0 ∈ Θ.source) (hΘ0 : Θ 0 = 0) (hΘ : AnalyticOnNhd ℂ Θ Θ.source)
        (hΘsymm : AnalyticOnNhd ℂ Θ.symm Θ.target),
        (∀ φ, Φ φ = pullbackAlgHom Θ (hΘ 0 h0) hΘ0 φ) ∧
        (∀ φ, Φ.symm φ = pullbackAlgHom Θ.symm
          (hΘsymm 0 (hΘ0 ▸ Θ.map_source h0)) (by simpa [hΘ0] using Θ.left_inv h0) φ) := by
  obtain ⟨g, hg, hg0, hΦg⟩ := exists_pullbackAlgHom_of_algHom Φ.toAlgHom
  obtain ⟨h, hh, hh0, hΦh⟩ := exists_pullbackAlgHom_of_algHom Φ.symm.toAlgHom
  obtain ⟨Θ, hΘ_coe, h0, hΘ0, hΘ, hΘsymm⟩ :=
    exists_biholomorph_of_pullback_sub_mem_sq hg hg0 hh hh0
      (fun i ↦ by
        have heq : pullbackAlgHom h hh hh0 (pullbackAlgHom g hg hg0 (holomorphicCoord n i)) =
            holomorphicCoord n i := by rw [← hΦg, ← hΦh]; exact Φ.symm_apply_apply _
        rw [heq, sub_self]; exact zero_mem _)
      (fun i ↦ by
        have heq : pullbackAlgHom g hg hg0 (pullbackAlgHom h hh hh0 (holomorphicCoord n i)) =
            holomorphicCoord n i := by rw [← hΦh, ← hΦg]; exact Φ.apply_symm_apply _
        rw [heq, sub_self]; exact zero_mem _)
  have hΘ_at : AnalyticAt ℂ Θ 0 := hΘ 0 h0
  have hΘs_at : AnalyticAt ℂ Θ.symm 0 := hΘsymm 0 (hΘ0 ▸ Θ.map_source h0)
  have hΘs0 : Θ.symm 0 = 0 := by simpa [hΘ0] using Θ.left_inv h0
  have hΦ_apply (ψ : analyticGerms ℂ (0 : Fin n → ℂ)) : Φ ψ = pullbackAlgHom Θ hΘ_at hΘ0 ψ := by
    have hpull := pullback_congr hΘ_at hg hΘ0 hg0 (.of_forall (congrFun hΘ_coe))
    calc Φ ψ = pullbackAlgHom g hg hg0 ψ := DFunLike.congr_fun hΦg ψ
      _ = pullback g hg hg0 ψ := pullbackAlgHom_apply g hg hg0 ψ
      _ = pullback Θ hΘ_at hΘ0 ψ := (DFunLike.congr_fun hpull ψ).symm
      _ = pullbackAlgHom Θ hΘ_at hΘ0 ψ := (pullbackAlgHom_apply Θ hΘ_at hΘ0 ψ).symm
  refine ⟨Θ, h0, hΘ0, hΘ, hΘsymm, hΦ_apply, fun φ ↦ Φ.injective ?_⟩
  rw [Φ.apply_symm_apply, hΦ_apply (pullbackAlgHom Θ.symm hΘs_at hΘs0 φ), pullbackAlgHom_apply,
    pullbackAlgHom_apply, pullback_pullback]
  have hev_id : Θ.symm ∘ Θ =ᶠ[𝓝 (0 : Fin n → ℂ)] id := by
    filter_upwards [Θ.open_source.mem_nhds h0] with x hx using Θ.left_inv hx
  rw [pullback_congr _ analyticAt_id _ rfl hev_id, pullback_id]

private noncomputable def quotEval {n : ℕ} {I : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))}
    (hI : I ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))) :
    (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ I (eval 0) fun _ hφ ↦ mem_maximalIdeal_iff.mp (hI hφ)

private lemma quotEval_mk {n : ℕ} {I : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))}
    (hI : I ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) : quotEval hI (Ideal.Quotient.mk I φ) = eval 0 φ := rfl

private lemma isUnit_quotient_iff_quotEval {n : ℕ} {I : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))}
    (hI : I ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (q : analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I) : IsUnit q ↔ quotEval hI q ≠ 0 := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [quotEval_mk]
  exact ⟨fun hu ↦ (hu.map (quotEval hI).toRingHom).ne_zero,
    fun hne ↦ (analyticGerms.isUnit_iff.mpr hne).map (Ideal.Quotient.mk I)⟩

/-- **Ambient lifting of quotient $\mathbb{C}$-algebra homomorphisms** for ideals contained in
$\mathfrak{m}$. -/
theorem exists_algHom_of_quotient_algHom {n m : ℕ}
    {I₀ : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))} {I₁ : Ideal (analyticGerms ℂ (0 : Fin m → ℂ))}
    (hI₀ : I₀ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hI₁ : I₁ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin m → ℂ)))
    (f : (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I₀) →ₐ[ℂ] (analyticGerms ℂ (0 : Fin m → ℂ) ⧸ I₁)) :
    ∃ Ψ : analyticGerms ℂ (0 : Fin n → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : Fin m → ℂ),
      (∀ φ, Ideal.Quotient.mk I₁ (Ψ φ) = f (Ideal.Quotient.mk I₀ φ)) ∧
      Ideal.map Ψ.toRingHom I₀ ≤ I₁ := by
  let 𝔪n := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  let 𝔪m := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin m → ℂ))
  let J₁ : Ideal (analyticGerms ℂ (0 : Fin m → ℂ) ⧸ I₁) := Ideal.map (Ideal.Quotient.mk I₁) 𝔪m
  have hquot_eval (q : analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I₀) :
      quotEval hI₁ (f q) = quotEval hI₀ q := by
    set c : ℂ := quotEval hI₁ (f q)
    have hnb : ¬ IsUnit (f (q - algebraMap ℂ _ c)) := by
      rw [isUnit_quotient_iff_quotEval hI₁, not_not, map_sub, AlgHom.commutes, map_sub,
        AlgHom.commutes]; exact sub_self c
    have hna : ¬ IsUnit (q - algebraMap ℂ _ c) := fun hu ↦ hnb (hu.map f.toRingHom)
    rw [isUnit_quotient_iff_quotEval hI₀, not_not, map_sub, AlgHom.commutes, sub_eq_zero] at hna
    exact hna.symm
  choose y hy_mk using fun i : Fin n ↦
    Ideal.Quotient.mk_surjective (f (Ideal.Quotient.mk I₀ (holomorphicCoord n i)))
  have hy (i : Fin n) : y i ∈ 𝔪m := by
    rw [mem_maximalIdeal_iff, ← quotEval_mk hI₁, hy_mk i, hquot_eval, quotEval_mk,
      eval_holomorphicCoord]
  let Ψ := liftHolomorphicCoord y hy
  have hpoly : ((Ideal.Quotient.mkₐ ℂ I₁).comp Ψ).comp (mvPolynomialToGerm n) =
      (f.comp (Ideal.Quotient.mkₐ ℂ I₀)).comp (mvPolynomialToGerm n) :=
    MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, mvPolynomialToGerm_X, Ideal.Quotient.mkₐ_eq_mk,
        liftHolomorphicCoord_holomorphicCoord, Ψ, hy_mk i]
  have hf_pow : ∀ (k : ℕ) {R : analyticGerms ℂ (0 : Fin n → ℂ)}, R ∈ 𝔪n ^ k →
      f (Ideal.Quotient.mk I₀ R) ∈ Ideal.map (Ideal.Quotient.mk I₁) (𝔪m ^ k) := by
    intro k; induction k with
    | zero => intro _ _; rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]; exact Submodule.mem_top
    | succ k ih =>
      intro R hR; rw [pow_succ'] at hR ⊢
      refine Submodule.mul_induction_on hR (fun a ha b hb ↦ ?_) (fun _ _ hx hz ↦ ?_)
      · rw [Ideal.map_mul, map_mul, map_mul]; refine Ideal.mul_mem_mul ?_ (ih hb)
        obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (f (Ideal.Quotient.mk I₀ a))
        rw [← hw]; refine Ideal.mem_map_of_mem _ ?_
        rw [mem_maximalIdeal_iff, ← quotEval_mk hI₁, hw, hquot_eval, quotEval_mk]
        exact mem_maximalIdeal_iff.mp ha
      · rw [map_add, map_add]; exact add_mem hx hz
  have : Nontrivial (analyticGerms ℂ (0 : Fin m → ℂ) ⧸ I₁) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hI₁)
  let _ : IsLocalRing (analyticGerms ℂ (0 : Fin m → ℂ) ⧸ I₁) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I₁) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (analyticGerms ℂ (0 : Fin m → ℂ) ⧸ I₁) :=
    isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk I₁) Ideal.Quotient.mk_surjective
  have hmap_ne_top : J₁ ≠ ⊤ := fun htop ↦ by
    have hle : J₁ ≤ RingHom.ker (quotEval hI₁).toRingHom :=
      Ideal.map_le_iff_le_comap.mpr fun z hz ↦ mem_maximalIdeal_iff.mp hz
    have h1 : (1 : analyticGerms ℂ (0 : Fin m → ℂ) ⧸ I₁) ∈ RingHom.ker (quotEval hI₁).toRingHom :=
      hle (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
  have hcomm (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
      Ideal.Quotient.mk I₁ (Ψ φ) = f (Ideal.Quotient.mk I₀ φ) := by
    suffices Ideal.Quotient.mk I₁ (Ψ φ) - f (Ideal.Quotient.mk I₀ φ) = 0 from sub_eq_zero.mp this
    rw [← Submodule.mem_bot (R := analyticGerms ℂ (0 : Fin m → ℂ) ⧸ I₁),
      ← Ideal.iInf_pow_eq_bot_of_isLocalRing J₁ hmap_ne_top, Ideal.mem_iInf]
    intro k; obtain ⟨P, hP⟩ := exists_mvPolynomial_sub_mem_maximalIdeal_pow n k φ
    have hP_eq : Ideal.Quotient.mk I₁ (Ψ (mvPolynomialToGerm n P)) =
        f (Ideal.Quotient.mk I₀ (mvPolynomialToGerm n P)) := AlgHom.congr_fun hpoly P
    rw [show Ideal.Quotient.mk I₁ (Ψ φ) - f (Ideal.Quotient.mk I₀ φ) =
      Ideal.Quotient.mk I₁ (Ψ (φ - mvPolynomialToGerm n P)) -
        f (Ideal.Quotient.mk I₀ (φ - mvPolynomialToGerm n P)) by
          rw [map_sub, map_sub, map_sub, map_sub, hP_eq]; ring]
    change _ ∈ Ideal.map (Ideal.Quotient.mk I₁) 𝔪m ^ k
    rw [← Ideal.map_pow]
    exact sub_mem (Ideal.mem_map_of_mem _ (algHom_mem_maximalIdeal_pow Ψ hP)) (hf_pow k hP)
  refine ⟨Ψ, hcomm, Ideal.map_le_iff_le_comap.mpr fun φ hφ ↦ Ideal.mem_comap.mpr ?_⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((hcomm φ).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hφ, map_zero]))

/-- **Automorphism lifting of singular analytic algebra quotients**: for any ideals
$I_0, I_1 \subseteq \mathfrak{m}^2$ in $\mathcal{O}_{\mathbb{C}^n, 0}$, every $\mathbb{C}$-algebra
isomorphism $(\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} I_0) \simeq_{\mathbb{C}}
(\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} I_1)$ lifts to an ambient automorphism mapping $I_0$
onto $I_1$. -/
theorem exists_algEquiv_of_quotient_algEquiv {n : ℕ}
    {I₀ I₁ : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))}
    (hI₀ : I₀ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2)
    (hI₁ : I₁ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2)
    (e : (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I₀) ≃ₐ[ℂ] (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I₁)) :
    ∃ Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ),
      (∀ φ, Ideal.Quotient.mk I₁ (Φ φ) = e (Ideal.Quotient.mk I₀ φ)) ∧
      Ideal.map Φ.toRingHom I₀ = I₁ := by
  have hI₀_m := hI₀.trans (Ideal.pow_le_self (by decide))
  have hI₁_m := hI₁.trans (Ideal.pow_le_self (by decide))
  obtain ⟨Ψ, hΨ_comm, hΨ_map⟩ := exists_algHom_of_quotient_algHom hI₀_m hI₁_m e.toAlgHom
  obtain ⟨Ψ', hΨ'_comm, -⟩ := exists_algHom_of_quotient_algHom hI₁_m hI₀_m e.symm.toAlgHom
  obtain ⟨g, hg, hg0, hΨg⟩ := exists_pullbackAlgHom_of_algHom Ψ
  obtain ⟨h, hh, hh0, hΨ'h⟩ := exists_pullbackAlgHom_of_algHom Ψ'
  obtain ⟨Θ, hΘ_coe, h0, hΘ0, -, hΘsymm⟩ :=
    exists_biholomorph_of_pullback_sub_mem_sq hg hg0 hh hh0
      (fun i ↦ hI₀ <| by
        rw [← hΨg, ← hΨ'h, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hΨ'_comm, hΨ_comm]
        simp only [AlgEquiv.coe_toAlgHom, e.symm_apply_apply, sub_self])
      (fun i ↦ hI₁ <| by
        rw [← hΨ'h, ← hΨg, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hΨ_comm, hΨ'_comm]
        simp only [AlgEquiv.coe_toAlgHom, e.apply_symm_apply, sub_self])
  have hΘs_at : AnalyticAt ℂ Θ.symm 0 := hΘsymm 0 (hΘ0 ▸ Θ.map_source h0)
  have hleft : Θ.symm ∘ g =ᶠ[𝓝 (0 : Fin n → ℂ)] id := by
    rw [← hΘ_coe]; filter_upwards [Θ.open_source.mem_nhds h0] with x hx using Θ.left_inv hx
  have hright : g ∘ Θ.symm =ᶠ[𝓝 (0 : Fin n → ℂ)] id := by
    rw [← hΘ_coe]
    filter_upwards [Θ.open_target.mem_nhds (hΘ0 ▸ Θ.map_source h0)] with y hy using Θ.right_inv hy
  let eqv := equivOfInverse g Θ.symm hg hΘs_at hg0 hleft hright
  have hΨ_coe : ⇑Ψ = ⇑eqv := funext fun ψ ↦ by rw [hΨg, pullbackAlgHom_apply, equivOfInverse_apply]
  let Φ := AlgEquiv.ofBijective Ψ (hΨ_coe ▸ eqv.bijective)
  refine ⟨Φ, hΨ_comm, le_antisymm hΨ_map fun ψ hψ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Φ.surjective ψ; refine Ideal.mem_map_of_mem Φ.toRingHom ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hψ ⊢
  exact e.injective ((hΨ_comm φ).symm.trans (hψ.trans (map_zero e).symm))
end AutomorphismsAndBiholomorphisms

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/
section Witnesses
/-- **Sharpness of `φ ∈ maximalIdeal` in logarithmic-derivative vanishing**: on $\mathbb{C}^{n+1}$,
the unit exponential germ $\varphi = [z \mapsto \exp(z_0)]_0$ is nonzero and satisfies
$\partial_{z_j} \varphi \in (\varphi)$ for all $j$. -/
theorem exists_unit_germ_ne_zero_forall_analyticCoordDeriv_mem_span (n : ℕ) :
    ∃ φ : analyticGerms ℂ (0 : Fin (n + 1) → ℂ),
      φ ≠ 0 ∧ φ ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin (n + 1) → ℂ)) ∧
      ∀ j : Fin (n + 1), analyticCoordDeriv (n + 1) j φ ∈ Ideal.span {φ} := by
  let p0 : (Fin (n + 1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hexp_an : AnalyticAt ℂ (fun z : Fin (n + 1) → ℂ ↦ Complex.exp (z 0)) 0 :=
    analyticAt_cexp.comp (p0.analyticAt 0)
  let φ : analyticGerms ℂ (0 : Fin (n + 1) → ℂ) := ofAnalyticAt _ hexp_an
  have hev : eval 0 φ ≠ 0 := by rw [eval_ofAnalyticAt, Pi.zero_apply, Complex.exp_zero]; norm_num
  refine ⟨φ, fun h0 ↦ hev (by rw [h0, map_zero]), fun hm ↦ hev (mem_maximalIdeal_iff.mp hm),
    fun j ↦ ?_⟩
  rw [analyticCoordDeriv_ofAnalyticAt]
  have hfderiv (z : Fin (n + 1) → ℂ) :
      fderiv ℂ (fun w : Fin (n + 1) → ℂ ↦ Complex.exp (w 0)) z (Pi.single j 1) =
        Complex.exp (z 0) * (if (0 : Fin (n + 1)) = j then 1 else 0) := by
    have hd : HasFDerivAt (fun w : Fin (n + 1) → ℂ ↦ Complex.exp (w 0))
        ((Complex.exp (z 0)) • p0) z := by
      simpa [Function.comp_def, p0] using
        (Complex.hasDerivAt_exp (z 0)).comp_hasFDerivAt z p0.hasFDerivAt
    rw [hd.fderiv, smul_apply, smul_eq_mul]; congr 1
    change Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) j 1 0 = _; rw [Pi.single_apply, eq_comm]
  by_cases hj : (0 : Fin (n + 1)) = j
  · rw [show ofAnalyticAt _ (analyticAt_fderiv_single hexp_an j) = φ from ofAnalyticAt_congr
      (.of_forall fun z ↦ by dsimp only; rw [hfderiv z]; simp only [hj, ↓reduceIte, mul_one])]
    exact Ideal.subset_span rfl
  · rw [show ofAnalyticAt _ (analyticAt_fderiv_single hexp_an j) = 0 from by
      rw [← ofAnalyticAt_zero]; exact ofAnalyticAt_congr (.of_forall fun z ↦ by
        dsimp only; rw [hfderiv z]; simp only [hj, ↓reduceIte, mul_zero]; rfl)]
    exact zero_mem _

/-- **Non-Artinian curve singularity lifting witness on $\mathbb{C}^2$**: for the distinct singular
curve ideals $I_0 = (z_0 (z_1 + z_0^2)) \subseteq \mathfrak{m}^2$ and
$I_1 = (z_0 z_1) \subseteq \mathfrak{m}^2$ in $\mathcal{O}_{\mathbb{C}^2, 0}$, there exists a
nontrivial ambient automorphism $\Phi \ne \mathrm{id}$ mapping $I_0$ onto $I_1$. -/
theorem exists_nontrivial_curve_quotient_algEquiv_lift :
    ∃ (I₀ I₁ : Ideal (analyticGerms ℂ (0 : Fin 2 → ℂ)))
      (Φ : analyticGerms ℂ (0 : Fin 2 → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin 2 → ℂ)),
      I₀ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ)) ^ 2 ∧
      I₁ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ)) ^ 2 ∧
      I₀ ≠ I₁ ∧ Ideal.map Φ.toRingHom I₀ = I₁ ∧ Φ ≠ AlgEquiv.refl := by
  let z₀ := holomorphicCoord 2 0; let z₁ := holomorphicCoord 2 1
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))
  have hz₀ := holomorphicCoord_mem_maximalIdeal 2 0
  have hz₁ := holomorphicCoord_mem_maximalIdeal 2 1
  let f₀ := z₀ * (z₁ + z₀ ^ 2); let f₁ := z₀ * z₁
  let I₀ := Ideal.span {f₀}; let I₁ := Ideal.span {f₁}
  have hz₀2 : z₀ ^ 2 ∈ 𝔪 := Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow hz₀ 2)
  have hI₀ : I₀ ≤ 𝔪 ^ 2 := by
    rw [Ideal.span_singleton_le_iff_mem, pow_two]; exact Ideal.mul_mem_mul hz₀ (add_mem hz₁ hz₀2)
  have hI₁ : I₁ ≤ 𝔪 ^ 2 := by
    rw [Ideal.span_singleton_le_iff_mem, pow_two]; exact Ideal.mul_mem_mul hz₀ hz₁
  have hy_p : ∀ i : Fin 2, (![z₀, z₁ - z₀ ^ 2] : Fin 2 → _) i ∈ 𝔪 := fun i ↦ by
    fin_cases i; exacts [hz₀, sub_mem hz₁ hz₀2]
  have hy_n : ∀ i : Fin 2, (![z₀, z₁ + z₀ ^ 2] : Fin 2 → _) i ∈ 𝔪 := fun i ↦ by
    fin_cases i; exacts [hz₀, add_mem hz₁ hz₀2]
  let ψ := liftHolomorphicCoord ![z₀, z₁ - z₀ ^ 2] hy_p
  let ψ' := liftHolomorphicCoord ![z₀, z₁ + z₀ ^ 2] hy_n
  have hψ_f₀ : ψ f₀ = f₁ := by
    simp only [f₀, f₁, z₀, z₁, ψ, map_mul, map_pow, map_add, liftHolomorphicCoord_holomorphicCoord,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hψ'_f₁ : ψ' f₁ = f₀ := by
    simp only [f₀, f₁, z₀, z₁, ψ', map_mul, liftHolomorphicCoord_holomorphicCoord,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc₁ : ψ'.comp ψ = AlgHom.id ℂ _ := algHom_ext_holomorphicCoord fun i ↦ by
    fin_cases i <;> simp [ψ, ψ', z₀, z₁, liftHolomorphicCoord_holomorphicCoord]
  have hc₂ : ψ.comp ψ' = AlgHom.id ℂ _ := algHom_ext_holomorphicCoord fun i ↦ by
    fin_cases i <;> simp [ψ, ψ', z₀, z₁, liftHolomorphicCoord_holomorphicCoord]
  let qHom := Ideal.Quotient.liftₐ I₀ ((Ideal.Quotient.mkₐ ℂ I₁).comp ψ) fun x hx ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, map_mul, hψ_f₀]
    exact Ideal.mem_span_singleton.mpr ⟨ψ r, rfl⟩
  let qInv := Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ ℂ I₀).comp ψ') fun x hx ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, map_mul,
      hψ'_f₁]; exact Ideal.mem_span_singleton.mpr ⟨ψ' r, rfl⟩
  let e : (analyticGerms ℂ (0 : Fin 2 → ℂ) ⧸ I₀) ≃ₐ[ℂ] (analyticGerms ℂ (0 : Fin 2 → ℂ) ⧸ I₁) :=
    AlgEquiv.ofAlgHom qHom qInv
      (AlgHom.ext fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
                             change Ideal.Quotient.mk I₁ ((ψ.comp ψ') a) = _; rw [hc₂]; rfl)
      (AlgHom.ext fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
                             change Ideal.Quotient.mk I₀ ((ψ'.comp ψ) a) = _; rw [hc₁]; rfl)
  obtain ⟨Φ, -, hΦ_map⟩ := exists_algEquiv_of_quotient_algEquiv hI₀ hI₁ e
  have hne : I₀ ≠ I₁ := fun heq ↦ by
    let t := holomorphicCoord 1 0
    have hγ : ∀ i : Fin 2, (![t, 0] : Fin 2 → _) i ∈
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 1 → ℂ)) := fun i ↦ by
      fin_cases i; exacts [holomorphicCoord_mem_maximalIdeal 1 0, zero_mem _]
    let γ := liftHolomorphicCoord ![t, 0] hγ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span rfl : f₀ ∈ I₁)
    have hγ_f₁ : γ f₁ = 0 := by simp [f₁, z₀, z₁, γ, liftHolomorphicCoord_holomorphicCoord]
    have hγ_f₀ : γ f₀ = mvPolynomialToGerm 1 (MvPolynomial.X 0 ^ 3) := by
      simp only [f₀, z₀, z₁, t, γ, map_mul, map_add, map_pow, liftHolomorphicCoord_holomorphicCoord,
        mvPolynomialToGerm_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have h0 : γ f₀ = 0 := by rw [hr, map_mul, hγ_f₁, zero_mul]
    have hc := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℂ)))
      (mvPolynomialToGerm_injective 1 ((hγ_f₀ ▸ h0).trans (map_zero _).symm))
    norm_num at hc
  refine ⟨I₀, I₁, Φ, hI₀, hI₁, hne, hΦ_map, fun hrefl ↦ hne ?_⟩
  rw [hrefl] at hΦ_map; simpa using hΦ_map
end Witnesses
end SingularityTheory
