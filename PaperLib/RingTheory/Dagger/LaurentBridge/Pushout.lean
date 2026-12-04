module

public import PaperLib.RingTheory.Dagger.LaurentBridge.Basic
public import TauCeti.RingTheory.Affinoid.Pushout.Basic
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Completion

import PaperLib.RingTheory.Dagger.CompletionAdjunction
import PaperLib.RingTheory.Dagger.LaurentBridge.Hyperbola

/-!
# Overconvergent Pushouts of Presented Dagger Algebras and `2`-Adic Witness

This module constructs overconvergent pushouts of presented Monsky–Washnitzer quotients,
establishes their density and affinoid completion compatibility, and packages a concrete `2`-adic
witness:

1. **Variable-embedding maps and overconvergent pushouts**: `washnitzerRename` embeds
   `W_σ(R) →ₐ[R] W_τ(R)` contractively along any `f : σ ↪ τ`, compatibly with
   `TauCeti.MvPowerSeries.restrictedRename`. `DaggerPushout I J := W_{m+n}(R) ⧸ (I, J)` receives
   coprojections `DaggerPushout.inl` and `DaggerPushout.inr` whose algebraic tensor map
   `DaggerPushout.tensorToDaggerPushout` has dense range.
2. **Affinoid completion of pushouts**: over a complete nontrivially normed ultrametric field `K`,
   `completionDaggerPushoutEquiv` identifies
   `TauCeti.AffinoidPushout (I.map toTate) (J.map toTate)` with `completion K (DaggerPushout I J)`
   intertwining `inl` and `inr`.
3. **Concrete `2`-adic witness**: `padic_overconvergentLaurent_witness` simultaneously exhibits
   Krull dimension `1` of `OverconvergentLaurent ℚ_[2]`, injectivity and strict non-surjectivity
   of `toTwoSidedRestricted`, injectivity of `openDiscRescale` at `c = 2`, and dense algebraic
   tensor image in `DaggerPushout`.

## Main declarations

* `Dagger.washnitzerRename`, `Dagger.norm_washnitzerRename_le`,
  `Dagger.continuous_washnitzerRename`, `Dagger.toTate_washnitzerRename`
* `Dagger.daggerPushoutIdeal`, `Dagger.DaggerPushout`,
  `Dagger.DaggerPushout.inl`, `Dagger.DaggerPushout.inr`,
  `Dagger.DaggerPushout.tensorToDaggerPushout`,
  `Dagger.DaggerPushout.denseRange_tensorToDaggerPushout`,
  `Dagger.DaggerPushout.isDaggerAlgebra`, `Dagger.map_toTate_daggerPushoutIdeal`,
  `Dagger.completionDaggerPushoutEquiv`
* `Dagger.padic_overconvergentLaurent_witness`
-/

public section

open Filter Topology MvPowerSeries AlgebraicGeometry PaperLib.AlgebraicGeometry TauCeti.Dagger
open scoped nonZeroDivisors TensorProduct

namespace Dagger

/-! ### 1. Overconvergent pushouts of presented dagger algebras -/

section DaggerPushout

section RenameHelpers

private theorem isRestricted_rename_embedding {R σ τ : Type*} [NormedCommRing R]
    (f : σ ↪ τ) {ρ : ℝ} {g : MvPowerSeries σ R} (hg : IsRestricted (fun _ : σ ↦ ρ) g) :
    IsRestricted (fun _ : τ ↦ ρ) (MvPowerSeries.rename f g) := by
  classical
  rw [isRestricted_const_iff, Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  have hfin := eventually_cofinite.mp (hg ε hε)
  rw [eventually_cofinite]
  refine (hfin.image (Finsupp.embDomain f)).subset fun ν hν ↦ ?_
  simp only [Set.mem_ofPred_eq] at hν
  by_cases hrange : ∃ d : σ →₀ ℕ, d.embDomain f = ν
  · obtain ⟨d, rfl⟩ := hrange
    rw [MvPowerSeries.coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain,
      Finsupp.degree_mapDomain] at hν
    exact ⟨d, hν, rfl⟩
  · push Not at hrange
    have hzero := MvPowerSeries.coeff_rename_eq_zero f g fun ⟨d, hd⟩ ↦
      hrange d (Finsupp.embDomain_eq_mapDomain f d ▸ hd)
    simp [hzero, hε] at hν

end RenameHelpers

section NormedCommRing

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- Variable-embedding `R`-algebra homomorphism `W_σ(R) →ₐ[R] W_τ(R)` along `f : σ ↪ τ`. -/
noncomputable def washnitzerRename {σ τ : Type*} (f : σ ↪ τ) :
    washnitzerAlgebra σ R →ₐ[R] washnitzerAlgebra τ R :=
  ((MvPowerSeries.rename f).comp (washnitzerAlgebra σ R).val).codRestrict
    (washnitzerAlgebra τ R) fun g ↦ by
      obtain ⟨ρ, hρ, hg⟩ := mem_washnitzerAlgebra.mp g.2
      exact mem_washnitzerAlgebra.mpr ⟨ρ, hρ, isRestricted_rename_embedding f hg⟩

/-- Underlying power series of `washnitzerRename f g`. -/
@[simp, grind =]
theorem coe_washnitzerRename {σ τ : Type*} (f : σ ↪ τ) (g : washnitzerAlgebra σ R) :
    (washnitzerRename f g : MvPowerSeries τ R) = MvPowerSeries.rename f g := (rfl)

/-- `washnitzerRename f` sends coordinate `X i` to `X (f i)`. -/
@[simp, grind =]
theorem washnitzerRename_X {σ τ : Type*} (f : σ ↪ τ) (i : σ) :
    washnitzerRename (R := R) f (washnitzerAlgebra.X σ R i) = washnitzerAlgebra.X τ R (f i) :=
  Subtype.ext (by simp [MvPowerSeries.rename_X])

/-- `washnitzerRename f` commutes with `washnitzerAlgebra.ofMvPolynomial`. -/
@[simp, grind =]
theorem washnitzerRename_ofMvPolynomial {σ τ : Type*} (f : σ ↪ τ) (p : MvPolynomial σ R) :
    washnitzerRename f (washnitzerAlgebra.ofMvPolynomial σ R p) =
      washnitzerAlgebra.ofMvPolynomial τ R (MvPolynomial.rename f p) :=
  Subtype.ext (by simp [MvPowerSeries.rename_coe])

/-- `washnitzerRename f` contracts the unit-radius Gauss norm. -/
theorem norm_washnitzerRename_le {σ τ : Type*} (f : σ ↪ τ) (g : washnitzerAlgebra σ R) :
    ‖washnitzerRename f g‖ ≤ ‖g‖ := by
  classical
  refine washnitzerAlgebra.norm_le_iff.mpr fun ν ↦ ?_
  by_cases hrange : ∃ d : σ →₀ ℕ, d.embDomain f = ν
  · obtain ⟨d, rfl⟩ := hrange
    rw [coe_washnitzerRename, MvPowerSeries.coeff_embDomain_rename]
    exact washnitzerAlgebra.norm_coeff_le g d
  · push Not at hrange
    have hz := MvPowerSeries.coeff_rename_eq_zero f (g : MvPowerSeries σ R) fun ⟨d, hd⟩ ↦
      hrange d (Finsupp.embDomain_eq_mapDomain f d ▸ hd)
    rw [coe_washnitzerRename, hz, norm_zero]; exact norm_nonneg g

/-- `washnitzerRename f` is continuous for the unit-radius Gauss norm. -/
theorem continuous_washnitzerRename {σ τ : Type*} (f : σ ↪ τ) :
    Continuous (washnitzerRename (R := R) f) :=
  (AddMonoidHomClass.lipschitz_of_bound (washnitzerRename (R := R) f) 1 fun g ↦ by
    simpa only [one_mul] using norm_washnitzerRename_le f g).continuous

/-- `washnitzerAlgebra.toTate` intertwines `washnitzerRename` with `restrictedRename`. -/
@[simp, grind =]
theorem toTate_washnitzerRename [CompleteSpace R] {m k : ℕ} (f : Fin m ↪ Fin k)
    (g : washnitzerAlgebra (Fin m) R) :
    washnitzerAlgebra.toTate (Fin k) R (washnitzerRename f g) =
      TauCeti.MvPowerSeries.restrictedRename f (washnitzerAlgebra.toTate (Fin m) R g) := by
  let lhs := (washnitzerAlgebra.toTate (Fin k) R).comp (washnitzerRename f)
  let rhs := (TauCeti.MvPowerSeries.restrictedRename f).comp (washnitzerAlgebra.toTate (Fin m) R)
  have hc1 : Continuous lhs := washnitzerAlgebra.isometry_toTate.continuous.comp
    (continuous_washnitzerRename (R := R) f)
  have hc2 : Continuous rhs := (TauCeti.MvPowerSeries.continuous_restrictedRename (R := R) f).comp
    washnitzerAlgebra.isometry_toTate.continuous
  have hp : lhs.comp (washnitzerAlgebra.ofMvPolynomial (Fin m) R) =
      rhs.comp (washnitzerAlgebra.ofMvPolynomial (Fin m) R) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [lhs, rhs, AlgHom.comp_apply, washnitzerAlgebra.ofMvPolynomial_X, washnitzerRename_X,
      washnitzerAlgebra.toTate_X, TauCeti.MvPowerSeries.restrictedRename_X]
  exact congr_fun (washnitzerAlgebra.denseRange_ofMvPolynomial.equalizer hc1 hc2
    (funext fun p ↦ AlgHom.congr_fun hp p)) g

variable {m n : ℕ}

/-- The pushout ideal `I W_{m+n}(R) + J W_{m+n}(R)` in `washnitzerAlgebra (Fin (m + n)) R`. -/
noncomputable def daggerPushoutIdeal (I : Ideal (washnitzerAlgebra (Fin m) R))
    (J : Ideal (washnitzerAlgebra (Fin n) R)) : Ideal (washnitzerAlgebra (Fin (m + n)) R) :=
  I.map (washnitzerRename (Fin.castAddEmb n)) ⊔ J.map (washnitzerRename (Fin.natAddEmb m))

/-- Explicit definition of `daggerPushoutIdeal I J`. -/
theorem daggerPushoutIdeal_def (I : Ideal (washnitzerAlgebra (Fin m) R))
    (J : Ideal (washnitzerAlgebra (Fin n) R)) :
    daggerPushoutIdeal I J =
      I.map (washnitzerRename (Fin.castAddEmb n)) ⊔
        J.map (washnitzerRename (Fin.natAddEmb m)) := (rfl)

/-- `daggerPushoutIdeal` is monotone in both factor ideals. -/
theorem daggerPushoutIdeal_mono {I I' : Ideal (washnitzerAlgebra (Fin m) R)}
    {J J' : Ideal (washnitzerAlgebra (Fin n) R)} (hI : I ≤ I') (hJ : J ≤ J') :
    daggerPushoutIdeal I J ≤ daggerPushoutIdeal I' J' := by
  rw [daggerPushoutIdeal_def, daggerPushoutIdeal_def]
  exact sup_le_sup (Ideal.map_mono hI) (Ideal.map_mono hJ)

/-- **Overconvergent pushout** `(W_m(R) ⧸ I) ⊗†_R (W_n(R) ⧸ J) := W_{m+n}(R) ⧸ (I, J)`. -/
abbrev DaggerPushout (I : Ideal (washnitzerAlgebra (Fin m) R))
    (J : Ideal (washnitzerAlgebra (Fin n) R)) : Type _ :=
  washnitzerAlgebra (Fin (m + n)) R ⧸ daggerPushoutIdeal I J

namespace DaggerPushout

variable (I : Ideal (washnitzerAlgebra (Fin m) R)) (J : Ideal (washnitzerAlgebra (Fin n) R))

/-- Left coprojection `W_m(R) ⧸ I →ₐ[R] DaggerPushout I J`. -/
noncomputable def inl : (washnitzerAlgebra (Fin m) R ⧸ I) →ₐ[R] DaggerPushout I J :=
  Ideal.quotientMapₐ _ (washnitzerRename (Fin.castAddEmb n))
    (Ideal.map_le_iff_le_comap.mp le_sup_left)

/-- Right coprojection `W_n(R) ⧸ J →ₐ[R] DaggerPushout I J`. -/
noncomputable def inr : (washnitzerAlgebra (Fin n) R ⧸ J) →ₐ[R] DaggerPushout I J :=
  Ideal.quotientMapₐ _ (washnitzerRename (Fin.natAddEmb m))
    (Ideal.map_le_iff_le_comap.mp le_sup_right)

/-- Action of `DaggerPushout.inl` on a quotient class. -/
@[simp, grind =]
theorem inl_mk (f : washnitzerAlgebra (Fin m) R) :
    inl I J (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk (daggerPushoutIdeal I J) (washnitzerRename (Fin.castAddEmb n) f) := by
  simp [inl]

/-- Action of `DaggerPushout.inr` on a quotient class. -/
@[simp, grind =]
theorem inr_mk (g : washnitzerAlgebra (Fin n) R) :
    inr I J (Ideal.Quotient.mk J g) =
      Ideal.Quotient.mk (daggerPushoutIdeal I J) (washnitzerRename (Fin.natAddEmb m) g) := by
  simp [inr]

/-- Precomposing `DaggerPushout.inl I J` with `Ideal.Quotient.mkₐ R I` recovers the left
variable-embedding map composed with the quotient map. -/
theorem inl_comp_mkₐ :
    (inl I J).comp (Ideal.Quotient.mkₐ R I) =
      (Ideal.Quotient.mkₐ R (daggerPushoutIdeal I J)).comp
        (washnitzerRename (Fin.castAddEmb n)) := by
  ext f
  simp

/-- Precomposing `DaggerPushout.inr I J` with `Ideal.Quotient.mkₐ R J` recovers the right
variable-embedding map composed with the quotient map. -/
theorem inr_comp_mkₐ :
    (inr I J).comp (Ideal.Quotient.mkₐ R J) =
      (Ideal.Quotient.mkₐ R (daggerPushoutIdeal I J)).comp
        (washnitzerRename (Fin.natAddEmb m)) := by
  ext g
  simp

/-- `DaggerPushout.inl` is continuous for the quotient Gauss topologies. -/
theorem continuous_inl : Continuous (inl I J) :=
  continuous_coinduced_dom.mpr (continuous_quot_mk.comp (continuous_washnitzerRename _))

/-- `DaggerPushout.inr` is continuous for the quotient Gauss topologies. -/
theorem continuous_inr : Continuous (inr I J) :=
  continuous_coinduced_dom.mpr (continuous_quot_mk.comp (continuous_washnitzerRename _))

/-- Canonical `R`-algebra map `(W_m(R) ⧸ I) ⊗[R] (W_n(R) ⧸ J) →ₐ[R] DaggerPushout I J`. -/
noncomputable def tensorToDaggerPushout :
    ((washnitzerAlgebra (Fin m) R ⧸ I) ⊗[R] (washnitzerAlgebra (Fin n) R ⧸ J)) →ₐ[R]
      DaggerPushout I J :=
  Algebra.TensorProduct.productMap (inl I J) (inr I J)

/-- Explicit definition of `DaggerPushout.tensorToDaggerPushout I J`. -/
theorem tensorToDaggerPushout_def :
    tensorToDaggerPushout I J = Algebra.TensorProduct.productMap (inl I J) (inr I J) := (rfl)

/-- Evaluation of `tensorToDaggerPushout` on a pure tensor `x ⊗ₜ[R] y`. -/
@[simp, grind =]
theorem tensorToDaggerPushout_tmul (x : washnitzerAlgebra (Fin m) R ⧸ I)
    (y : washnitzerAlgebra (Fin n) R ⧸ J) :
    tensorToDaggerPushout I J (x ⊗ₜ[R] y) = inl I J x * inr I J y :=
  Algebra.TensorProduct.productMap_apply_tmul (inl I J) (inr I J) x y

/-- The algebraic tensor product `(W_m(R) ⧸ I) ⊗[R] (W_n(R) ⧸ J)` has dense image in
`DaggerPushout I J` for the quotient Gauss topology on `W_{m+n}(R) ⧸ (I, J)`. -/
theorem denseRange_tensorToDaggerPushout : DenseRange (tensorToDaggerPushout I J) := by
  let S := (tensorToDaggerPushout I J).range
  let T := S.comap (Ideal.Quotient.mkₐ R (daggerPushoutIdeal I J))
  have hX (k : Fin (m + n)) : washnitzerAlgebra.X (Fin (m + n)) R k ∈ T :=
    Fin.addCases
      (fun i ↦ ⟨Ideal.Quotient.mk I (washnitzerAlgebra.X (Fin m) R i) ⊗ₜ[R] 1, by
        change tensorToDaggerPushout I J
          (Ideal.Quotient.mk I (washnitzerAlgebra.X (Fin m) R i) ⊗ₜ[R] 1) =
          Ideal.Quotient.mk (daggerPushoutIdeal I J)
            (washnitzerAlgebra.X (Fin (m + n)) R (Fin.castAddEmb n i))
        rw [tensorToDaggerPushout_tmul, inl_mk, map_one, mul_one, washnitzerRename_X]⟩)
      (fun j ↦ ⟨1 ⊗ₜ[R] Ideal.Quotient.mk J (washnitzerAlgebra.X (Fin n) R j), by
        change tensorToDaggerPushout I J
          (1 ⊗ₜ[R] Ideal.Quotient.mk J (washnitzerAlgebra.X (Fin n) R j)) =
          Ideal.Quotient.mk (daggerPushoutIdeal I J)
            (washnitzerAlgebra.X (Fin (m + n)) R (Fin.natAddEmb m j))
        rw [tensorToDaggerPushout_tmul, inr_mk, map_one, one_mul, washnitzerRename_X]⟩) k
  have hpoly (p : MvPolynomial (Fin (m + n)) R) :
      washnitzerAlgebra.ofMvPolynomial (Fin (m + n)) R p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have ha : MvPolynomial.C a = algebraMap R (MvPolynomial (Fin (m + n)) R) a := rfl
      rw [ha, (washnitzerAlgebra.ofMvPolynomial (Fin (m + n)) R).commutes a]
      exact T.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | mul_X p k hp => rw [map_mul, washnitzerAlgebra.ofMvPolynomial_X]; exact T.mul_mem hp (hX k)
  refine (Ideal.Quotient.mk_surjective.denseRange.comp
    (washnitzerAlgebra.denseRange_ofMvPolynomial (σ := Fin (m + n)) (R := R))
    continuous_quot_mk).mono ?_
  rintro _ ⟨p, rfl⟩; exact hpoly p

end DaggerPushout

end NormedCommRing

section DaggerPushoutField

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {m n : ℕ}

/-- Every overconvergent pushout `DaggerPushout I J` over an ultrametric normed field `K` is a
`K`-dagger algebra. -/
instance DaggerPushout.isDaggerAlgebra (I : Ideal (washnitzerAlgebra (Fin m) K))
    (J : Ideal (washnitzerAlgebra (Fin n) K)) : IsDaggerAlgebra K (DaggerPushout I J) :=
  inferInstance

end DaggerPushoutField

section DaggerPushoutCompletion

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {m n : ℕ}

/-- Extending `daggerPushoutIdeal I J` to `T_{m+n}(K)` equals `TauCeti.pushoutIdeal`. -/
theorem map_toTate_daggerPushoutIdeal (I : Ideal (washnitzerAlgebra (Fin m) K))
    (J : Ideal (washnitzerAlgebra (Fin n) K)) :
    (daggerPushoutIdeal I J).map (washnitzerAlgebra.toTate (Fin (m + n)) K) =
      TauCeti.pushoutIdeal (I.map (washnitzerAlgebra.toTate (Fin m) K))
        (J.map (washnitzerAlgebra.toTate (Fin n) K)) := by
  rw [daggerPushoutIdeal_def, TauCeti.pushoutIdeal_def, Ideal.map_sup,
    Ideal.map_mapₐ, Ideal.map_mapₐ, Ideal.map_mapₐ, Ideal.map_mapₐ]
  congr 2
  · exact AlgHom.ext fun g ↦ toTate_washnitzerRename (Fin.castAddEmb n) g
  · exact AlgHom.ext fun g ↦ toTate_washnitzerRename (Fin.natAddEmb m) g

/-- **Affinoid completion of an overconvergent pushout**: canonical `K`-algebra isomorphism
`TauCeti.AffinoidPushout (I.map toTate) (J.map toTate) ≃ₐ[K] completion K (DaggerPushout I J)`. -/
noncomputable def completionDaggerPushoutEquiv (I : Ideal (washnitzerAlgebra (Fin m) K))
    (J : Ideal (washnitzerAlgebra (Fin n) K)) :
    TauCeti.AffinoidPushout (I.map (washnitzerAlgebra.toTate (Fin m) K))
      (J.map (washnitzerAlgebra.toTate (Fin n) K)) ≃ₐ[K]
      completion K (DaggerPushout I J) :=
  (Ideal.quotientEquivAlgOfEq K <| by
    have hker : RingHom.ker (Ideal.Quotient.mkₐ K (daggerPushoutIdeal I J)) =
        daggerPushoutIdeal I J := Ideal.Quotient.mkₐ_ker K (daggerPushoutIdeal I J)
    rw [hker, map_toTate_daggerPushoutIdeal]).trans
    (completionPresentationEquiv (Ideal.Quotient.mkₐ K (daggerPushoutIdeal I J))
      (Ideal.Quotient.mkₐ_surjective K (daggerPushoutIdeal I J)))

/-- Action of `completionDaggerPushoutEquiv I J` on classes from `W_{m+n}(K)`. -/
@[simp, grind =]
theorem completionDaggerPushoutEquiv_mk (I : Ideal (washnitzerAlgebra (Fin m) K))
    (J : Ideal (washnitzerAlgebra (Fin n) K)) (f : washnitzerAlgebra (Fin (m + n)) K) :
    completionDaggerPushoutEquiv I J
      (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin (m + n)) K f)) =
      toCompletion K (DaggerPushout I J) (Ideal.Quotient.mk (daggerPushoutIdeal I J) f) := by
  simp [completionDaggerPushoutEquiv]

/-- Action of `(completionDaggerPushoutEquiv I J).symm` on images of classes from `W_{m+n}(K)`. -/
@[simp, grind =]
theorem completionDaggerPushoutEquiv_symm_toCompletion_mk
    (I : Ideal (washnitzerAlgebra (Fin m) K)) (J : Ideal (washnitzerAlgebra (Fin n) K))
    (f : washnitzerAlgebra (Fin (m + n)) K) :
    (completionDaggerPushoutEquiv I J).symm
      (toCompletion K (DaggerPushout I J) (Ideal.Quotient.mk (daggerPushoutIdeal I J) f)) =
      Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin (m + n)) K f) :=
  (completionDaggerPushoutEquiv I J).injective (by simp)

/-- `completionDaggerPushoutEquiv` intertwines `AffinoidPushout.inl` and `DaggerPushout.inl`. -/
@[grind =]
theorem completionDaggerPushoutEquiv_inl_mk (I : Ideal (washnitzerAlgebra (Fin m) K))
    (J : Ideal (washnitzerAlgebra (Fin n) K)) (f : washnitzerAlgebra (Fin m) K) :
    completionDaggerPushoutEquiv I J
      (TauCeti.AffinoidPushout.inl _ _
        (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin m) K f))) =
      toCompletion K (DaggerPushout I J) (DaggerPushout.inl I J (Ideal.Quotient.mk I f)) := by
  have hcast : TauCeti.MvPowerSeries.restrictedRename (Fin.castAdd n)
      (washnitzerAlgebra.toTate (Fin m) K f) =
      washnitzerAlgebra.toTate (Fin (m + n)) K (washnitzerRename (Fin.castAddEmb n) f) :=
    (toTate_washnitzerRename (Fin.castAddEmb n) f).symm
  rw [TauCeti.AffinoidPushout.inl_mk, hcast, completionDaggerPushoutEquiv_mk,
    DaggerPushout.inl_mk]

/-- `completionDaggerPushoutEquiv` intertwines `AffinoidPushout.inr` and `DaggerPushout.inr`. -/
@[grind =]
theorem completionDaggerPushoutEquiv_inr_mk (I : Ideal (washnitzerAlgebra (Fin m) K))
    (J : Ideal (washnitzerAlgebra (Fin n) K)) (g : washnitzerAlgebra (Fin n) K) :
    completionDaggerPushoutEquiv I J
      (TauCeti.AffinoidPushout.inr _ _
        (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin n) K g))) =
      toCompletion K (DaggerPushout I J) (DaggerPushout.inr I J (Ideal.Quotient.mk J g)) := by
  have hnat : TauCeti.MvPowerSeries.restrictedRename (Fin.natAdd m)
      (washnitzerAlgebra.toTate (Fin n) K g) =
      washnitzerAlgebra.toTate (Fin (m + n)) K (washnitzerRename (Fin.natAddEmb m) g) :=
    (toTate_washnitzerRename (Fin.natAddEmb m) g).symm
  rw [TauCeti.AffinoidPushout.inr_mk, hnat, completionDaggerPushoutEquiv_mk,
    DaggerPushout.inr_mk]

end DaggerPushoutCompletion

end DaggerPushout

/-! ### 2. Concrete `2`-adic witness -/

/-- Concrete `[Nontrivial]` `2`-adic witness over `ℚ_[2]` simultaneously realizing Krull dimension
`1` of `OverconvergentLaurent ℚ_[2]`, strictness of `toTwoSidedRestricted`, injectivity of
`openDiscRescale` at `c = 2`, and dense algebraic tensor image in `DaggerPushout`. -/
theorem padic_overconvergentLaurent_witness :
    Nontrivial (OverconvergentLaurent ℚ_[2]) ∧
      ringKrullDim (OverconvergentLaurent ℚ_[2]) = 1 ∧
      Function.Injective (OverconvergentLaurent.toTwoSidedRestricted (R := ℚ_[2])) ∧
      ¬ Function.Surjective (OverconvergentLaurent.toTwoSidedRestricted (R := ℚ_[2])) ∧
      (∃ h2 : ‖(2 : ℚ_[2])‖ < 1, Function.Injective (openDiscRescale h2)) ∧
      DenseRange (DaggerPushout.tensorToDaggerPushout
        (⊥ : Ideal (washnitzerAlgebra (Fin 1) ℚ_[2]))
        (⊥ : Ideal (washnitzerAlgebra (Fin 1) ℚ_[2]))) := by
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := Padic.norm_p_lt_one
  refine ⟨inferInstance, ringKrullDim_overconvergentLaurent,
    OverconvergentLaurent.toTwoSidedRestricted_injective,
    OverconvergentLaurent.not_surjective_toTwoSidedRestricted,
    ⟨h2, openDiscRescale_injective h2 (mem_nonZeroDivisors_of_ne_zero two_ne_zero)⟩,
    DaggerPushout.denseRange_tensorToDaggerPushout _ _⟩

end Dagger
